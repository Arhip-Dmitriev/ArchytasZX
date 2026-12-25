# Copyright 2026 Arkhip A. Dmitriev
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""F229: the leg order of ``expandK``, in Lean (``Diagram.keySig``, ``Diagram.SL``) and in the
exporter's ``_BoxedMirror``, is the engine's expansion order for nested boxes and port boxes."""

from __future__ import annotations

import itertools
import os

import pytest

from archytaszx.algebra.dimension import Dim
from archytaszx.diagram.graph import Diagram, Direction, PortRef
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import lean_net as L
from archytaszx.semantics.check import instantiate
from archytaszx.semantics.lean_net import _BoxedMirror

NODES = """dim p = 2
dim q = 3
dim r = 5
dim s = 7
a = Z(0 -> 1, p)
f = X(0 -> 1, q)
e = Z(0 -> 1, r)
g = X(0 -> 2, s)
"""
TEXTS = {
    "nested": "repeat m as c in b: a, f\nrepeat n as b: a, f, e",
    "outer_first": "repeat n as b: a, f, e\nrepeat m as c in b: a, f",
    "sole": "repeat m as c in b: a\nrepeat n as b: a, f, e",
    "three": "repeat l as h in c: a, f\nrepeat m as c in b: a, f, e\nrepeat n as b: a, f, e, g",
    "port": "repeat n as b: a, f\nrepeat m as p in b: a.out0",
    "port_nested": "repeat m as c in b: a, f\nrepeat n as b: a, f, e\nrepeat l as p in c: a.out0",
}


def _dim(d: Diagram, dim: Dim) -> int:
    expr = dim.to_sympy()
    return int(expr.subs({x: d.parameters[x.name] for x in expr.free_symbols}))


def _mirror(d: Diagram, counts: list[str]) -> _BoxedMirror:
    def port(r: PortRef) -> tuple[int, bool, int]:
        return (int(r.node_id), r.direction is Direction.OUTPUT, r.index)

    return _BoxedMirror(
        [(int(i), [_dim(d, p.dim) for p in n.outputs], []) for i, n in sorted(d.nodes.items())],
        [],
        [port(r) for r in d.boundary_outputs],
        [],
        [
            (
                int(i),
                counts.index(str(b.multiplicity.to_sympy())),
                None if b.parent is None else int(b.parent),
                sorted(int(x) for x in b.node_scope),
                [port(r) for r in b.port_scope],
            )
            for i, b in sorted(d.bang_boxes.items())
        ],
    )


def _key_order(m: _BoxedMirror, ks: tuple[int, ...]) -> list[int]:
    """The leg dimensions of ``Diagram.SL``."""
    keyed = []
    for i, (q, (mins, rest)) in enumerate(zip(m.bnd, m.key_sig(), strict=True)):
        for t in itertools.product(*(range(ks[c]) for c in m.leg_chain(q))):
            head = [x for pair in zip(mins, t, strict=False) for x in pair]
            keyed.append(([*head, i, *(t[j] for j in rest)], m.port_dim(q, lambda x: x)))
    return [dim for _, dim in sorted(keyed)]


def _engine_order(d: Diagram, values: dict[str, int]) -> list[int]:
    """The leg dimensions of the engine's expansion of ``d``."""
    c = instantiate(d, values)
    return [c.nodes[r.node_id].outputs[r.index].dim.to_int() for r in c.boundary_outputs]


def _lean_diagram(m: _BoxedMirror) -> str:
    """``m`` as a Lean ``Diagram`` whose dimension indices are the dimensions."""

    def ports(refs: list[tuple[int, bool, int]]) -> str:
        return "[" + ", ".join(f"⟨{x}, {str(o).lower()}, {p}⟩" for x, o, p in refs) + "]"

    nodes = ", ".join(f"⟨{i}, .Z, 0, 0, {outs}, {ins}⟩" for i, outs, ins in m.nodes)
    boxes = ", ".join(
        f"⟨{i}, {c}, {'none' if up is None else f'some {up}'}, {held}, {ports(legs)}⟩"
        for i, c, up, held, legs in m.boxes
    )
    return f"⟨[{nodes}], [], {ports(m.outs)}, [], [{boxes}]⟩"


@pytest.mark.parametrize("name", sorted(TEXTS))
def test_key_order_is_the_engine_order(name: str) -> None:
    d = parse_dsl(NODES + TEXTS[name])
    counts = [c for c in ("l", "m", "n") if f"repeat {c} " in TEXTS[name]]
    m = _mirror(d, counts)
    for ks in itertools.product(range(4), repeat=len(counts)):
        legs = _engine_order(d, dict(zip(counts, ks, strict=True)))
        assert _key_order(m, ks) == legs, (name, ks)


def test_nested_example_order() -> None:
    m = _mirror(parse_dsl(NODES + TEXTS["nested"]), ["m", "n"])
    assert _key_order(m, (2, 1)) == [2, 3, 2, 3, 5, 7, 7]


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(L.lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)
@pytest.mark.slow
def test_lean_key_order_is_the_engine_order(tmp_path: object) -> None:
    rows = ["import ArchytasZX.OrderK", "open ArchytasZX"]
    for name, text in sorted(TEXTS.items()):
        d = parse_dsl(NODES + text)
        counts = [c for c in ("l", "m", "n") if f"repeat {c} " in text]
        m = _mirror(d, counts)
        sig = ", ".join(f"({mins}, {rest})" for mins, rest in m.key_sig())
        rows.append(f"def {name} : Diagram := {_lean_diagram(m)}")
        rows.append(f"example : {name}.keySig = [{sig}] := by decide +kernel")
        for ks in itertools.product(range(3), repeat=len(counts)):
            legs = _engine_order(d, dict(zip(counts, ks, strict=True)))
            rows.append(
                f"example : (({name}.SL ({list(ks)}.getD · 0)).map fun x =>\n"
                f"    {name}.portDim ({name}.bnd.getD x.1 Port.dflt)) = {legs} := by decide +kernel"
            )
    ok, output = L.check("\n\n".join(rows) + "\n", f"{tmp_path}/key_order.lean")
    assert ok, output
