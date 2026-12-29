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

"""The export of a tree box on a state as one W node: both orders, both scalars, altered sides."""

from __future__ import annotations

import os

import pytest

from archytaszx.diagram.bangbox import instantiate_symbol
from archytaszx.diagram.compare import isomorphic
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel, lean_tree
from archytaszx.semantics.decide import decide_equal
from archytaszx.semantics.lean_net import check, lean_project

from .test_tree_w_fusion import CIRCUIT, SPEC


def _export(left: str, right: str) -> str | None:
    return lean_tree.export_tree(parse_dsl(left), parse_dsl(right), ("n",))


def test_the_tree_is_exported_in_both_orders_with_both_scalars() -> None:
    forward, back = _export(CIRCUIT, SPEC), _export(SPEC, CIRCUIT)
    assert forward is not None and back is not None
    for source in (forward, back):
        assert "\naxiom " not in source and "sorry" not in source
        assert "^ heapN 2 n) ((treeD cell state 2 (heapN 2 n)).expand n)" in source
    goal = forward.split("theorem main ")[-1]
    tree, node = "(treeD cell state 2 (heapN 2 n))", "(treeD (wNode 2 (2 ^ n)) state' (2 ^ n) 1)"
    assert goal.index(tree) < goal.index(node)
    assert ".symm" not in forward.split("theorem main ")[-1]
    assert ".symm" in back.split("theorem main ")[-1]


@pytest.mark.parametrize(
    ("side", "old", "new"),
    [
        (0, "copy scalar C0: 2", "copy scalar C0: sqrt(2)"),
        (0, "scalar sqrt(2)/2", "scalar 1"),
        (0, "g16 = Z(1 -> 1, literal 2) phase{1: 1/4}", "g16 = Z(1 -> 1, literal 2) phase{1: 1/8}"),
        (0, "phase{k: -k/2}", "phase{k: -k/4}"),
        (0, "repeat n as C0", "repeat n + 1 as C0"),
        (1, "phase{1: 1/2}", "phase{1: 1/4}"),
        (1, "phase{1: 1/2}", ""),
        (1, "repeat 2^n", "repeat 2^(n + 1)"),
        (1, "scalar 2^(-(n + 1)/2)", "scalar 2^(-n/2)"),
        (1, "scalar 2^(-(n + 1)/2)", "scalar 2^(-(2*n + 1)/2)"),
    ],
)
def test_an_altered_side_is_not_exported(side: int, old: str, new: str) -> None:
    texts = [CIRCUIT, SPEC]
    assert old in texts[side]
    texts[side] = texts[side].replace(old, new)
    assert _export(*texts) is None


def test_the_tree_of_copies_is_the_engines_expansion() -> None:
    side = parse_dsl(CIRCUIT)
    n = next(iter(side.bang_boxes.values())).multiplicity.to_sympy()
    tree = lean_tree._read(side, parse_dsl(SPEC), n)
    for depth, copies in ((0, 0), (1, 1), (2, 3)):
        whole = instantiate_symbol(side, "n", depth)
        own = lean_tree.tree_at(tree.cell, tree.state, tree.b, copies)
        own.set_scalar(whole.scalar)
        assert isomorphic(whole, own, symmetric_legs=True)


def test_the_theorem_of_the_decided_tree_is_exported() -> None:
    left, right = parse_dsl(CIRCUIT), parse_dsl(SPEC)
    decision = decide_equal(left, right, max_samples=0)
    source = kernel.lean(kernel.from_decision(decision, left, right))
    assert "tree_pieces" in source and "\naxiom " not in source


@pytest.mark.skipif(
    not os.path.isdir(os.path.join(lean_project(), ".lake", "packages", "mathlib")),
    reason="the ArchytasZX Lean project has no Mathlib",
)
@pytest.mark.slow
def test_lean_proves_the_tree_and_refuses_another_scalar(tmp_path: object) -> None:
    source = _export(CIRCUIT, SPEC)
    assert source is not None
    ask = "\n#print axioms ArchytasZX.Export.Tree.main\n"
    ok, output = check(source + ask, f"{tmp_path}/tree.lean")
    assert ok, output
    assert "[propext, Classical.choice, Quot.sound]" in output
    head, last = source.rsplit("theorem main ", 1)
    for old, new in (("^ heapN 2 n", "^ (heapN 2 n + 1)"), ("(2 ^ n) 1)", "(2 ^ n) 2)")):
        assert old in last
        ok, _ = check(head + "theorem main " + last.replace(old, new, 1), f"{tmp_path}/bad.lean")
        assert not ok
