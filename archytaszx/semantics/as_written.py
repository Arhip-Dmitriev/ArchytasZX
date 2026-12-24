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

"""The sides of a comparison at the sizes their texts give.

A side's written values are its parameters that name a free symbol of it. :func:`written`
splits them into the symbols the two sides give different values and the shared ones,
:func:`at_differing` substitutes the first kind side by side, :func:`at_written` both kinds,
and :meth:`Written.clauses` states the second kind as a
:class:`~archytaszx.semantics.restrict.Restriction`.
"""

from __future__ import annotations

from collections.abc import Collection, Mapping
from dataclasses import dataclass

from archytaszx.diagram.graph import Diagram
from archytaszx.semantics.restrict import (
    Restriction,
    _all_symbols,
    parse_restriction,
    subst_one,
    validate,
)


@dataclass(frozen=True, slots=True)
class Written:
    """The written values of a pair: ``differing`` maps a symbol to its (left, right) values,
    ``shared`` a symbol to its one value, and ``loose`` holds the shared symbols that the other
    side leaves free."""

    differing: Mapping[str, tuple[int, int]]
    shared: Mapping[str, int]
    loose: frozenset[str]

    def text(self) -> str:
        """``d = 3 vs d = 2, n = 4``."""
        return ", ".join(
            [
                *(f"{s} = {a} vs {s} = {b}" for s, (a, b) in self.differing.items()),
                *(f"{s} = {v}" for s, v in self.shared.items()),
            ]
        )

    def clauses(self) -> Restriction:
        """The shared values as ``= v`` clauses."""
        return parse_restriction({s: f"= {v}" for s, v in self.shared.items()})

    @property
    def fixed(self) -> Mapping[str, int]:
        """The shared values of the symbols that no side leaves free."""
        return {s: v for s, v in self.shared.items() if s not in self.loose}

    def holds_at(self, point: Mapping[str, object]) -> bool:
        """Whether ``point`` has the fixed values."""
        return all(point.get(s) == v for s, v in self.fixed.items())


def _values(diagram: Diagram) -> dict[str, int]:
    free = _all_symbols(diagram)
    return {s: int(v) for s, v in sorted(diagram.parameters.items()) if s in free}


def written(
    left: Diagram, right: Diagram, given: Collection[str] = (), clauses: Collection[str] = ()
) -> Written:
    """The written values of ``left`` and ``right`` without those of the symbols ``given``, and
    without the shared ones of the symbols in ``clauses``."""
    a, b = _values(left), _values(right)
    a, b = ({s: v for s, v in side.items() if s not in given} for side in (a, b))
    differing = {s: (a[s], b[s]) for s in a if s in b and a[s] != b[s]}
    shared = {s: v for s, v in sorted({**a, **b}.items()) if s not in {*differing, *clauses}}
    free_l, free_r = _all_symbols(left), _all_symbols(right)
    loose = frozenset(
        s for s in shared if (s not in a and s in free_l) or (s not in b and s in free_r)
    )
    return Written(differing, shared, loose)


def _at(diagram: Diagram, values: Mapping[str, int]) -> Diagram:
    clauses = parse_restriction({s: f"= {v}" for s, v in values.items()})
    return subst_one(diagram, validate(clauses, diagram, diagram))


def at_differing(left: Diagram, right: Diagram, sizes: Written) -> tuple[Diagram, Diagram]:
    """Each side with its own values of the differing symbols substituted."""
    if not sizes.differing:
        return left, right
    return (
        _at(left, {s: v[0] for s, v in sizes.differing.items()}),
        _at(right, {s: v[1] for s, v in sizes.differing.items()}),
    )


def at_written(left: Diagram, right: Diagram, sizes: Written) -> tuple[Diagram, Diagram]:
    """Each side with every written value substituted."""
    a, b = at_differing(left, right, sizes)
    free_a, free_b = _all_symbols(a), _all_symbols(b)
    return (
        _at(a, {s: v for s, v in sizes.shared.items() if s in free_a}),
        _at(b, {s: v for s, v in sizes.shared.items() if s in free_b}),
    )


def bound(left: Diagram, right: Diagram, sizes: Written) -> tuple[Diagram, Diagram]:
    """Copies of both sides, their parameters set to the written values."""
    out = []
    for k, side in enumerate((left, right)):
        values = {**sizes.shared, **{s: v[k] for s, v in sizes.differing.items()}}
        free = _all_symbols(side)
        copy = side.copy()
        copy.set_parameters({s: v for s, v in values.items() if s in free})
        out.append(copy)
    return out[0], out[1]
