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

"""Box counts written as formulas: the range a refusal names has that many copies."""

from __future__ import annotations

import re

import pytest

from archytaszx.repl.countrange import range_hint
from archytaszx.repl.parser import ParseError, ParseGrammarError, parse_dsl
from archytaszx.semantics.decide import decide_equal

_NODE = "v = Z(1 -> 1) phase{k: k/d}"
_ENDS = "inputs v.in0\noutputs v.out0"


def _text(count: str) -> str:
    return f"count n, m\n{_NODE}\nrepeat {count} as V: v\n{_ENDS}"


def _refusal(source: str) -> str:
    with pytest.raises(ParseError) as caught:
        parse_dsl(source)
    return str(caught.value)


@pytest.mark.parametrize(
    ("count", "ranges", "values"),
    [
        ("n^2", "i<n, j<n", {(0, 0): 0, (1, 0): 1, (3, 0): 9}),
        ("n*n", "i<n, j<n", {(2, 0): 4}),
        ("n^3", "i<n, j<n, k<n", {(2, 0): 8}),
        ("n^2 - n", "i<n, j<n-1", {(0, 0): 0, (3, 0): 6}),
        ("n*(n-1)/2", "i<j<n", {(0, 0): 0, (1, 0): 0, (4, 0): 6}),
        ("n*(n+1)/2", "i<=j<n", {(0, 0): 0, (1, 0): 1, (4, 0): 10}),
        ("n*(n-1)*(n-2)/6", "i<j<k<n", {(2, 0): 0, (5, 0): 10}),
        ("(n+m)*(n+m-1)/2", "i<j<m+n", {(2, 2): 6}),
        ("n-m", "m<=i<n", {(5, 2): 3, (2, 2): 0, (1, 2): 0}),
        ("m^n", "w in m^n", {(2, 3): 9, (0, 3): 1, (2, 0): 0}),
        ("n*m^n", "i<n, w in m^n", {(2, 2): 8}),
        ("n - n", "i<0", {(3, 0): 0}),
        ("n//2", "j<n//2", {(5, 0): 2}),
    ],
)
def test_refusal_names_a_range_with_that_count(
    count: str, ranges: str, values: dict[tuple[int, int], int]
) -> None:
    assert f"the range 'repeat {ranges}' has this count" in _refusal(_text(count))
    diagram = parse_dsl(_text(ranges))
    for (n, m), copies in values.items():
        env = {k: x for k, x in {"n": n, "m": m}.items() if re.search(rf"\b{k}\b", ranges)}
        found = diagram.substitute(env) if env else diagram
        assert len(found.nodes) == copies


def test_box_statement_names_the_range() -> None:
    text = f"{_NODE}\nbox V x n^2 nodes v\n{_ENDS}"
    assert "'repeat i<n, j<n'" in _refusal(text)


def test_signed_count_says_where_it_has_no_copies() -> None:
    assert range_hint("n-m").endswith("(no copies where n-m is negative)")
    assert "negative" not in range_hint("n^2")


def test_half_is_rounded_down() -> None:
    assert range_hint("n/2") == "; the range 'repeat j<n//2' has this count rounded down"


def test_sum_with_a_product_is_one_range_for_each_term() -> None:
    assert range_hint("n^2+m").endswith("each term: 'repeat i<m' and 'repeat i<n, j<n'")


@pytest.mark.parametrize(
    ("count", "reason"),
    [
        ("2^(n*m)", "is not linear"),
        ("(m+1)^n", "a number or one name"),
        ("n*m/2", "not always a whole number"),
        ("n/m", "not always a whole number"),
        ("2^n - m", "in a difference"),
        ("-n", "it is negative"),
        ("1/2", "a whole number, 0 or more"),
        ("n^5", "above 4"),
    ],
)
def test_no_range_gives_the_reason(count: str, reason: str) -> None:
    hint = range_hint(count)
    assert hint.startswith("; no range to name for it: ") and reason in hint


def test_dimension_as_a_count_names_the_range() -> None:
    assert "'repeat j<d' reads a dimension as a count" in _refusal(_text("d"))
    assert len(parse_dsl(_text("j<d")).substitute({"d": 3}).nodes) == 3


def test_a_declared_dimension_as_a_count_names_the_range() -> None:
    declared = _text("d").replace("count n, m", "dim d")
    assert "'count d'; the range 'repeat j<d' reads a dimension as a count" in _refusal(declared)


@pytest.mark.parametrize("head", ["count n, m", "dim d"])
def test_a_dimension_in_an_exponent_names_no_range(head: str) -> None:
    refusal = _refusal(_text("2^d").replace("count n, m", head))
    assert "more than one role" in refusal and "repeat j<d" not in refusal


def test_product_beside_links_names_the_range() -> None:
    text = f"count n, m\n{_NODE}\nw = Z(1 -> 1)\nrepeat n*m as V: v\nrepeat j<n: w\n{_ENDS}"
    assert "'repeat n*m': no bound of one index; the range 'repeat i<m, j<n'" in _refusal(text)


def test_other_counts_keep_their_message() -> None:
    with pytest.raises(ParseGrammarError) as caught:
        parse_dsl("count n\nv = Z(n^2 -> 1)")
    assert "repeat" not in str(caught.value)


@pytest.mark.parametrize("ranges", ["i<n, j<n", "i<j<n", "m<=j<n", "w in m^n"])
def test_a_named_range_is_never_equal_to_an_altered_one(ranges: str) -> None:
    left = parse_dsl(_text(ranges))
    right = parse_dsl(_text(ranges).replace("k: k/d", "k: 2*k/d"))
    assert decide_equal(left, right).verdict.name != "EQUAL"
