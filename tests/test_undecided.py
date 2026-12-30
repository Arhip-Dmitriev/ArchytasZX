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

"""The sentences of an undecided comparison: its class, the limit and what to fix."""

from __future__ import annotations

from typing import Any

import pytest

from archytaszx.diagram.bangbox import instantiate_symbol
from archytaszx.diagram.graph import Diagram
from archytaszx.repl.commands import COMMANDS, Session, format_outcome, run
from archytaszx.repl.parser import parse_dsl
from archytaszx.rewrite.egraph import SaturationLimits
from archytaszx.semantics import family_proof, undecided
from archytaszx.semantics.decide import (
    Decision,
    DecisionMethod,
    EqualityVerdict,
    decide_equal,
    decide_general,
)
from archytaszx.semantics.prove import ProofStatus, prove, prove_general
from archytaszx.semantics.restrict import parse_restriction
from archytaszx.semantics.undecided import Asked
from tests.test_bounded_width import EQUAL
from tests.test_family_proof import EQUATIONS, SITE
from tests.test_general_box import CHAIN, CLOSED
from tests.test_qft_fourier import ALTERED

OFF = {
    "use_symbolic": False,
    "use_induction": False,
    "use_saturation": False,
    "use_path_sum": False,
}


def grid(rows: str = "n", columns: str = "n", dim: str = "literal 2") -> Diagram:
    """Rows of a chain, each row linked to the next copy by copy."""
    return parse_dsl(f"""dim d
count n
count m
v = Z(2 -> 2, {dim}) phase{{1: 1/8}}
h = X(1 -> 1, {dim}) phase{{1: 1/8}}
s = Z(0 -> 1, {dim})
t = Z(1 -> 0, {dim})
wire v.out0 -- h.in0, s.out0 -- v.in1, v.out1 -- t.in0
repeat {rows} as A: v, h, s, t
repeat {columns} as B in A: v, h
chain A: h.out0 -> v.in0
chain B: v.out1 -> v.in1
inputs v.in0
outputs h.out0""")


def nested() -> Diagram:
    """Boxes in boxes without a link between the outer copies."""
    return parse_dsl("""count n
z = Z(1 -> 2, literal 2)
x = X(1 -> 1, literal 2)
wire z.out1 -- x.in0
repeat n as A: z, x
repeat n as B in A: x
inputs z.in0
outputs z.out0, x.out0""")


def copies(phase: str, dim: str = "literal 2", index: str = "") -> Diagram:
    """A box of one Z spider per copy."""
    return parse_dsl(f"""dim d
count n
repeat n as A{index}: u = Z(1 -> 1, {dim}) phase{{1: {phase}}}
inputs u.in0
outputs u.out0""")


def two_counts() -> Diagram:
    """Two separate boxes of two counts."""
    return parse_dsl("""count n
count m
repeat n as A: u = Z(1 -> 1, literal 2)
repeat m as B: v = Z(1 -> 1, literal 2)
inputs u.in0, v.in0
outputs u.out0, v.out0""")


def strands(count: int) -> Diagram:
    """A chain of ``count`` parallel wires."""
    every = range(count)
    nodes = ", ".join(f"u{k} = Z(1 -> 1, literal 2) phase{{1: 1/{k + 3}}}" for k in every)
    return parse_dsl(f"""count n
repeat n as A: {nodes}
chain A: {", ".join(f"u{k}.out0 -> u{k}.in0" for k in every)}
inputs {", ".join(f"u{k}.in0" for k in every)}
outputs {", ".join(f"u{k}.out0" for k in every)}""")


def spider(phase: str, dim: str = "literal 2") -> Diagram:
    """One spider."""
    return parse_dsl(
        f"dim d\na = Z(1 -> 1, {dim}) phase{{1: {phase}}}\ninputs a.in0\noutputs a.out0"
    )


def why(diagram: Diagram, restrict: str | None = None, **stops: str) -> str:
    """The sentences of an UNKNOWN about ``diagram`` and itself."""
    at = None if restrict is None else parse_restriction(restrict)
    return Decision(
        EqualityVerdict.UNKNOWN,
        DecisionMethod.NONE,
        "bounded width: cuts of dimension 2 and 2: a table is too large; more",
        stops=tuple(stops.items()),
        asked=Asked(diagram, diagram, at),
    ).why


CASES = {
    "grid": (
        grid(),
        None,
        ("a grid", "No method can decide all such pairs", "With n fixed", "is finite"),
    ),
    "grid of two counts": (
        grid("n", "m"),
        None,
        ("a grid", "With n fixed, for example n = 2, the program has a complete method for every"),
    ),
    "grid at every d": (grid("n", "m", "d"), "d >= 3", ("a grid", "for example d = 3, n = 2")),
    "nested boxes": (nested(), None, ("bounded width): a box lies inside another box",)),
    "phase of no period": (copies("2^(-i)", index=" index i"), None, ("does not repeat",)),
    "two counts": (two_counts(), None, ("covers one count", "for every m")),
    "symbolic d": (spider("1/8", "d"), None, ("every d,", "for example d = 2, the pair is")),
    "symbolic d from 5": (spider("1/8", "d"), "d >= 5", ("for example d = 5",)),
    "symbolic d and n": (
        copies("1/8", "d"),
        None,
        ("count n at every dimension d", "method for every n"),
    ),
    "fixed size": (spider("1/8"), None, ("one fixed size:",)),
    "fixed size, every s": (spider("s"), None, ("one fixed size, for every value of s:",)),
    "d fixed": (spider("1/8", "d"), "d = 3", ("one fixed size:",)),
    "too wide": (strands(8), None, ("joint width D is 512 (limit 256)", "With n fixed")),
}


@pytest.mark.parametrize("name", sorted(CASES))
def test_the_class_is_named(name: str) -> None:
    diagram, restrict, parts = CASES[name]
    said = why(diagram, restrict)
    for part in parts:
        assert part in said


@pytest.mark.parametrize("name", sorted(set(CASES) - {"grid", "grid of two counts"}))
def test_the_grid_sentence_is_said_of_grids_only(name: str) -> None:
    diagram, restrict, _parts = CASES[name]
    assert ("No method can decide" in why(diagram, restrict)) == name.startswith("grid")


def test_a_grid_of_fixed_height_is_no_grid() -> None:
    said = why(grid("n", "m"), "m = 2")
    assert "method for grids" not in said
    assert "linked with bounded width" in said


def test_the_copies_of_a_grid_are_linked_both_ways() -> None:
    square = instantiate_symbol(grid(), "n", 3)
    assert (len(square.nodes), len(square.wires)) == (30, 33)


def test_the_stop_is_named() -> None:
    family = copies("1/8")
    assert "met a limit: cuts of dimension 2 and 2: a table" in why(
        family, bounded_width="over_limit"
    )
    assert "do not allow" in why(family, bounded_width="not_allowed")
    assert "did not run" in why(family)
    assert why(family, bounded_width="recheck_failed") == undecided.FAULT
    assert why(family, value_check="mismatch") == undecided.FAULT
    assert "refused size" in why(spider("1/8"), oracle="none_evaluated")
    assert "at the values tried" in why(spider("s"), oracle="no_mismatch")


def test_decide_and_prove_fill_what_they_leave_open() -> None:
    left, right = (parse_dsl(text) for text in EQUAL["chain undone"])
    assert decide_equal(left, right).why == ""
    left_open = decide_equal(left, right, **OFF)  # type: ignore[arg-type]
    assert left_open.verdict is EqualityVerdict.UNKNOWN
    assert "did not run" in left_open.why
    outcome = prove(left, right)
    assert outcome.status is ProofStatus.NOT_FOUND
    assert outcome.why.startswith(undecided.SEARCH)
    assert outcome.why.endswith("decide has a complete method for this class.")


def shifted() -> tuple[Diagram, Diagram]:
    """A chain of phases against their sum, a pair the rules for general boxes do not prove."""
    chain = CHAIN.replace("v = Z(1 -> 1)", "v = Z(1 -> 1) phase{k: k/d}")
    closed = CLOSED.replace("h = Z(0 -> 1)", "h = Z(0 -> 1) phase{k: n*k/d}")
    return parse_dsl("dim d\n" + chain), parse_dsl("dim d\n" + closed)


def test_a_general_box_is_named_with_its_count() -> None:
    chain, closed = shifted()
    for restrict in (None, "n >= 2"):
        assert "a general box over n;" in decide_equal(chain, closed, restrict=restrict).why
        assert "a general box over n;" in prove(chain, closed, restrict=restrict).why
    assert decide_equal(chain, closed, restrict="n = 1").why == ""
    assert "a general box over n;" in why(chain)


def limits(name: str, **options: object) -> dict[str, str]:
    """What stopped each method on an altered Fourier pair at open d and n."""
    left, right = (parse_dsl("dim d\n" + text) for text in ALTERED[name])
    found = decide_equal(left, right, max_samples=0, **options)  # type: ignore[arg-type]
    assert found.verdict is EqualityVerdict.UNKNOWN
    assert all(f"{x.method.capitalize()}: {x.cause}." in found.why for x in found.limits)
    return {x.method: x.cause for x in found.limits}


def test_each_method_names_what_stopped_it() -> None:
    real = limits("shift s, s real")
    methods = ["rewriting", "closed form", "path sums", "induction", "bounded width"]
    assert list(real) == [*methods, "index ranges"]
    assert "left side: a pair box meets output 1 of node 2" in real["closed form"]
    assert "node 0 has a symbolic dimension d" in real["path sums"]
    assert "from n to n + 1" in real["induction"] and "neither side" in real["induction"]
    sign = limits("no pair gates")
    assert "right side: chain box 0: a copy does not hand" in sign["closed form"]
    assert "claim for one copy less put in" in sign["induction"]
    assert "the dimension d, no number" in sign["bounded width"]


def test_a_limit_of_the_search_is_named() -> None:
    few = limits("twiddle sign", saturation_limits=SaturationLimits(max_iterations=0))
    assert "max_iterations = 0" in few["rewriting"]
    assert "max_depth is used up" in limits("twiddle sign", max_depth=0)["induction"]
    off = limits("twiddle sign", use_symbolic=False, use_saturation=False, use_induction=False)
    assert all("switched off" in off[name] for name in ("rewriting", "closed form", "induction"))


def test_the_rules_for_general_boxes_name_what_stopped_them(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    chain, closed = shifted()
    cut = f"was cut off at {family_proof.GOALS} equations."
    assert cut in decide_equal(chain, closed).why
    assert "at given values only" in prove(chain, closed).why
    pair = [parse_dsl(SITE.replace("2*k/d", f"{x}*k/d")) for x in ("j", "(n-1-j)")]
    ring = [parse_dsl(f"{text}\nscalar 2") for text in EQUATIONS["ring"][:2]]
    assert decide_equal(*ring).verdict is EqualityVerdict.EQUAL
    texts = [SITE.replace("2*k/d", f"{x}*k/d") for x in ("j", "(n-1-j)")]
    scaled = [parse_dsl(f"{text}\nscalar 2") for text in texts]
    with monkeypatch.context() as few:
        few.setattr(family_proof, "default_ways", lambda: (("copies",),))
        for one in (pair, scaled):
            assert "give no proof, which says nothing about equality" in decide_equal(*one).why
    apart = [parse_dsl(f"{text}\nscalar {x}") for text, x in zip(texts, ("2", "3"), strict=True)]
    assert (
        "do not cover a scalar next to"
        in undecided.general_boxes((apart[0], apart[1]), searched=True).said
    )
    boxed = [
        parse_dsl(f"{text}\ncopy scalar V: {x}")
        for text, x in zip(EQUATIONS["ring"][:2], ("2", "3"), strict=True)
    ]
    assert (
        "do not cover a scalar on a box next to"
        in undecided.general_boxes((boxed[0], boxed[1]), searched=True).said
    )
    assert "give no proof" in undecided.general_boxes((boxed[0], boxed[0]), searched=True).said
    monkeypatch.setattr(family_proof, "DEPTH", -1)
    assert "was cut off at depth -1." in decide_equal(*pair).why
    assert "was cut off at depth -1." in decide_equal(*scaled).why


def test_a_real_shift_is_named() -> None:
    for declared, amount, named in (("", "s", True), ("count s\n", "s", False), ("", "5", False)):
        text = f"dim d\ncount n\n{declared}a = X(1 -> 1, d^n) phase{{k: -{amount}*k/d^n}}\n"
        diagram = parse_dsl(text + "inputs a.in0\noutputs a.out0\n")
        assert ("only at integer values of s," in why(diagram)) is named


def test_a_copy_index_is_no_symbol_of_the_pair() -> None:
    text = why(parse_dsl("dim d\n" + ALTERED["shift 3 and 4"][1]))
    assert "over the count n at every dimension d," in text


def test_the_shell_prints_the_sentences() -> None:
    session = Session()
    left, right = ("; ".join(text.splitlines()) for text in EQUAL["chain undone"])
    assert run(session, left).ok
    outcome = run(session, f"prove against {right}")
    assert not outcome.ok
    assert "why: prove looks for" in format_outcome(outcome)


def linked(count: int, dim: str = "d", kind: str = "X") -> Diagram:
    """Copies of a node per wire, ``count`` wires from copy to copy."""
    nodes = ", ".join(f"u{i} = {kind}(1 -> 1, {dim}) phase{{1: 1/3}}" for i in range(count))
    links = ", ".join(f"u{i}.out0 -> u{i}.in0" for i in range(count))
    ins, outs = (", ".join(f"u{i}.{x}" for i in range(count)) for x in ("in0", "out0"))
    head = f"dim {dim}\n" if dim == "d" else ""
    return parse_dsl(
        f"{head}count n\nrepeat n as A: {nodes}\nchain A: {links}\ninputs {ins}\noutputs {outs}"
    )


def test_the_counter_sentence_is_said_of_three_linked_wires_at_every_dimension() -> None:
    assert undecided.COUNTERS in why(linked(3))
    assert undecided.COUNTERS not in why(linked(2))
    assert undecided.COUNTERS not in why(linked(3, "literal 2"))
    assert undecided.COUNTERS not in why(linked(3, kind="Z"))


LOST = "error return without exception set"


@pytest.mark.parametrize(
    "exc",
    [
        MemoryError(),
        SystemError(LOST),
        SystemError("<f> returned NULL without setting an exception"),
    ],
)
@pytest.mark.parametrize("compare", [decide_general, decide_equal, prove, prove_general])
def test_a_comparison_out_of_memory_raises_a_memory_error(
    monkeypatch: pytest.MonkeyPatch, compare: Any, exc: Exception
) -> None:
    def stop(*_args: object, **_kwargs: object) -> None:
        raise exc

    with monkeypatch.context() as patch:
        patch.setattr("archytaszx.semantics.restrict.subst_pair", stop)
        with pytest.raises(MemoryError):
            compare(copies("1/8"), copies("1/4"), restrict="n = 3", family_first=False)
        exc = SystemError("bad call")
        with pytest.raises(SystemError, match="bad call"):
            compare(copies("1/8"), copies("1/4"), restrict="n = 3", family_first=False)
    found = decide_general(copies("1/8"), copies("1/4"), restrict="n = 3", family_first=False)
    assert found.claims_unequal


def test_a_text_read_out_of_memory_is_a_memory_error(monkeypatch: pytest.MonkeyPatch) -> None:
    def stop(*_args: object) -> None:
        raise SystemError(LOST)

    with monkeypatch.context() as patch:
        patch.setattr("archytaszx.repl.parser._require_text", stop)
        outcome = run(Session(), "a = Z(1 -> 1, 2); inputs a.in0; outputs a.out0")
    assert format_outcome(outcome).splitlines()[0] == "error: MemoryError"


@pytest.mark.parametrize("name", ["decide", "prove", "normalize"])
def test_the_shell_prints_a_lost_memory_error_and_goes_on(
    monkeypatch: pytest.MonkeyPatch, name: str
) -> None:
    def stop(*_args: object) -> None:
        raise SystemError(LOST)

    left, right = ("; ".join(text.splitlines()) for text in EQUAL["chain undone"])
    session = Session()
    assert run(session, left).ok
    with monkeypatch.context() as patch:
        patch.setattr("archytaszx.repl.commands.COMMANDS", {**COMMANDS, name: stop})
        outcome = run(session, f"{name} against {right}")
        assert not outcome.ok
        assert format_outcome(outcome).splitlines()[0] == "error: MemoryError"
    assert format_outcome(run(session, f"decide against {right}")).startswith("decide: equal")
