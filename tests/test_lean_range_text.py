"""Texts with general boxes read as Lean reads them, and tied to their export."""

from __future__ import annotations

from collections.abc import Callable
from typing import Any

import pytest

from archytaszx.repl import commands
from archytaszx.repl.parser import parse_dsl
from archytaszx.semantics import kernel, lean_range_bridge
from archytaszx.semantics.decide import decide_equal
from archytaszx.semantics.lean_range_bridge import DIFFER, STATED, text_theorem, with_ranges_text
from archytaszx.semantics.lean_range_steps import RangeExport
from archytaszx.semantics.lean_range_text import RangeUnread, read_ranges
from tests.test_as_written import compared

CHAIN = """dim d
count n
v = Z(1 -> 1) phase{k: k/d}
repeat j<n as A: v
link v.out0[j] -> v.in0[j+1] when j+1<n
inputs v.in0[0] when n>=1
outputs v.out0[n-1] when n>=1"""
SPLIT = CHAIN.replace("k/d}", "k/(2*d)}\nw = Z(1 -> 1) phase{k: k/(2*d)}").replace(
    "A: v\nlink v.out0[j] -> v.in0[j+1]",
    "A: v, w\nwire v.out0 -- w.in0\nlink w.out0[j] -> v.in0[j+1]",
)
RIGHT = SPLIT.replace("outputs v", "outputs w")


def test_a_chain_is_read_with_its_ranges() -> None:
    s = read_ranges(CHAIN, ["n", "d"])
    below = ("and", ("le", ("num", 0), ("var", "j")), ("lt", ("var", "j"), ("var", "n")))
    assert [g.names for g in s.home] == [("j",)] and s.home[0].cond == below
    ((port, out), (other, into)) = s.links[0].ends
    assert (port, out) == (("v", True, 0), (("var", "j"),))
    assert (other, into) == (("v", False, 0), (("+", ("var", "j"), ("num", 1)),))
    assert [f.ends[0][1] for f in s.slots] == [(("num", 0),), (("-", ("var", "n"), ("num", 1)),)]


@pytest.mark.parametrize(
    ("old", "new", "why"),
    [
        ("j+1<n", "j%n=0", "by something else than a number"),
        ("j<n as", "w in 2^n as", "words of digits"),
        ("phase{k: k/d}", "phase{k: k/(n-4)}", "not surely positive"),
        ("phase{k: k/d}", "phase{k: k*z/d}", "names z"),
        ("v.in0[j+1]", "v.in0[j*n]", "no sum of indices"),
        ("v.in0[j+1]", "v.in0[j, 1]", "another number of indices"),
        ("count n", "count n\nscalar 2*z", "another name or function"),
    ],
)
def test_a_form_without_a_reading_is_named(old: str, new: str, why: str) -> None:
    assert old in CHAIN
    with pytest.raises(RangeUnread, match=why):
        read_ranges(CHAIN.replace(old, new), ["n", "d"])


def test_the_export_is_tied_to_the_texts_it_was_made_from() -> None:
    a, b = parse_dsl(CHAIN), parse_dsl(RIGHT)
    proof = decide_equal(a, b).proof
    assert isinstance(proof, kernel.Theorem)
    source = kernel.lean(proof)
    full = with_ranges_text(source, a, b, (CHAIN, RIGHT))
    assert "theorem main_text" in full and "SameG" in full and "sorry" not in full
    assert "import ArchytasZX.ReadRange" in full
    for old, new in (
        ("phase{k: k/d}", "phase{k: 2*k/d}"),
        ("j+1<n", "j+2<n"),
        ("[j+1]", "[j+2]"),
        ("j<n as", "j<n+1 as"),
        ("[n-1]", "[0]"),
        ("in0[0] when n>=1", "in0[0]"),
        ("Z(", "X("),
    ):
        assert old in CHAIN
        with pytest.raises(RangeUnread):
            with_ranges_text(source, a, b, (CHAIN.replace(old, new), RIGHT))
    with pytest.raises(RangeUnread):
        with_ranges_text(source, a, b, (RIGHT, CHAIN))


def test_a_file_too_large_for_lean_has_no_text_statement(monkeypatch: pytest.MonkeyPatch) -> None:
    a, b = parse_dsl(CHAIN), parse_dsl(RIGHT)
    proof = decide_equal(a, b).proof
    assert isinstance(proof, kernel.Theorem)
    source = kernel.lean(proof)
    monkeypatch.setattr(lean_range_bridge, "_LARGEST", len(source))
    with pytest.raises(RangeUnread, match="over 8 GB"):
        with_ranges_text(source, a, b, (CHAIN, RIGHT))


def test_a_level_past_the_dimension_is_refused() -> None:
    """Level 2 has no phase at d = 2; with d>=3 the theorem says that it is below d."""
    texts = [t.replace("{k: k/d}", "{1: 1/4, 2: 3/2}") for t in (CHAIN, RIGHT)]
    texts[1] = texts[1].replace("k: k/(2*d)", "1: 1/8, 2: 3/4")
    for size, why in (("dim d", "level 2 can be past d"), ("dim d>=3", "")):
        pair = [t.replace("dim d", size) for t in texts]
        a, b = map(parse_dsl, pair)
        proof = decide_equal(a, b).proof
        assert isinstance(proof, kernel.Theorem)
        source = kernel.lean(proof)
        if why:
            with pytest.raises(RangeUnread, match=why):
                with_ranges_text(source, a, b, pair)
        else:
            assert "(2 : ℤ) < (p_d : ℤ)" in with_ranges_text(source, a, b, pair)


def test_inputs_are_not_taken_for_outputs() -> None:
    text = "dim d\ncount n\nv = Z(0 -> 1)\nrepeat j<n as A: v\noutputs v.out0[j]\n"
    texts = [text, text.replace("0 -> 1", "1 -> 0").replace("outputs v.out0", "inputs v.in0")]
    out = RangeExport()
    with pytest.raises(RangeUnread, match="on other sides"):
        text_theorem(out, [out.fam(parse_dsl(t)) for t in texts], texts)


def test_an_export_over_words_says_what_it_leaves_out() -> None:
    text = "dim d; count n; {x} = Z(1 -> 1, d); repeat w in 2^n as V: {x}; "
    text += "inputs {x}.in0[w]; outputs {x}.out0[w]"
    session, said = compared(text.replace("{x}", "v"), text.replace("{x}", "u"))
    assert "equal" in said
    said = " ".join(commands.format_outcome(commands.run(session, "certificate lean")).split())
    reason = "outside the Lean reader of texts; the theorem is about the two families that the "
    reason += (
        "program wrote out, and that they are the diagrams of the texts is not checked by Lean"
    )
    assert said.count(reason) == 2 and "theorem main_text" not in said


def test_certificate_lean_ends_in_the_texts() -> None:
    bare = CHAIN.removeprefix("dim d\n"), RIGHT.removeprefix("dim d\n")
    for pair, added in (((CHAIN, RIGHT), False), (bare, True)):
        session, _ = compared(*pair)
        said = commands.format_outcome(commands.run(session, "certificate lean"))
        assert STATED in said and "theorem main_text" in said and "encoding-level" not in said
        assert ("the line dim d is added in T0 and T1" in said) == added
    session, _ = compared(CHAIN.replace("k/d}", "2*k/d}"), RIGHT)
    said = commands.format_outcome(commands.run(session, "certificate lean"))
    assert DIFFER in said and "SameG" not in said and "sorry" not in said
    assert "theorem main_text :\n    ∃ (p_n p_d : ℕ) (hp : " in said
    assert 'DifferG [("n", p_n), ("d", p_d)] T0 T1' in said


def test_a_phase_with_a_count_in_its_exponent_is_exported_without_axioms() -> None:
    texts = [x.replace("d)}", "2^(j+2))}").replace("k/d}", "2*k/2^(j+2)}") for x in (CHAIN, RIGHT)]
    texts[1] = texts[1].replace("k/(2*2^(j+2))", "k/2^(j+2)")
    a, b = map(parse_dsl, texts)
    proof = decide_equal(a, b).proof
    assert isinstance(proof, kernel.Theorem)
    source = with_ranges_text(kernel.lean(proof), a, b, texts)
    assert "\naxiom " not in source and "theorem main_text" in source
    with pytest.raises(RangeUnread, match="rests on axioms"):
        with_ranges_text(
            source.replace("\ntheorem main ", "\naxiom x : 0 = 1\n\ntheorem main "), a, b, texts
        )


@pytest.mark.parametrize(
    ("said", "value"),
    [
        ("j%2", lambda j, n: j % 2),
        ("-j%2", lambda j, n: -(j % 2)),
        ("-j//2 + 3", lambda j, n: 3 - j // 2),
        ("2*j%3 + n", lambda j, n: 2 * j % 3 + n),
        ("(j + n)%3*2 - 1", lambda j, n: (j + n) % 3 * 2 - 1),
        ("j - (n - 1)//4", lambda j, n: j - (n - 1) // 4),
    ],
)
def test_quotients_and_remainders_bind_as_products(
    said: str, value: Callable[[int, int], int]
) -> None:
    s = read_ranges(CHAIN.replace("v.in0[j+1]", f"v.in0[{said}]"), ["n", "d"])
    (term,) = s.links[0].ends[1][1]
    for j, n in ((0, 0), (3, 1), (4, 0), (7, 5)):
        assert _value(term, {"j": j, "n": n}) == value(j, n)


def _value(e: tuple[Any, ...], at: dict[str, int]) -> int:
    if e[0] in ("num", "var"):
        return at[e[1]] if e[0] == "var" else int(e[1])
    if e[0] == "neg":
        return -_value(e[1], at)
    a, b = _value(e[1], at), _value(e[2], at)
    return {"+": a + b, "-": a - b, "*": a * b, "/": a // (b or 1)}[e[0]]


@pytest.mark.parametrize(
    ("scalars", "tactic"),
    [
        (("2^n*sqrt(d)", "sqrt(d)*2^n"), "scal_at"),
        (("(d+1)^2", "d^2+2*d+1"), "scal_ring"),
    ],
)
def test_the_scalars_of_the_texts_are_in_the_statement(
    scalars: tuple[str, str], tactic: str
) -> None:
    texts = [f"{t}\nscalar {s}\n" for t, s in zip((CHAIN, RIGHT), scalars, strict=True)]
    a, b = map(parse_dsl, texts)
    proof = decide_equal(a, b).proof
    assert isinstance(proof, kernel.Theorem)
    source = kernel.lean(proof)
    full = with_ranges_text(source, a, b, texts)
    assert "import ArchytasZX.ReadRangeScal" in full and f"{tactic})" in full
    for text in (CHAIN, f"{CHAIN}\nscalar 3\n", f"{texts[0]}scalar 1\n"):
        with pytest.raises(RangeUnread, match="scalar"):
            with_ranges_text(source, a, b, (text, texts[1]))


def test_a_scalar_that_divides_by_a_count_from_zero_is_refused() -> None:
    texts = [f"{t}\nscalar 1/(n+1)\n" for t in (CHAIN, RIGHT)]
    a, b = map(parse_dsl, texts)
    proof = decide_equal(a, b).proof
    assert isinstance(proof, kernel.Theorem)
    source = kernel.lean(proof)
    assert "scaled1" in with_ranges_text(source, a, b, texts)
    with pytest.raises(RangeUnread, match="what may be 0"):
        with_ranges_text(source, a, b, (texts[0].replace("n+1)\n", "n)\n"), texts[1]))


PAIRS = """dim d
count n
repeat n + 1 as V index j: v = Z(0 -> 3, d)
pairs P of V index m: f = F(d)
left P: v.out1
right P: v.out2
wire v.out1 -- f.in0, f.out0 -- v.out2
outputs v.out0
copy scalar P: d^(1/2)
copy scalar V: d^(-1/2)
"""


def test_the_copies_and_the_pairs_of_a_box_are_ranges() -> None:
    s = read_ranges(PAIRS, ["n", "d"])
    assert [g.names for g in s.home] == [("j",), ("j", "m")]
    legs = dict(s.legs)
    assert legs[("v", True, 1)].cond[-1] == ("lt", ("var", "j"), ("var", "m"))
    assert legs[("v", True, 2)].cond[-1] == ("lt", ("var", "m"), ("var", "j"))
    assert [t for _, t in s.links[1].ends] == [
        (("var", "j"), ("var", "m")),
        (("var", "m"), ("var", "j")),
    ]
    assert [(c.pair, c.scalar[0]) for c in s.copies] == [(False, "^"), (True, "^")]


@pytest.mark.parametrize(
    ("old", "new", "why"),
    [
        ("outputs v.out0", "outputs v.out0, v.out1", "of a pair box"),
        ("0 -> 3, d)", "0 -> 4, d)", "two boundary legs"),
        ("right P: v.out2\n", "", "legs of other ranges"),
        ("scalar P:", "scalar Q:", "something else than a number of copies"),
        ("of V", "of W", "pairs of a box"),
        ("index m", "index j", "another meaning"),
    ],
)
def test_a_box_without_a_reading_as_a_range_is_named(old: str, new: str, why: str) -> None:
    assert old in PAIRS
    text = PAIRS.replace(old, new).replace(
        "outputs v.out0\n", "" if "4" in new else "outputs v.out0\n"
    )
    with pytest.raises(RangeUnread, match=why):
        read_ranges(text, ["n", "d"])


def test_the_texts_of_plain_boxes_are_in_the_statement() -> None:
    left = (
        "dim d\ncount n\nrepeat n as V: v = X(0 -> 1, d), f = F(d)\nwire v.out0 -- f.in0\n"
        "outputs f.out0\ncopy scalar V: d^(1/2)\n"
    )
    right = "dim d; count n; repeat n as V: g = Z(0 -> 1, d); outputs g.out0; scalar d^(n/2)"
    session, said = compared(left, right)
    assert "equal" in said
    said = commands.format_outcome(commands.run(session, "certificate lean"))
    assert STATED in said and "copied_cons" in said


NAMED = """dim d
count n
scalar 2
a = Z(0 -> 1, d)
b = X(1 -> 0, d)
wire a.out0 -- b.in0
repeat n as A index j: a
"""


def test_a_wire_between_two_boxes_with_one_index_name_is_refused(tmp_path: Any) -> None:
    """Every copy of the one box is wired to every copy of the other."""
    apart = NAMED + "repeat n as B index j: b\n"
    with pytest.raises(RangeUnread, match="other ranges"):
        read_ranges(apart, ["d", "n"])
    assert len(read_ranges(NAMED.replace("j: a", "j: a, b"), ["d", "n"]).links) == 1
    session = commands.Session()
    session.names["r"] = parse_dsl(apart.replace("a.out0 -- b.in0", "b.in0 -- a.out0"))
    session.names["l"] = parse_dsl(apart)
    commands.run(session, "load @l")
    commands.run(session, "decide against @r")
    commands.run(session, f"certificate lean {tmp_path / 'x.lean'}")
    file = tmp_path / "x.lean"
    assert not file.exists() or "main_text" not in file.read_text(encoding="utf-8")
