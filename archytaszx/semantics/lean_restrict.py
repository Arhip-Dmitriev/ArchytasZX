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

"""Lean exports of restricted theorems.

:func:`corollary` reads the final theorem of an export (the last declared of
``main_diagrams_original``, ``main_diagrams`` and the named theorem): its binders and statement,
split at the top-level ``:=``. The corollary states that theorem at each clause of a
restriction: ``n = v`` drops the binder of ``n`` and writes ``v`` for it, ``n >= c`` adds the
hypothesis ``c ≤ n`` after it, ``n = a*m + c`` binds ``m`` and writes ``(a * m + c)``, a shift
``n = c + a*m`` binds ``m`` (over ``ℤ`` at a rational scale) with the hypotheses of its range and
excluded values, a side condition adds its hypotheses after ``n``, ``d = v`` writes ``v`` for
``d``; a hypothesis binder left without free variables is discharged by ``norm_num``. Its proof
applies the final theorem.
"""

from __future__ import annotations

import math
import re
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction

from archytaszx.semantics.lean_stated import carry
from archytaszx.semantics.restrict import (
    DIMENSION,
    EQ,
    GE,
    MULTIPLICITY,
    SHIFT,
    SIDE,
    Clause,
    Domain,
)

_OPEN = "([{⟨"
_CLOSE = ")]}⟩"


class RestrictUnsupported(Exception):
    """An export whose final theorem the corollary does not read."""


@dataclass(frozen=True, slots=True)
class _Binder:
    """One binder group ``(names : type)``, its bracket kept."""

    open: str
    names: tuple[str, ...]
    type: str

    def text(self) -> str:
        close = _CLOSE[_OPEN.index(self.open)]
        return f"{self.open}{' '.join(self.names)} : {self.type}{close}"


def _group(text: str, start: int) -> int:
    """The index just past the bracket group opening at ``start``."""
    depth = 0
    for i in range(start, len(text)):
        ch = text[i]
        if ch in _OPEN:
            depth += 1
        elif ch in _CLOSE:
            depth -= 1
            if depth == 0:
                return i + 1
    raise RestrictUnsupported("unbalanced brackets in the theorem")


def _binders(text: str) -> tuple[list[_Binder], str]:
    """The leading binder groups of ``text`` and the rest."""
    out: list[_Binder] = []
    rest = text.lstrip()
    while rest and rest[0] in "({[":
        end = _group(rest, 0)
        inner = rest[1 : end - 1]
        names, sep, kind = inner.partition(":")
        if not sep:
            raise RestrictUnsupported(f"a binder without a type: {rest[:end]}")
        out.append(_Binder(rest[0], tuple(names.split()), kind.strip()))
        rest = rest[end:].lstrip()
    return out, rest


def _split_proof(text: str) -> str:
    """``text`` up to its first ``:=`` outside brackets."""
    depth = 0
    for i, ch in enumerate(text):
        if ch in _OPEN:
            depth += 1
        elif ch in _CLOSE:
            depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            return text[:i]
    raise RestrictUnsupported("the theorem has no proof")


def _final(source: str, name: str) -> tuple[str, list[_Binder], str]:
    """The final theorem's name, all its binders (signature, then each leading ``∀`` group and
    each leading guard ``c ≤ v →``, or ``c < v →`` followed by a ``∀``, as a hypothesis binder)
    and its statement body: the last declared of ``name_diagrams_original``, ``name_diagrams``
    and ``name``."""
    names = "|".join(re.escape(c) for c in (f"{name}_diagrams_original", f"{name}_diagrams", name))
    found = list(re.finditer(rf"^theorem ({names})(?![\w'])", source, re.MULTILINE))
    if not found:
        raise RestrictUnsupported(f"no theorem {name} in the export")
    candidate = found[-1][1]
    head = _split_proof(source[found[-1].end() :])
    binders, rest = _binders(head)
    if not rest.startswith(":"):
        raise RestrictUnsupported("the theorem's statement does not follow its binders")
    body = rest[1:].strip()
    while True:
        if body.startswith("∀"):
            more, after = _binders(body[1:])
            if not more:
                plain = re.match(r"\s*([^:,()]+?)\s*:\s*([^,]+?)\s*,", body[1:])
                if plain is None:
                    raise RestrictUnsupported("a ∀ statement this reader does not parse")
                more = [_Binder("(", tuple(plain[1].split()), plain[2])]
                after = body[1 + plain.end() - 1 :]
            if not after.startswith(","):
                raise RestrictUnsupported("a ∀ statement without a comma")
            binders += more
            body = after[1:].strip()
            continue
        guard = re.match(r"(\d+) (≤|<) ([A-Za-z_][\w']*) → ", body)
        if guard is None or (guard[2] == "<" and not body[guard.end() :].startswith("∀")):
            return candidate, binders, body
        binders.append(_Binder("(", (f"h_{guard[3]}",), f"{guard[1]} {guard[2]} {guard[3]}"))
        body = body[guard.end() :]


def _sub(text: str, var: str, value: str) -> str:
    return re.sub(rf"(?<![\w'.₀-₉]){re.escape(var)}(?![\w'₀-₉])", value, text)


def _num(value: object) -> str:
    """A rational literal for a Lean real expression."""
    text = str(value)
    return f"({text})" if "/" in text or text.startswith("-") else text


def _natural(domain: Domain) -> Domain:
    """The bounds and excluded values of ``domain`` among the natural numbers;
    :class:`RestrictUnsupported` when it holds none."""
    lo, hi = domain.lo, domain.hi
    if lo is not None:
        whole = math.floor(lo) + 1 if domain.lo_strict else math.ceil(lo)
        lo = Fraction(max(whole, 0))
    if hi is not None:
        hi = Fraction(math.ceil(hi) - 1 if domain.hi_strict else math.floor(hi))
        if hi < (lo or 0):
            raise RestrictUnsupported("no natural number meets the clause")
    excluded = tuple(v for v in domain.excluded if v.denominator == 1 and v >= 0)
    return Domain(lo, False, hi, False, excluded=excluded)


def _hypotheses(
    name: str, expr: str, domain: Domain, tag: str, natural: bool = False
) -> list[_Binder]:
    """The hypotheses a Domain puts on ``expr``, over the natural numbers if ``natural``, named
    after ``name`` and ``tag``."""
    if natural:
        domain = _natural(domain)
    out: list[_Binder] = []
    if domain.lo is not None:
        op = "<" if domain.lo_strict else "≤"
        out.append(_Binder("(", (f"h_{name}_{tag}_lo",), f"{_num(domain.lo)} {op} {expr}"))
    if domain.hi is not None:
        op = "<" if domain.hi_strict else "≤"
        out.append(_Binder("(", (f"h_{name}_{tag}_hi",), f"{expr} {op} {_num(domain.hi)}"))
    for k, v in enumerate(domain.excluded):
        out.append(_Binder("(", (f"h_{name}_{tag}_ne{k}",), f"{expr} ≠ {_num(v)}"))
    return out


def _whole(clause: Clause) -> list[str]:
    """The text of ``clause`` when its symbol, a real number, has a binder over ``ℕ``;
    :class:`RestrictUnsupported` when a value it allows by a substitution is no natural number."""
    if clause.form == EQ:
        if Fraction(clause.c).denominator != 1 or clause.c < 0:
            raise RestrictUnsupported(f"{clause.symbol} = {clause.c} is no natural number")
        return []
    if clause.form == SHIFT:
        parts = [Fraction(clause.a), Fraction(clause.c)]
        if clause.q or any(x.denominator != 1 or x < 0 for x in parts):
            raise RestrictUnsupported(
                f"{clause.symbol} = {clause.expression()} takes values that are no natural numbers"
            )
    if clause.kind in ("", MULTIPLICITY, DIMENSION):
        return []
    return [clause.text() or f"a condition on {clause.symbol}"]


_WHOLE = "stated in Lean at whole numbers only"

JOIN_CHUNK = 1 << 22
"""The characters of an export copied at a time by :func:`_joined`."""


def _joined(source: str, parts: Sequence[str | tuple[int, int]]) -> str:
    """The texts of ``parts``, a pair ``(i, j)`` standing for ``source[i:j]``, appended in
    place."""
    out = ""
    for part in parts:
        if isinstance(part, str):
            out += part
            continue
        start, stop = part
        for i in range(start, stop, JOIN_CHUNK):
            out += source[i : min(i + JOIN_CHUNK, stop)]
    return carry(out, source)


def _stripped(source: str, stop: int) -> int:
    """The length of ``source[:stop].rstrip()``."""
    while stop and source[stop - 1].isspace():
        stop -= 1
    return stop


def _noted(source: str, note: str | None) -> tuple[list[str | tuple[int, int]], int]:
    """The parts of :func:`header` before a position of ``source``, and the position."""
    if note is None:
        return [], 0
    if source.startswith("/-"):
        end = source.index("-/")
        lines = "".join(f"  {line}\n" for line in note.splitlines())
        return [(0, _stripped(source, end)), f"\n{lines}"], end
    return [f"/-\n{note}\n-/\n"], 0


def corollary(
    source: str,
    clauses: Sequence[Clause],
    name: str = "main",
    var: Callable[[str], str] = lambda s: s,
    note: str | None = None,
) -> str:
    """``source``, with ``note`` added by :func:`header`, followed by the final theorem
    stated at ``clauses`` (see the module docstring); a symbol ``n`` is read as the binder
    ``p_n`` of an export over index ranges, refused when there is none; the header lists the
    clauses that the theorem does not state."""
    final, binders, body = _final(source, name)
    held = {n for b in binders for n in b.names}
    ranged = "\nnamespace General\n" in source

    def bound(symbol: str) -> str:
        if not ranged:
            return var(symbol)
        plain = "p_" + re.sub(r"\W", "_", symbol.replace("·", ""))
        if plain not in held:
            raise RestrictUnsupported(f"the export over index ranges has no binder of {symbol}")
        return plain

    values: dict[str, str] = {}
    after: dict[str, list[_Binder]] = {}
    fresh: dict[str, str] = {}
    integral: set[str] = set()
    naturals = {n for b in binders if b.type in ("ℕ", "Nat") for n in b.names}
    reals = {n for b in binders if b.type == "ℝ" for n in b.names}
    whole: list[str] = []

    def cast(text: str, v: str, value: str) -> str:
        """``text`` with each cast of ``v`` a cast of ``value`` from the type of ``v``."""
        if v in reals:
            return re.sub(rf"\({re.escape(v)} : ℂ\)", f"(({value} : ℝ) : ℂ)", text)
        if v in fresh and fresh[v] not in integral and v in naturals:
            return re.sub(rf"\({re.escape(v)} : ([ℂℝ])\)", rf"(({value} : ℕ) : \1)", text)
        return text

    for clause in clauses:
        v = bound(clause.symbol)
        if v in naturals:
            whole += _whole(clause)
        if clause.form == SIDE and clause.domain is not None:
            after.setdefault(v, []).extend(_hypotheses(v, v, clause.domain, "side", v in naturals))
            continue
        if clause.form == GE:
            after.setdefault(v, []).append(_Binder("(", (f"h_{v}_ge",), f"{clause.c} ≤ {v}"))
            continue
        if not clause.substitutes:
            continue
        if clause.form == SHIFT:
            m = var(clause.fresh)
            fresh[v] = m
            term = f"({m} : ℝ)" if clause.q else m
            values[v] = f"({_num(clause.c)} + {_num(clause.a)} * {term})"
            if clause.q:
                integral.add(m)
            hyps: list[_Binder] = []
            if clause.fresh_domain is not None:
                hyps += _hypotheses(m, m, clause.fresh_domain, "fresh", v in naturals)
            if clause.domain is not None and clause.domain.excluded:
                excluded = Domain(excluded=clause.domain.excluded)
                hyps += _hypotheses(v, values[v], excluded, "ne", v in naturals)
            after.setdefault(v, []).extend(hyps)
            continue
        if clause.form == EQ:
            nat = next((b.type for b in binders if v in b.names and b.type in ("ℕ", "Nat")), None)
            values[v] = f"({clause.c} : {nat})" if nat else _num(clause.c)
        else:
            m = var(clause.fresh)
            fresh[v] = m
            values[v] = f"({clause.a} * {m} + {clause.c})"
    for v, value in values.items():
        after[v] = [_Binder(h.open, h.names, _sub(h.type, v, value)) for h in after.get(v, [])]
    lost: set[str] = set()
    stated: list[_Binder] = []
    args: list[str] = []
    for b in binders:
        kind = b.type
        for v, value in values.items():
            kind = _sub(cast(kind, v, value), v, value)
        bare = re.sub(r"\(\s*-?\d+\s*:\s*(?:ℕ|Nat)\s*\)", "0", kind)
        closed = b.open == "(" and kind != b.type and not re.search(r"[A-Za-z_]", bare)
        kept: list[str] = []
        for n in b.names:
            if closed:
                args.append("(by norm_num)")
                continue
            if n in fresh and fresh[n] in integral:
                stated.append(_Binder("(", (fresh[n],), "ℤ"))
                arg = values[n]
            elif n in fresh:
                kept.append(fresh[n])
                arg = values[n]
            elif n in values:
                arg = values[n]
            else:
                kept.append(n)
                arg = n
            if b.open == "(":
                args.append(arg)
        if kept:
            stated.append(_Binder(b.open, tuple(kept), kind))
        for n in b.names:
            hyps = after.get(n, [])
            kept_hyps = [h for h in hyps if b.type != "ℂ" or not re.search("[≤<]", h.type)]
            stated.extend(kept_hyps)
            if len(kept_hyps) < len(hyps):
                lost.add(n)
    for v, value in values.items():
        body = _sub(cast(body, v, value), v, value)
    label = "at" if all(c.form == EQ for c in clauses if c.substitutes) else "restricted"
    named = [c for c in clauses if c.text()]
    text = ", ".join(c.text() for c in named if bound(c.symbol) in held - lost)
    free = [c.text() for c in named if bound(c.symbol) not in held - lost]
    known = {c.symbol for c in named}
    free += [
        f"a condition on {c.symbol}"
        for c in clauses
        if not c.text() and bound(c.symbol) not in held - lost and c.symbol not in known
    ]
    notes = [] if note is None else [note]
    if free:
        left = ", ".join(free)
        notes.append(f"not stated in Lean: {left}; the last theorem has no such hypothesis")
    if whole:
        notes.append(f"{_WHOLE}: {', '.join(whole)}")
    note = "\n".join(notes) if notes else None
    sig = " ".join(b.text() for b in stated)
    decl = (
        f"/-- The final theorem{f' at {text}' if text else ', unchanged'}. -/\n"
        f"theorem {name}_{label}{' ' + sig if sig else ''} :\n    {body} :=\n"
        f"  {final}{' ' + ' '.join(args) if args else ''}\n"
    )
    marker = re.search(r"^end [^\n]*\s*\Z", source, re.MULTILINE)
    parts, start = _noted(source, note)
    cut = len(source) if marker is None else marker.start()
    parts += [(start, _stripped(source, cut)), f"\n\n{decl}"]
    if marker is not None:
        parts += ["\n", (cut, len(source))]
    return _joined(source, parts)


def header(source: str, note: str) -> str:
    """``source`` with ``note`` added as the last lines of its leading comment."""
    parts, start = _noted(source, note)
    return _joined(source, [*parts, (start, len(source))])


def narrower(
    source: str,
    dimensions: Sequence[str],
    others: Sequence[str],
    clauses: Sequence[Clause] = (),
    name: str = "main",
    var: Callable[[str], str] = lambda s: s,
) -> str:
    """``source`` with a header line for each symbol whose values the final theorem does not all
    state: ``others`` are phases and exponents of any value, ``dimensions`` start at 1."""
    try:
        _, binders, _ = _final(source, name)
    except RestrictUnsupported:
        return source
    head = source[: source.index("-/")] if source.startswith("/-") else ""
    types = {n: b.type for b in binders for n in b.names}
    given = {x for c in clauses for x in (c.symbol, c.fresh)}
    lines = []
    for symbol in dict.fromkeys((*dimensions, *others)):
        v = next((x for x in (var(symbol), f"p_{symbol}") if x in types), None)
        if v is None:
            if "\naxiom " in source and symbol not in given:
                lines.append(f"{symbol} is not written in the last theorem, its diagrams are names")
            continue
        low = 0
        for b in binders:
            for m in re.finditer(rf"(\d+) ([≤<]) {re.escape(v)}(?![\w'])", b.type):
                low = max(low, int(m[1]) + (m[2] == "<"))
        if symbol in dimensions:
            if low > 1 and "the theorem is for" not in head and symbol not in given:
                lines.append(f"{symbol} >= 1 is allowed, the last theorem is for {v} >= {low}")
        elif types[v] in ("ℕ", "Nat") and not (symbol in given and _WHOLE in head):
            values = f"whole numbers {v} >= {low} only"
            lines.append(f"{symbol} can be any number, the last theorem is for {values}")
    return header(source, "\n".join(lines)) if lines else source


def shift_corollary(source: str, clauses: Clause | Sequence[Clause], name: str = "main") -> str:
    """``source`` followed by its final theorem at ``n = k + c`` restated over ``n`` for each
    clause ``n >= c`` (``n = k + c``) of ``clauses``: the binder of ``k`` replaced by ``n`` and
    the hypothesis ``c ≤ n``, proved by writing ``n`` as ``k + c``; a clause ``n = a*k + c``
    with ``a > 1`` keeps its binder ``k``; ``source`` unchanged when every clause is
    ``n = c``. With one clause its binder is the last; with several, each clause's binder is
    the one whose value ``(k + c)``, ``(a * k)`` or ``((a * k) + c)`` the statement holds."""
    group = [clauses] if isinstance(clauses, Clause) else list(clauses)
    group = [c for c in group if c.form != EQ]
    if not group:
        return source
    final, binders, body = _final(source, name)
    plain = [
        x
        for b in binders
        if b.open == "(" and b.type in ("ℕ", "Nat") and len(b.names) == 1
        for x in b.names
    ]
    if len(group) == 1:
        if not binders or binders[-1].open != "(" or len(binders[-1].names) != 1:
            raise RestrictUnsupported("the final theorem does not end in its step binder")
        steps = {binders[-1].names[0]: group[0]}
    else:
        steps = _step_binders(group, plain, body)
    taken = {x for b in binders for x in b.names}
    renamed: dict[str, str] = {}
    hyps: dict[str, _Binder] = {}
    obtains: list[str] = []
    for k, clause in steps.items():
        if clause.a != 1:
            continue
        n = clause.symbol if clause.symbol not in taken else f"{clause.symbol}'"
        taken.add(n)
        if clause.c == 0:
            continue
        plus = f"({k} + {clause.c})"
        if plus not in body:
            raise RestrictUnsupported("the final theorem is not stated at k + c")
        body = body.replace(plus, n)
        renamed[k] = n
        hyps[k] = _Binder("(", (f"h_{n}_ge",), f"{clause.c} ≤ {n}")
        obtains.append(
            f"  obtain ⟨{k}, rfl⟩ : ∃ {k}, {n} = {k} + {clause.c} := ⟨{n} - {clause.c}, by omega⟩\n"
        )
    stated: list[_Binder] = []
    for b in binders:
        if len(b.names) == 1 and b.names[0] in renamed:
            k = b.names[0]
            stated += [_Binder("(", (renamed[k],), b.type), hyps[k]]
        else:
            stated.append(b)
    args = [x for b in binders if b.open == "(" for x in b.names]
    sig = " ".join(b.text() for b in stated)
    text = ", ".join(c.text() for c in group)
    over = ", ".join(renamed.get(k, k) for k in steps)
    if not obtains:
        decl = (
            f"/-- The final theorem at {text}, over {over}. -/\n"
            f"theorem {name}_restricted {sig} :\n    {body} :=\n  {final} {' '.join(args)}\n"
        )
    else:
        decl = (
            f"/-- The final theorem at {text}, over {over}. -/\n"
            f"theorem {name}_restricted {sig} :\n    {body} := by\n{''.join(obtains)}"
            f"  exact {final} {' '.join(args)}\n"
        )
    return _before_end(source, decl)


def _step_binders(group: Sequence[Clause], plain: Sequence[str], body: str) -> dict[str, Clause]:
    """Each clause's step binder among ``plain``: the one binder whose value the statement
    holds, in clause order."""
    out: dict[str, Clause] = {}
    for clause in group:

        def value(k: str, clause: Clause = clause) -> str:
            base = k if clause.a == 1 else f"({clause.a} * {k})"
            return f"({base} + {clause.c})" if clause.c else base

        hits = [
            k
            for k in plain
            if k not in out
            and (
                re.search(rf"(?<![\w'.]){re.escape(value(k))}(?![\w'])", body)
                if clause.c or clause.a != 1
                else False
            )
        ]
        if clause.c == 0 and clause.a == 1:
            continue
        if len(hits) != 1:
            raise RestrictUnsupported(f"no single step binder for {clause.text()}")
        out[hits[0]] = clause
    return out


def _before_end(source: str, decl: str) -> str:
    """``source`` with ``decl`` before its closing ``end``."""
    marker = re.search(r"^end [^\n]*\s*\Z", source, re.MULTILINE)
    if marker is None:
        return carry(f"{source.rstrip()}\n\n{decl}", source)
    text = f"{source[: marker.start()].rstrip()}\n\n{decl}\n{source[marker.start() :]}"
    return carry(text, source)
