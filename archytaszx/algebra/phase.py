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

"""Symbolic phase values and phase vectors tied to a wire dimension, with spider-fusion addition.

Mathematical model. A qudit Z spider with phase vector (alpha_1, ..., alpha_{d-1})
denotes Sum_{k=0}^{d-1} e^{i alpha_k} |k>^{tensor n} <k|^{tensor m}, with alpha_0 == 0
fixed as gauge (index 0 is not a free phase slot; see :class:`PhaseVector`). Fusing two
same-color spiders adds their phase vectors componentwise -- this is why :class:`Phase`
and :class:`PhaseVector` both define ``+`` and why that operator is exactly spider-fusion
semantics, not a generic convenience.

A :class:`Phase` is stored internally as a sympy expression in *turns*, i.e. fractions of
a full 2*pi rotation, so that ``angle = 2*pi*expr``. This makes a root-of-unity index
natural (``omega_d^j`` corresponds to ``expr = j/d``) and makes "reduce mod 2*pi" into
"reduce mod 1", a purely rational operation when the expression is a concrete rational.

Normalization is deliberately narrow: a turns-expression is reduced modulo one turn only
when it is a concrete sympy Rational. An expression such as ``j/d`` with symbolic ``d``,
or a bare free symbol ``theta``, is left untouched -- there is no sound way to reduce it
mod 1 without knowing its value, and this module never calls a general simplifier and
hopes. Consequently equality is sound but incomplete: two phases that compare equal after
normalization are mathematically equal, but two mathematically equal phases may compare
unequal if this module cannot verify it (e.g. two symbolic expressions that happen to
differ by an integer number of turns). Reporting "not equal" for something unverified is
always preferred here to reporting "equal" for something unverified -- the same contract
:meth:`archytaszx.algebra.dimension.Dim.unify` follows.

The character-sum identity Sum_{k=0}^{d-1} omega_d^{jk} = d * [j == 0 mod d] is out of
scope here. It belongs to :meth:`~archytaszx.algebra.scalar.Scalar.simplify`
and must not be anticipated by this module or by :mod:`archytaszx.algebra.scalar`.
"""

from __future__ import annotations

import functools
import itertools
import math
from collections.abc import Iterator, Mapping
from fractions import Fraction
from typing import TYPE_CHECKING, Union, cast

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.algebra.branch import numeric, simplify, to_complex
from archytaszx.algebra.dimension import Dim

if TYPE_CHECKING:
    from archytaszx.algebra.scalar import Scalar


class PhaseError(Exception):
    """Base class for all errors raised by this module."""


class PhaseDomainError(PhaseError):
    """A value is outside the mathematical domain of phases or phase-vector indices.

    Raised for non-concrete numeric evaluation attempts, out-of-range or negative
    phase-vector indices at a concrete dimension, gauge violations at index 0, addition of
    two vectors over mismatched dimensions, and a substitution assigning a dimension symbol
    a value that is not an exact integer.
    """


class PhaseRealError(PhaseDomainError):
    """A phase that is certainly not real."""


class PhaseGrammarError(PhaseError):
    """A value falls outside the grammar this module accepts.

    Raised for non-exact numeric input (e.g. floats where an exact turns value is
    required) and other malformed constructor arguments.
    """


class PhaseUndefinedError(PhaseGrammarError):
    """A phase has no value at the numbers put in."""


PhaseSymbolKey = Union[str, "Phase"]
PhaseSubstituteValue = Union[int, "sp.Rational", "sp.Expr", "Phase"]


def undefined_text(kind: str, expr: sp.Expr, values: Mapping[sp.Symbol, sp.Expr]) -> str:
    """``the phase k/j is undefined at j = 0``."""
    shown = str(expr.xreplace({INDEX: sp.Symbol("k"), INDEX2: sp.Symbol("k2")})).replace("**", "^")
    at = ", ".join(f"{name} = {value}" for name, value in sorted(values.items(), key=str))
    return f"the {kind} {shown} is undefined at {at}"


def _check_symbol_name(name: str) -> None:
    """Reject a symbol name that is not a bare identifier."""
    if not isinstance(name, str) or not name.isidentifier():
        raise PhaseGrammarError(
            f"symbol name must be a bare identifier, got {name!r}; a name carrying "
            "operator characters builds a symbol that renders identically to an "
            "expression but is a different Phase"
        )


def _turns_symbol(name: str) -> sp.Symbol:
    _check_symbol_name(name)
    return sp.Symbol(name, real=True)


def _suspect(node: sp.Basic) -> bool:
    """True iff ``node`` is I, a function, or a fractional power of a base of unknown sign."""
    if node.is_Pow:
        return not node.exp.is_integer and not node.base.is_nonnegative
    return node is sp.I or bool(node.is_Function)


def _nonreal_number(node: sp.Basic) -> bool:
    """True iff ``node`` has no free symbol and is not real."""
    return not node.free_symbols and (node is sp.I or node.is_real is False)


def _shown_nonzero(value: sp.Expr) -> bool:
    """True iff ``value`` is shown not to vanish identically, by its factors or coefficients."""
    if value.is_zero is False:
        return True
    if not value.free_symbols:
        try:
            return bool(abs(numeric(value, 50)) > sp.Float("1e-30"))
        except ValueError:
            return False
    if value.is_Mul:
        return all(map(_shown_nonzero, value.args))
    if isinstance(value, sp.Abs) or value.is_Pow and value.exp.is_positive:
        return _shown_nonzero(value.args[0])
    if isinstance(value, (sp.sin, sp.cos)):
        angle = sp.expand(value.args[0])
        if not angle.free_symbols or any(s.is_integer for s in angle.free_symbols):
            return False
    elif not value.is_polynomial():
        return False
    else:
        angle = value
    return angle.is_polynomial() and any(
        map(_shown_nonzero, sp.Poly(angle, *angle.free_symbols).coeffs())
    )


@functools.lru_cache(maxsize=1 << 16)
def _real_turns(expr: sp.Expr) -> sp.Expr:
    """``expr``, without I where it is real; PhaseRealError where it is certainly not."""
    if not any(map(_suspect, sp.preorder_traversal(expr))):
        return expr
    if expr.is_real and not expr.has(sp.I):
        return expr
    refusal = PhaseRealError(f"phase {expr} is not real")
    if expr.free_symbols:
        if expr.is_real is False:
            raise refusal
        if not any(map(_nonreal_number, sp.preorder_traversal(expr))):
            return expr
    real, imaginary = sp.expand_complex(expr).as_real_imag()
    if imaginary != 0:
        imaginary = simplify(imaginary)
    if imaginary == 0:
        return cast(sp.Expr, simplify(real))
    if _shown_nonzero(imaginary):
        raise refusal
    return expr


_REAL_CHECK_MAX = 1 << 16
"""The number of indices or index pairs read by the reality check."""


def _checked_size(dim: Dim) -> int:
    """The index range of the reality check: ``dim``, or 2 when it is symbolic."""
    return min(dim.to_int(), _REAL_CHECK_MAX) if dim.is_concrete else 2


def _normalize_turns(expr: sp.Expr) -> sp.Expr:
    """Reduce a turns-expression's additive rational constant mod one turn.

    ``expr.as_coeff_Add()`` splits off that constant; it is replaced by
    ``constant - floor(constant)`` and the remainder is left untouched. A wholly
    concrete Rational is the case where the remainder is zero. A constant that is not
    Rational (``pi``), and every non-constant term (``x``, ``j/d`` with symbolic ``d``),
    passes through unchanged.

    An expression carrying an ``sp.Float`` atom anywhere in its tree is rejected first.
    A concrete Rational is reduced directly. A turns-expression that is certainly not real
    raises PhaseRealError.
    """
    if isinstance(expr, sp.Rational):
        return sp.Rational(expr.p % expr.q, expr.q)
    if expr.atoms(sp.Float):
        raise PhaseGrammarError(
            f"Phase requires an exact turns-expression, got a float in {expr!r}"
        )
    if expr.atoms(sp.zoo, sp.oo, sp.nan):
        raise PhaseGrammarError(f"Phase requires a finite turns-expression, got {expr!r}")
    expr = _real_turns(expr)
    if isinstance(expr, sp.Rational):
        return sp.Rational(expr.p % expr.q, expr.q)
    constant, rest = expr.as_coeff_Add()
    if not constant.is_Rational or constant == 0:
        return expr
    return cast(sp.Expr, (constant - sp.floor(constant)) + rest)


@functools.lru_cache(maxsize=1 << 16)
def _phase_repr(turns: sp.Expr) -> str:
    """``Phase(turns=...)`` of a turns-expression, memoised."""
    return f"Phase(turns={turns})"


class Phase:
    """An immutable, hashable angle, stored as an exact fraction of a full turn.

    The angle is ``2*pi * turns``, where ``turns`` is a sympy expression that may be a
    concrete Rational, a free symbol, or a compound expression such as ``j/d`` built
    from a root-of-unity index and a (possibly symbolic) :class:`~archytaszx.algebra.dimension.Dim`.
    See the module docstring for the normalization and equality contract.
    """

    __slots__ = ("_turns",)
    _turns: sp.Expr

    def __init__(self, turns: sp.Expr) -> None:
        """Build a Phase directly from a sympy turns-expression. Prefer the named constructors."""
        self._turns = _normalize_turns(sp.sympify(turns))

    @classmethod
    def zero(cls) -> Phase:
        """The gauge-fixed zero phase, angle 0."""
        return cls(sp.Integer(0))

    @classmethod
    def turns(cls, value: sp.Rational | int) -> Phase:
        """Build a phase from an exact fraction of a full turn (angle = 2*pi*value).

        ``value`` must be an exact int or sympy Rational; floats are rejected, since
        this module tracks phases exactly, never approximately.
        """
        if isinstance(value, bool):
            raise PhaseGrammarError(f"turns() does not accept bool, got {value!r}")
        if isinstance(value, int):
            return cls(sp.Integer(value))
        if isinstance(value, sp.Rational):
            return cls(value)
        raise PhaseGrammarError(
            f"turns() requires an int or sympy Rational, got {type(value).__name__}"
        )

    @classmethod
    def root_of_unity(cls, index: int | sp.Expr, dim: Dim) -> Phase:
        """Build the phase of omega_d^index, i.e. angle 2*pi*index/d.

        ``dim`` is a :class:`~archytaszx.algebra.dimension.Dim`, possibly symbolic; ``index``
        may be a concrete int or a symbolic sympy expression. The sympy layer is reached
        only through ``dim.to_sympy()``, per the per-port-dimension invariant: this
        module holds no ambient notion of "the current d".
        """
        if isinstance(index, bool):
            raise PhaseGrammarError(f"root_of_unity() index does not accept bool, got {index!r}")
        if isinstance(index, int):
            index_expr: sp.Expr = sp.Integer(index)
        elif isinstance(index, sp.Expr):
            index_expr = index
        else:
            raise PhaseGrammarError(
                f"root_of_unity() index must be int or sympy expression, got {type(index).__name__}"
            )
        return cls(index_expr / dim.to_sympy())

    @classmethod
    def symbol(cls, name: str) -> Phase:
        """Build a free symbolic phase parameter, given in turns (not radians)."""
        return cls(_turns_symbol(name))

    def to_sympy_turns(self) -> sp.Expr:
        """Escape hatch returning the underlying canonical turns-expression."""
        return self._turns

    @property
    def is_zero(self) -> bool:
        """True iff this phase is provably zero (angle == 0 mod one turn).

        Sound but incomplete: a symbolic expression that is mathematically zero but
        not syntactically so after normalization returns False here.
        """
        return bool(self._turns == 0)

    @property
    def is_concrete(self) -> bool:
        """True iff this phase has no free symbols, i.e. it denotes a known angle."""
        return not self._turns.free_symbols

    @property
    def free_symbols(self) -> frozenset[str]:
        """The names of all free symbols appearing in this phase's turns-expression."""
        return frozenset(str(s.name) for s in self._turns.free_symbols)

    def __add__(self, other: Phase) -> Phase:
        """Add two phases (the spider-fusion operation on a single phase slot)."""
        if not isinstance(other, Phase):
            return NotImplemented
        return Phase(self._turns + other._turns)

    def __sub__(self, other: Phase) -> Phase:
        """Subtract two phases."""
        if not isinstance(other, Phase):
            return NotImplemented
        return Phase(self._turns - other._turns)

    def __neg__(self) -> Phase:
        """Negate this phase."""
        return Phase(-self._turns)

    def at(self, index: int) -> Phase:
        """This phase with :data:`INDEX` replaced by ``index``."""
        turns = self._turns.xreplace({INDEX: sp.Integer(index)})
        if turns.has(sp.zoo, sp.nan):
            shown = str(self._turns.xreplace({INDEX: sp.Symbol("k")})).replace("**", "^")
            raise PhaseUndefinedError(f"the phase {shown} is undefined at k = {index}")
        return Phase(turns)

    def scale(self, factor: int) -> Phase:
        """Scale this phase by an exact integer (e.g. doubling for a squared spider)."""
        if isinstance(factor, bool) or not isinstance(factor, int):
            raise PhaseGrammarError(f"scale() requires an int, got {type(factor).__name__}")
        return Phase(self._turns * factor)

    def substitute(self, mapping: Mapping[PhaseSymbolKey, PhaseSubstituteValue]) -> Phase:
        """Return a new Phase with symbols replaced by concrete values.

        Keys may be symbol names (str) or bare-symbol Phases; values may be an int, a
        sympy Rational, a sympy expression (substituted as is, not reduced mod 1), or a
        concrete Phase (interpreted as its turns value). The mapping
        need not be total: symbols not mentioned are left symbolic. This Phase is never
        mutated; a new Phase is always returned. Note that mapping keys here are phase
        symbol names, distinct from dimension symbol names -- a Phase built via
        :meth:`root_of_unity` at a symbolic Dim carries the *dimension's* symbol in its
        expression, and that symbol is substituted through the same mapping, since both
        live in one shared sympy expression. This module trusts a caller not to reuse one
        name for both roles in a way that is not the ``root_of_unity`` case above;
        :class:`~archytaszx.diagram.validate.IssueKind.SYMBOL_ROLE_COLLISION` is what makes a
        diagram where a name actually is reused across roles invalid in the first place.
        """
        subs_dict: dict[sp.Symbol, sp.Expr] = {}
        by_name = {str(s.name): s for s in self._turns.free_symbols}
        for key, value in mapping.items():
            name = key if isinstance(key, str) else self._phase_symbol_name(key)
            if name not in by_name:
                continue
            if isinstance(value, bool):
                raise PhaseGrammarError(f"substitution value for {name!r} does not accept bool")
            if isinstance(value, int):
                subs_dict[by_name[name]] = sp.Integer(value)
            elif isinstance(value, sp.Rational):
                subs_dict[by_name[name]] = value
            elif isinstance(value, Phase):
                subs_dict[by_name[name]] = value._turns
            elif isinstance(value, sp.Expr):
                subs_dict[by_name[name]] = value
            else:
                raise PhaseGrammarError(
                    f"substitution value for {name!r} must be int, sympy Rational, sympy "
                    f"expression or Phase, got {type(value).__name__}"
                )
        turns = self._turns.subs(subs_dict)
        if turns.has(sp.zoo, sp.nan):
            raise PhaseUndefinedError(undefined_text("phase", self._turns, subs_dict))
        return Phase(turns)

    @staticmethod
    def _phase_symbol_name(key: Phase) -> str:
        if not key._turns.is_Symbol:
            raise PhaseGrammarError(f"substitution key must be a bare symbol, got {key}")
        return str(key._turns.name)

    def to_radians(self) -> sp.Expr:
        """Return the exact angle in radians, as a sympy expression (2*pi*turns).

        Does not require concreteness; this is a sympy-level view, not the numeric gate.
        """
        return 2 * sp.pi * self._turns

    def to_complex(self) -> complex:
        """The single gated numeric evaluator: e^{i*angle} as a Python complex.

        Raises PhaseDomainError if any free symbol remains or the angle is past the digits of
        :func:`~archytaszx.algebra.branch.to_complex`. This is the only sanctioned path from a
        Phase to a concrete number.
        """
        if not self.is_concrete:
            raise PhaseDomainError(
                f"cannot convert symbolic phase {self} to a numeric value; "
                f"free symbols: {sorted(self.free_symbols)}"
            )
        try:
            return to_complex(sp.exp(2 * sp.pi * sp.I * self._turns))
        except ValueError as exc:
            raise PhaseDomainError(str(exc)) from None

    def __eq__(self, other: object) -> bool:
        """Exact equality after normalization; see the module docstring for soundness."""
        if not isinstance(other, Phase):
            return NotImplemented
        return bool(self._turns == other._turns)

    def __hash__(self) -> int:
        """Hash agrees with __eq__: equal Phases (post-normalization) hash equal."""
        return hash(self._turns)

    def __repr__(self) -> str:
        return _phase_repr(self._turns)

    def __str__(self) -> str:
        return f"{self._turns} turns"


INDEX = sp.Symbol("_phase_k", integer=True, nonnegative=True)
"""The index symbol a :class:`PhaseVector` rule is written in."""


class PhaseVector:
    """The phase data of one spider: a mapping from leg index to :class:`Phase`, plus an
    optional ``rule``, a Phase in :data:`INDEX` that holds at every index.

    Entries are stored sparsely as ``index -> Phase`` with an implicit ``Phase.zero()``
    everywhere else. Sparse storage is the only representation under which a phase
    vector at a symbolic dimension can exist at all: a dense representation would need
    an enumerable list of length ``d - 1``, and ``d`` may not be concrete.

    Index 0 is gauge-fixed to zero (see the module docstring's denotation formula):
    this class rejects an explicit nonzero entry at index 0 outright, rather than
    silently absorbing or renormalizing it, so that a caller's mistake is never masked.

    :class:`~archytaszx.algebra.dimension.Dim` has no subtraction, so the natural vector
    length ``d - 1`` is not itself representable as a Dim. This class therefore exposes
    :attr:`length` as a derived Python int (only when ``dim`` is concrete) rather than
    trying to construct a ``Dim`` for it.
    """

    __slots__ = (
        "_digest",
        "_dim",
        "_entries",
        "_free",
        "_hash",
        "_lazy_rule",
        "_lazy_weight",
        "_rule",
        "_syms",
        "_view",
        "_weight_rule",
        "_weight_view",
        "_weights",
    )
    _dim: Dim
    _entries: Mapping[int, Phase]
    _rule: Phase | None
    _weights: Mapping[int, Scalar]
    _weight_rule: Scalar | None
    _lazy_rule: bool
    _lazy_weight: bool
    _view: dict[int, Phase] | None
    _weight_view: dict[int, Scalar] | None
    _hash: int | None
    _digest: str | None
    _free: frozenset[str] | None
    _syms: frozenset[sp.Symbol] | None

    def __init__(
        self,
        dim: Dim,
        entries: Mapping[int, Phase] | None = None,
        rule: Phase | None = None,
        expand: bool = True,
        weights: Mapping[int, Scalar] | None = None,
        weight_rule: Scalar | None = None,
    ) -> None:
        """Build a PhaseVector over ``dim`` from a sparse index -> Phase mapping and a ``rule``.

        Every index must be >= 1 and, when ``dim`` is concrete, <= dim - 1; violations
        raise PhaseDomainError. Explicit zero entries are dropped (they are equivalent
        to absence). An explicit nonzero entry at index 0 raises PhaseDomainError, as does
        a rule that is not zero at index 0. At a concrete ``dim`` a rule is kept and read as
        expanded entries (``entries()``, ``rule`` None) unless ``expand`` is False.
        """
        if not isinstance(dim, Dim):
            raise TypeError(f"PhaseVector requires a Dim, got {type(dim).__name__}")
        self._dim = dim
        cleaned: dict[int, Phase] = {}
        top = dim.to_int() - 1 if dim.is_concrete else None
        for index, phase in (entries or {}).items():
            if not isinstance(index, int) or isinstance(index, bool):
                raise PhaseGrammarError(f"phase-vector index must be an int, got {index!r}")
            if not isinstance(phase, Phase):
                raise PhaseGrammarError(f"phase-vector entry must be a Phase, got {phase!r}")
            if index == 0:
                if not phase.is_zero:
                    raise PhaseDomainError(
                        "index 0 is gauge-fixed to zero; explicit nonzero entry not allowed"
                    )
                continue
            if index < 0:
                raise PhaseDomainError(f"phase-vector index must be >= 1, got {index}")
            if top is not None and index > top:
                raise PhaseDomainError(
                    f"phase-vector index {index} out of range for dim={dim} "
                    f"(valid range is 1..{dim.to_int() - 1})"
                )
            if phase.is_zero:
                continue
            cleaned[index] = phase
        if rule is not None:
            if not isinstance(rule, Phase):
                raise PhaseGrammarError(f"phase-vector rule must be a Phase, got {rule!r}")
            if not Phase(rule.to_sympy_turns().subs(INDEX, 0)).is_zero:
                raise PhaseDomainError("a phase-vector rule must be zero at index 0")
            if rule.is_zero:
                rule = None
            elif not rule.to_sympy_turns().is_real:
                for index in range(1, _checked_size(dim)):
                    rule.at(index)
        self._entries = cleaned
        self._rule = rule
        self._lazy_rule = rule is not None and dim.is_concrete and expand
        self._weights, self._weight_rule = _clean_weights(dim, weights, weight_rule)
        self._lazy_weight = self._weight_rule is not None and dim.is_concrete and expand
        self._view = None
        self._weight_view = None
        self._hash = None
        self._digest = None
        self._free = None
        self._syms = None

    def _expanded(self) -> dict[int, Phase]:
        """The nonzero phases at every index of a concrete dimension, rule included (cached)."""
        if self._view is None:
            if self._rule is None:
                self._view = dict(self._entries)
            else:
                at = _rule_values(self._rule, self._dim.to_int())
                view = {}
                for index in range(1, self._dim.to_int()):
                    phase = at[index - 1]
                    extra = self._entries.get(index)
                    phase = phase if extra is None else extra + phase
                    if not phase.is_zero:
                        view[index] = phase
                self._view = view
        return self._view

    def _expanded_weights(self) -> dict[int, Scalar]:
        """The weights other than 1 at every index of a concrete dimension (cached)."""
        if self._weight_view is None:
            from archytaszx.algebra.scalar import Scalar

            if self._weight_rule is None:
                self._weight_view = dict(self._weights)
            else:
                one = Scalar.one()
                view = {}
                for index in range(1, self._dim.to_int()):
                    weight = self.weight(index)
                    if weight != one:
                        view[index] = weight
                self._weight_view = view
        return self._weight_view

    @classmethod
    def from_weights(
        cls,
        dim: Dim,
        weights: Mapping[int, Scalar] | None = None,
        rule: Scalar | None = None,
        expand: bool = True,
    ) -> PhaseVector:
        """A vector with no phase and the given weights: the Z box parameter of [P1]."""
        return cls(dim, weights=weights, weight_rule=rule, expand=expand)

    @property
    def dim(self) -> Dim:
        """The wire dimension this phase vector is tied to."""
        return self._dim

    @property
    def length(self) -> int | None:
        """The number of free phase slots (d - 1) as a Python int, or None if dim is symbolic.

        There is no Dim for d - 1 (Dim has no subtraction), so this is a derived
        property rather than something stored as a Dim.
        """
        if not self._dim.is_concrete:
            return None
        return self._dim.to_int() - 1

    def entries(self) -> Mapping[int, Phase]:
        """The sparse nonzero entries of this vector, index -> Phase; the rule not included,
        except a kept rule at a concrete dimension, which is read expanded."""
        return dict(self._expanded()) if self._lazy_rule else dict(self._entries)

    @property
    def rule(self) -> Phase | None:
        """The Phase in :data:`INDEX` added at every index: at a symbolic dimension, or at a
        concrete one built with ``expand=False``."""
        return None if self._lazy_rule else self._rule

    @property
    def stored_rule(self) -> Phase | None:
        """The rule as stored, also when it is read expanded at a concrete dimension."""
        return self._rule

    def get(self, index: int) -> Phase:
        """The phase at ``index`` (Phase.zero() if absent or index == 0)."""
        if index == 0:
            return Phase.zero()
        phase = self._entries.get(index, Phase.zero())
        return phase if self._rule is None else phase + self._rule.at(index)

    def weights(self) -> Mapping[int, Scalar]:
        """The explicit weight entries, index -> Scalar; the weight rule not included, except
        a kept rule at a concrete dimension, which is read expanded."""
        return dict(self._expanded_weights()) if self._lazy_weight else dict(self._weights)

    @property
    def weight_rule(self) -> Scalar | None:
        """The weight, a Scalar in :data:`INDEX`, at every index >= 1 without an entry."""
        return None if self._lazy_weight else self._weight_rule

    @property
    def is_weighted(self) -> bool:
        """True iff some weight differs from 1: an entry or a weight rule is stored."""
        return bool(self._weights) or self._weight_rule is not None

    def weight(self, index: int) -> Scalar:
        """The weight at ``index``: 1 at index 0, else the entry, else the rule, else 1."""
        from archytaszx.algebra.scalar import Scalar

        if index == 0:
            return Scalar.one()
        if index in self._weights:
            return self._weights[index]
        if self._weight_rule is not None:
            return Scalar(self._weight_rule.to_sympy().xreplace({INDEX: sp.Integer(index)}))
        return Scalar.one()

    def coefficient(self, index: int) -> Scalar:
        """The coefficient ``a_index = weight(index) * e^{2 pi i get(index)}``."""
        from archytaszx.algebra.scalar import Scalar

        return self.weight(index) * Scalar.from_phase(self.get(index))

    def weight_at(self, index: sp.Expr) -> sp.Expr:
        """The weight at a possibly symbolic ``index``, as a sympy expression."""
        hit = sp.Integer(0)
        expr = sp.Integer(0)
        for k, weight in self._weights.items():
            delta = sp.KroneckerDelta(index, k)
            hit += delta
            expr += delta * weight.to_sympy()
        rest = (
            sp.Integer(1)
            if self._weight_rule is None
            else self._weight_rule.to_sympy().xreplace({INDEX: index})
        )
        zero = sp.KroneckerDelta(index, 0)
        return cast(sp.Expr, zero + (1 - zero) * (expr + (1 - hit) * rest))

    def at(self, index: sp.Expr) -> sp.Expr:
        """The turns-expression of the phase at a possibly symbolic ``index``."""
        expr = sp.Integer(0)
        for k, phase in self._entries.items():
            expr += sp.KroneckerDelta(index, k) * phase.to_sympy_turns()
        if self._rule is not None:
            expr += self._rule.to_sympy_turns().xreplace({INDEX: index})
        return cast(sp.Expr, expr)

    @property
    def is_zero(self) -> bool:
        """True iff every phase is provably zero and every weight is 1."""
        if self.is_weighted:
            return False
        if self._lazy_rule:
            return not self._expanded()
        return not self._entries and self._rule is None

    @property
    def is_concrete(self) -> bool:
        """True iff the dimension, every stored phase and weight, and both rules are concrete."""
        rule = self._rule is None or not (self._rule.to_sympy_turns().free_symbols - {INDEX})
        weights = all(not w.to_sympy().free_symbols for w in self._weights.values()) and (
            self._weight_rule is None or not (self._weight_rule.to_sympy().free_symbols - {INDEX})
        )
        return (
            self._dim.is_concrete
            and rule
            and weights
            and all(p.is_concrete for p in self._entries.values())
        )

    @property
    def free_symbols(self) -> frozenset[str]:
        """All free symbols in the dimension, any stored phase or weight, or either rule
        (cached)."""
        if self._free is None:
            self._free = self._free_symbols()
        return self._free

    def sympy_symbols(self) -> frozenset[sp.Symbol]:
        """The sympy symbols of the dimension, of ``entries()``, of ``rule`` at index 1 and of
        the weights (cached)."""
        if self._syms is None:
            exprs = [self._dim.to_sympy()]
            exprs.extend(p.to_sympy_turns() for p in self.entries().values())
            if self.rule is not None:
                exprs.append(self.rule.to_sympy_turns().xreplace({INDEX: sp.Integer(1)}))
            exprs.extend(w.to_sympy() for w in self._weights.values())
            if self._weight_rule is not None:
                exprs.append(self._weight_rule.to_sympy())
            found: set[sp.Symbol] = set()
            for expr in set(exprs):
                found |= expr.free_symbols
            self._syms = frozenset(found - {INDEX})
        return self._syms

    def _free_symbols(self) -> frozenset[str]:
        symbols = set(self._dim.free_symbols)
        for phase in self._entries.values():
            symbols |= phase.free_symbols
        if self._rule is not None:
            symbols |= {str(x.name) for x in self._rule.to_sympy_turns().free_symbols - {INDEX}}
        for weight in self._weights.values():
            symbols |= weight.free_symbols
        if self._weight_rule is not None:
            symbols |= {str(x.name) for x in self._weight_rule.to_sympy().free_symbols - {INDEX}}
        return frozenset(symbols)

    def __add__(self, other: PhaseVector) -> PhaseVector:
        """Componentwise addition: the spider-fusion operation on phase vectors.

        Requires both vectors to share the same Dim (mixed-dimension fusion is
        undefined and must be rejected, per the wire well-formedness rule); raises
        PhaseDomainError otherwise.
        """
        if not isinstance(other, PhaseVector):
            return NotImplemented
        if self._dim != other._dim:
            raise PhaseDomainError(
                f"cannot add phase vectors over mismatched dimensions {self._dim} and {other._dim}"
            )
        indices = set(self._entries) | set(other._entries)
        merged = {
            i: self._entries.get(i, Phase.zero()) + other._entries.get(i, Phase.zero())
            for i in indices
        }
        rules = [r for r in (self._rule, other._rule) if r is not None]
        rule = _whole_dropped(rules[0] + rules[1]) if len(rules) == 2 else next(iter(rules), None)
        if not self.is_weighted and not other.is_weighted:
            return PhaseVector(self._dim, merged, rule)
        weights = {
            i: self.weight(i) * other.weight(i) for i in set(self._weights) | set(other._weights)
        }
        weight_rules = [r for r in (self._weight_rule, other._weight_rule) if r is not None]
        weight_rule = (
            _cancelled(weight_rules[0] * weight_rules[1])
            if len(weight_rules) == 2
            else (weight_rules[0] if weight_rules else None)
        )
        return PhaseVector(self._dim, merged, rule, weights=weights, weight_rule=weight_rule)

    def substitute(self, mapping: Mapping[PhaseSymbolKey, PhaseSubstituteValue]) -> PhaseVector:
        """Return a new PhaseVector with symbols substituted into both dim and entries.

        Dimension symbols and phase symbols are substituted through the same mapping
        (a key, str or bare-symbol Phase, is recognized as targeting the dimension by
        name whenever that name is one of ``self.dim``'s free symbols). Substituting the
        dimension can turn a symbolic-length vector into a concrete-length one; any
        index bound that could not previously be checked (dim being symbolic) is
        checked now, against the newly concrete dim, and raises PhaseDomainError if
        violated.

        A value substituted for a dimension symbol must be an exact integral quantity:
        a Python int, an ``sp.Integer``, or an ``sp.Rational`` whose denominator is 1
        (all reach :meth:`Dim.substitute`, which further enforces positivity). A
        non-integral ``sp.Rational`` (e.g. ``3/2``) or a ``Phase`` value for a
        dimension symbol is mathematically incoherent -- a dimension is a positive
        integer, not an angle -- and raises PhaseDomainError rather than silently
        substituting into the entries while leaving ``self.dim`` desynced from them.

        Symbols that are not among the dimension's free symbols are treated purely as
        phase symbols: substitution reaches only the entries, unmentioned symbols are
        left symbolic, and this PhaseVector is never mutated.
        """
        names = {k if isinstance(k, str) else Phase._phase_symbol_name(k) for k in mapping}
        if not names & self.free_symbols:
            return self
        dim_symbols = self._dim.free_symbols
        dim_mapping: dict[str | Dim, int | Dim] = {}
        symbolic: dict[str, sp.Expr] = {}
        for key, value in mapping.items():
            name = key if isinstance(key, str) else Phase._phase_symbol_name(key)
            if name not in dim_symbols:
                continue
            if isinstance(value, bool):
                raise PhaseGrammarError(f"substitution value for {name!r} does not accept bool")
            if isinstance(value, Phase):
                raise PhaseDomainError(
                    f"dimension symbol {name!r} cannot be substituted with a Phase "
                    "value (a dimension is a positive integer, not an angle)"
                )
            if isinstance(value, int):
                dim_mapping[name] = value
            elif isinstance(value, sp.Rational):
                if value.q != 1:
                    raise PhaseDomainError(
                        f"dimension symbol {name!r} requires an exact integer value, "
                        f"got non-integral rational {value}"
                    )
                dim_mapping[name] = int(value)
            elif isinstance(value, sp.Expr) and value.free_symbols:
                symbolic[name] = value
            else:
                raise PhaseGrammarError(
                    f"substitution value for dimension symbol {name!r} must be int, "
                    f"sympy Rational or a symbolic sympy expression, got {type(value).__name__}"
                )
        new_dim = self._dim.substitute(dim_mapping) if dim_mapping else self._dim
        if symbolic:
            expr = new_dim.to_sympy()
            subs = {s: symbolic[str(s)] for s in expr.free_symbols if str(s) in symbolic}
            new_dim = Dim.from_sympy(expr.xreplace(subs))
        new_entries = {
            index: phase.substitute(mapping) if names & phase.free_symbols else phase
            for index, phase in self._entries.items()
        }
        rule = None
        own = {k: v for k, v in mapping.items() if k != INDEX.name}
        if self._rule is not None:
            rule = self._rule.substitute(own)
        if not self.is_weighted:
            return PhaseVector(new_dim, new_entries, rule)
        scalar_mapping = _scalar_mapping(own)
        weights = {
            i: w.substitute(scalar_mapping) if names & w.free_symbols else w
            for i, w in self._weights.items()
        }
        weight_rule = (
            None if self._weight_rule is None else self._weight_rule.substitute(scalar_mapping)
        )
        return PhaseVector(new_dim, new_entries, rule, weights=weights, weight_rule=weight_rule)

    def _public(
        self,
    ) -> tuple[Mapping[int, Phase], Phase | None, Mapping[int, Scalar], Scalar | None]:
        """Entries, rule, weights and weight rule as read (kept rules expanded)."""
        return (
            self._expanded() if self._lazy_rule else self._entries,
            self.rule,
            self._expanded_weights() if self._lazy_weight else self._weights,
            self.weight_rule,
        )

    def __eq__(self, other: object) -> bool:
        """Equal iff same Dim and same entries after dropping implicit zeros, kept rules read
        expanded."""
        if not isinstance(other, PhaseVector):
            return NotImplemented
        if self is other:
            return True
        if self._dim != other._dim:
            return False
        if (self._lazy_rule, self._lazy_weight) == (other._lazy_rule, other._lazy_weight) and (
            self._entries,
            self._rule,
            self._weights,
            self._weight_rule,
        ) == (other._entries, other._rule, other._weights, other._weight_rule):
            return True
        if hash(self) != hash(other):
            return False
        return self._public() == other._public()

    def __hash__(self) -> int:
        """Hash agrees with __eq__: equal PhaseVectors hash equal."""
        if self._hash is None:
            entries, rule, weights, weight_rule = self._public()
            key = tuple(sorted(entries.items(), key=lambda kv: kv[0]))
            if not weights and weight_rule is None:
                self._hash = hash((self._dim, key, rule))
            else:
                wkey = tuple(sorted(weights.items(), key=lambda kv: kv[0]))
                self._hash = hash((self._dim, key, rule, wkey, weight_rule))
        return self._hash

    def digest(self) -> str:
        """A 128-bit blake2b digest of :meth:`__repr__`, computed once."""
        if self._digest is None:
            import hashlib

            digest = hashlib.blake2b(digest_size=16)
            for piece in self._pieces():
                digest.update(piece.encode())
            self._digest = digest.hexdigest()
        return self._digest

    def __repr__(self) -> str:
        return "".join(self._pieces())

    def _pieces(self) -> Iterator[str]:
        """The text of :meth:`__repr__` in order, one piece per entry."""
        entries, rule, weights, weight_rule = self._public()
        yield f"PhaseVector(dim={self._dim!r}, entries={{"
        for n, i in enumerate(sorted(entries)):
            yield f"{', ' if n else ''}{i}: {entries[i]!r}"
        yield "}" if rule is None else f"}}, rule={rule!r}"
        if weights or weight_rule is not None:
            yield f", weights={{{', '.join(f'{i}: {w!r}' for i, w in sorted(weights.items()))}}}"
            if weight_rule is not None:
                yield f", weight_rule={weight_rule!r}"
        yield ")"

    def __str__(self) -> str:
        entries, rule, weights_, weight_rule = self._public()
        parts = [f"{i}: {p}" for i, p in sorted(entries.items())]
        if rule is not None:
            parts.append(f"k: {rule.to_sympy_turns().xreplace({INDEX: sp.Symbol('k')})}")
        text = f"PhaseVector[{self._dim}]({{{', '.join(parts)}}})"
        if not weights_ and weight_rule is None:
            return text
        weights = [f"{i}: {w}" for i, w in sorted(weights_.items())]
        if weight_rule is not None:
            weights.append(f"k: {weight_rule.to_sympy().xreplace({INDEX: sp.Symbol('k')})}")
        return f"{text} weights{{{', '.join(weights)}}}"


def _rational(expr: sp.Expr) -> bool:
    """Whether ``expr`` is a quotient of polynomials with rational coefficients in naturals."""
    names = expr.free_symbols
    natural = all(x == INDEX or (x.is_integer and x.is_nonnegative) for x in names)
    return bool(names) and natural and bool(expr.is_rational_function(*names))


def _cancelled(weight: Scalar) -> Scalar:
    """``weight`` with common factors of a quotient of polynomials cancelled."""
    from archytaszx.algebra.scalar import Scalar

    expr = weight.to_sympy()
    if not _rational(expr) or expr.is_polynomial(*expr.free_symbols):
        return weight
    return Scalar(sp.cancel(expr))


def _whole_dropped(rule: Phase) -> Phase:
    """``rule`` without its polynomial part when that is a whole number at all naturals: integer
    coefficients over products of binomials."""
    expr = rule.to_sympy_turns()
    if not _rational(expr):
        return rule
    names = sorted(expr.free_symbols, key=str)
    parts = sp.expand(expr if expr.is_polynomial(*names) else sp.cancel(expr))
    whole = sp.Add(*(t for t in sp.Add.make_args(parts) if t.is_polynomial(*names)))
    if whole == 0 or not _whole_valued(sp.Poly(whole, *names)):
        return rule
    return Phase(parts - whole)


def _whole_valued(poly: sp.Poly) -> bool:
    """Whether ``poly`` is a whole number at all naturals: its differences at 0 are."""
    values: dict[tuple[int, ...], sp.Expr] = {(): poly.as_expr()}
    for x, degree in zip(poly.gens, poly.degree_list(), strict=True):
        step: dict[tuple[int, ...], sp.Expr] = {}
        for at, e in values.items():
            for i in range(degree + 1):
                step[(*at, i)] = e
                e = sp.expand(e.subs(x, x + 1) - e)
        values = {at: e.subs(x, 0) for at, e in step.items()}
    return all(bool(v.is_Integer) for v in values.values())


def _scalar_mapping(
    mapping: Mapping[PhaseSymbolKey, PhaseSubstituteValue],
) -> dict[str | Scalar, int | sp.Rational | Scalar]:
    """A phase substitution mapping as one :meth:`Scalar.substitute` accepts."""
    from archytaszx.algebra.scalar import Scalar

    out: dict[str | Scalar, int | sp.Rational | Scalar] = {}
    for key, value in mapping.items():
        name = key if isinstance(key, str) else Phase._phase_symbol_name(key)
        if isinstance(value, Phase):
            out[name] = Scalar(value.to_sympy_turns())
        elif isinstance(value, sp.Expr) and not isinstance(value, sp.Rational):
            out[name] = Scalar(value)
        elif not isinstance(value, bool):
            out[name] = value
    return out


INDEX2 = sp.Symbol("_phase_k2", integer=True, nonnegative=True)
"""The second index symbol a :class:`PairPhase` phase is written in."""


class PairPhase(PhaseVector):
    """The phase of a pair-phase node: a Phase ``f`` in :data:`INDEX` (first leg value) and
    :data:`INDEX2` (second leg value) over the leg dimensions ``(dim, dim2)``; the node's
    entry at ``(x, y)`` is ``e^{2 pi i f(x, y)}``."""

    __slots__ = ("_dim2", "_pair")
    _dim2: Dim
    _pair: Phase

    def __init__(self, dim: Dim, dim2: Dim, pair: Phase) -> None:
        """Build the pair phase ``pair`` over the leg dimensions ``dim`` and ``dim2``."""
        super().__init__(dim)
        if not isinstance(dim2, Dim):
            raise TypeError(f"PairPhase requires a Dim, got {type(dim2).__name__}")
        if not isinstance(pair, Phase):
            raise PhaseGrammarError(f"pair phase must be a Phase, got {pair!r}")
        self._dim2 = dim2
        self._pair = pair
        if not pair.to_sympy_turns().is_real:
            values = itertools.product(range(_checked_size(dim)), range(_checked_size(dim2)))
            for x, y in itertools.islice(values, _REAL_CHECK_MAX):
                Phase(self.at_pair(sp.Integer(x), sp.Integer(y)))

    @property
    def dim2(self) -> Dim:
        """The second leg's dimension."""
        return self._dim2

    @property
    def pair(self) -> Phase:
        """The phase in :data:`INDEX` and :data:`INDEX2`."""
        return self._pair

    def at_pair(self, x: sp.Expr, y: sp.Expr) -> sp.Expr:
        """The turns at leg values ``x`` and ``y``."""
        return cast(sp.Expr, self._pair.to_sympy_turns().xreplace({INDEX: x, INDEX2: y}))

    @property
    def free_symbols(self) -> frozenset[str]:
        """The free symbols of both dimensions and of the phase, the indices excluded."""
        own = self._pair.to_sympy_turns().free_symbols - {INDEX, INDEX2}
        return frozenset(
            {str(s.name) for s in own} | self._dim.free_symbols | self._dim2.free_symbols
        )

    def sympy_symbols(self) -> frozenset[sp.Symbol]:
        """The sympy symbols of both dimensions and of the phase, the indices excluded."""
        found = self._pair.to_sympy_turns().free_symbols - {INDEX, INDEX2}
        return frozenset(
            found | self._dim.to_sympy().free_symbols | self._dim2.to_sympy().free_symbols
        )

    @property
    def is_zero(self) -> bool:
        """True iff the phase is the zero expression."""
        return bool(self._pair.to_sympy_turns() == 0)

    @property
    def is_concrete(self) -> bool:
        """True iff both dimensions and the phase carry no free symbol."""
        return not self.free_symbols

    def __add__(self, other: PhaseVector) -> PhaseVector:
        """The sum of two pair phases over the same dimensions."""
        if not isinstance(other, PairPhase) or (self._dim, self._dim2) != (
            other._dim,
            other._dim2,
        ):
            raise PhaseDomainError("a pair phase adds only to a pair phase over the same dims")
        return PairPhase(self._dim, self._dim2, self._pair + other._pair)

    def substitute(self, mapping: Mapping[PhaseSymbolKey, PhaseSubstituteValue]) -> PhaseVector:
        """Symbols substituted in both dimensions and in the phase."""
        names = {k if isinstance(k, str) else Phase._phase_symbol_name(k) for k in mapping}
        if not names & self.free_symbols:
            return self
        own = {k: v for k, v in mapping.items() if k not in (INDEX.name, INDEX2.name)}
        dims = [PhaseVector(dim).substitute(own).dim for dim in (self._dim, self._dim2)]
        return PairPhase(dims[0], dims[1], self._pair.substitute(own))

    def __eq__(self, other: object) -> bool:
        """Equal iff both dimensions and the phase are equal."""
        if not isinstance(other, PairPhase):
            return False if isinstance(other, PhaseVector) else NotImplemented
        return (self._dim, self._dim2, self._pair) == (other._dim, other._dim2, other._pair)

    def __hash__(self) -> int:
        """Hash of both dimensions and the phase."""
        return hash(("pair", self._dim, self._dim2, self._pair))

    def digest(self) -> str:
        """A 128-bit blake2b digest of :meth:`__repr__`."""
        import hashlib

        return hashlib.blake2b(repr(self).encode(), digest_size=16).hexdigest()

    def __repr__(self) -> str:
        return f"PairPhase(dim={self._dim!r}, dim2={self._dim2!r}, pair={self._pair!r})"

    def __str__(self) -> str:
        names = {INDEX: sp.Symbol("x"), INDEX2: sp.Symbol("y")}
        expr = self._pair.to_sympy_turns().xreplace(names)
        return f"PairPhase[{self._dim}, {self._dim2}]({{x, y: {expr}}})"


def _rule_values(rule: Phase, r: int) -> list[Phase]:
    """``rule`` at indices 1 .. r - 1, through exact rational arithmetic when it is a
    polynomial in :data:`INDEX` with rational coefficients."""
    turns = rule.to_sympy_turns()
    if turns.free_symbols <= {INDEX}:
        try:
            poly = sp.Poly(turns, INDEX)
        except sp.PolynomialError:
            poly = None
        if poly is not None and all(c.is_Rational for c in poly.all_coeffs()):
            coeffs = [Fraction(int(c.p), int(c.q)) for c in poly.all_coeffs()]
            out = []
            for k in range(1, r):
                value = Fraction(0)
                for c in coeffs:
                    value = value * k + c
                value -= math.floor(value)
                out.append(Phase.turns(sp.Rational(value.numerator, value.denominator)))
            return out
    return [rule.at(k) for k in range(1, r)]


def _clean_weights(
    dim: Dim,
    weights: Mapping[int, Scalar] | None,
    rule: Scalar | None,
) -> tuple[Mapping[int, Scalar], Scalar | None]:
    """Checked weight entries and rule: entries equal to the default dropped, a rule of 1
    dropped."""
    from archytaszx.algebra.scalar import Scalar

    if rule is not None:
        if not isinstance(rule, Scalar):
            raise PhaseGrammarError(f"weight rule must be a Scalar, got {rule!r}")
        if rule.is_one:
            rule = None
    cleaned: dict[int, Scalar] = {}
    for index, weight in (weights or {}).items():
        if not isinstance(index, int) or isinstance(index, bool):
            raise PhaseGrammarError(f"weight index must be an int, got {index!r}")
        if not isinstance(weight, Scalar):
            raise PhaseGrammarError(f"weight entry must be a Scalar, got {weight!r}")
        if index == 0:
            if not weight.is_one:
                raise PhaseDomainError("index 0 is gauge-fixed to weight 1")
            continue
        if index < 0:
            raise PhaseDomainError(f"weight index must be >= 1, got {index}")
        if dim.is_concrete and index > dim.to_int() - 1:
            raise PhaseDomainError(
                f"weight index {index} out of range for dim={dim} "
                f"(valid range is 1..{dim.to_int() - 1})"
            )
        cleaned[index] = weight
    kept: dict[int, Scalar] = {}
    for index, weight in cleaned.items():
        default = (
            Scalar.one()
            if rule is None
            else Scalar(rule.to_sympy().xreplace({INDEX: sp.Integer(index)}))
        )
        if weight != default:
            kept[index] = weight
    return kept, rule
