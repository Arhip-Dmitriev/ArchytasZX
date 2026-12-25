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

"""Lean 4 proofs of an equality at every boundary value.

:func:`export_values` contracts the networks of two concrete diagrams with the boundary
labels left open, over formal sums in ``ζ = om M`` (``eval_veW``), and compares the two final
tables at each boundary assignment modulo the cyclotomic polynomial (``equal_of_values``). It
covers at most :data:`MAX_VALUES` boundary assignments and :data:`MAX_ENTRIES` table terms.
"""

from __future__ import annotations

import math
from collections.abc import Callable
from typing import Any

import sympy as sp  # type: ignore[import-untyped]  # sympy ships no py.typed marker

from archytaszx.diagram.graph import Diagram
from archytaszx.semantics.boundary import same_boundary
from archytaszx.semantics.lean_net import LNet, NetUnsupported
from archytaszx.semantics.lean_refute import (
    _Z,
    K,
    _add,
    _anon,
    _coeff_list,
    _gauss_root,
    _ints,
    _ints_nat,
    _kw_nf,
    _kw_val,
    _list_pairs,
    _mul,
    _nat_lit,
    _Refuter,
    _root_factor,
)
from archytaszx.semantics.lean_scalar import ScalarUnsupported

MAX_VALUES = 4096
"""The most boundary assignments compared, 12 bits."""
MAX_ENTRIES = 20_000
"""The most terms of all factor tables of one network."""
MAX_NODES = 200
"""The most nodes of one diagram."""
MAX_DEGREE = 64
"""The highest degree of the cyclotomic field."""

VALUE_IMPORTS = "\n".join(
    f"import ArchytasZX.{m}" for m in ("Light", "Values", "Ball", "GaussSign")
)
"""The imports of an export."""


NORMAL_HEAD = "by the verified normaliser of ArchytasZX.SymNet"
"""The header words of a normal-form proof."""
NORMAL_LEAST = 100_000
"""The fewest characters of a normal-form proof :func:`lighter` replaces."""
WORK_SHARE = 0.05
"""The most work of a replacing proof for each character of the normal-form proof."""


def lighter(
    source: str,
    left: Diagram,
    right: Diagram,
    name: str = "main",
    describe: Callable[[Diagram], str] | None = None,
) -> str:
    """``source``, a proof of ``left = right``, or the proof at every boundary value when
    ``source`` is a normal-form proof of :data:`NORMAL_LEAST` characters or more and the other
    is shorter and within :data:`WORK_SHARE`."""
    if len(source) < NORMAL_LEAST or NORMAL_HEAD not in source[:2000]:
        return source
    try:
        other = export_values(left, right, name, describe, int(WORK_SHARE * len(source)))
    except NetUnsupported:
        return source
    return other if len(other) < len(source) else source


@same_boundary(NetUnsupported)
def export_values(
    left: Diagram,
    right: Diagram,
    name: str = "main",
    describe: Callable[[Diagram], str] | None = None,
    most: int | None = None,
) -> str:
    """Lean 4 source proving ``left`` and ``right`` equal, over their networks and over the
    diagrams, by comparing every boundary value; raises :class:`NetUnsupported` for a diagram
    with boxes or symbols, above the limits, above ``most`` work (:meth:`_Values.work`), or
    when a value differs."""
    for d in (left, right):
        if d.bang_boxes:
            raise NetUnsupported("a diagram with boxes has no boundary values")
        if len(d.nodes) > MAX_NODES:
            raise NetUnsupported(f"more than {MAX_NODES} nodes")
    try:
        proof = _Values(left, right, {}, describe)
        proof.most = most
        return proof.run(name)
    except ScalarUnsupported as exc:
        raise NetUnsupported(str(exc)) from exc


class _Values(_Refuter):
    """Contracts both networks with the boundary open and writes the comparison."""

    closed = True
    most: int | None = None

    def work(self, vecs: list[list[int]], plans: list[Any]) -> int:
        """The terms of all factor tables, and for each boundary value the products of the
        final tables' longest rows."""
        tables = sum(
            len(v) for p in plans for f in (*p[0], *(fs[-1] for _, fs in p[1])) for v in f[1]
        )
        row = 0
        for vec, p in zip(vecs, plans, strict=True):
            longest = math.prod(max(map(len, f[1]), default=1) for f in p[2])
            row += max(1, sum(1 for c in vec if c)) * longest
        return tables + row * math.prod(self.labdim(x) for x in self.a.net.bnd)

    def run(self, name: str) -> str:
        if self.arity:
            raise NetUnsupported("the boundaries differ in size")
        if self.out.sym.params or self.out.family:
            raise NetUnsupported("a parameter has no concrete value")
        self.setup_env()
        if math.prod(self.labdim(x) for x in self.a.net.bnd) > MAX_VALUES:
            raise NetUnsupported(f"more than {MAX_VALUES} boundary values")
        self.choose_m()
        if sp.totient(self.M) > MAX_DEGREE or self.sparse:
            raise NetUnsupported(f"a cyclotomic field of degree above {MAX_DEGREE}")
        bnd = self.a.net.bnd
        if sorted(bnd) != sorted(self.b.net.bnd):
            raise NetUnsupported("the diagrams have different boundaries")
        sq0, sq1 = self.sqw_list(self.a.net), self.sqw_list(self.b.net)
        k0, k1 = _kw_val(_kw_nf(sq0)), _kw_val(_kw_nf(sq1))
        s0, s1 = sp.sympify(self.s0), sp.sympify(self.s1)
        lm = _root_factor([s0 * k0, s1 * k1])
        if _gauss_root(lm):
            self.lmul = lm
        fs = [self.poly(self.lmul * s * k) for s, k in ((s0, k0), (s1, k1))]
        lcd = math.lcm(*(int(sp.Rational(c).q) for f in fs for c in f.coeffs()))
        vecs = [_coeff_list(f, lcd) for f in fs]
        plans = [self.open_plan(self.a.net)]
        plans.append(plans[0] if self.b.name == self.a.name else self.open_plan(self.b.net))
        if self.most is not None and self.work(vecs, plans) > self.most:
            raise NetUnsupported("the values take more work than allowed")
        self.compare(vecs, [p[2] for p in plans])
        self.init_cert()
        hfs = [
            self.combination(
                sp.expand(
                    lcd * self.symbolize(self.lmul * s) * self.symbolize(k)
                    - sum(c * _Z**i for i, c in enumerate(v))
                ),
                [],
            )
            for s, k, v in ((s0, k0, vecs[0]), (s1, k1, vecs[1]))
        ]
        return self.source_values(name, [sq0, sq1], plans, lcd, vecs, hfs)

    def open_plan(self, net: LNet) -> Any:
        """:meth:`plan` with the boundary labels open, within :data:`MAX_ENTRIES`."""
        scopes = [tuple(dict.fromkeys((*n.outs, *n.ins))) for n in net.nodes]
        order = self.plan_order(scopes, list(dict.fromkeys(net.summed)))
        size = sum(
            math.prod(self.labdim(x) for x in sc) for sc in (*scopes, *(sc for _, sc in order))
        )
        if size > MAX_ENTRIES:
            raise NetUnsupported(f"the factor tables hold more than {MAX_ENTRIES} entries")
        plan = self.plan(net)
        terms = sum(len(v) for f in (*plan[0], *(fs[-1] for _, fs in plan[1])) for v in f[1])
        if terms > MAX_ENTRIES:
            raise NetUnsupported(f"the factor tables hold more than {MAX_ENTRIES} terms")
        return plan

    def compare(self, vecs: list[list[int]], finals: list[Any]) -> None:
        """Mirror of `rowOK` at every boundary assignment."""
        bnd = list(self.a.net.bnd)
        phi = self.phi()
        heads: list[dict[tuple[tuple[int, ...], int], int]] = [
            {((), i): c for i, c in enumerate(v) if c} for v in vecs
        ]
        seen: set[object] = set()

        def entry(tau: dict[int, int]) -> dict[Any, int]:
            sides = []
            for head, final in zip(heads, finals, strict=True):
                acc = dict(head)
                for f in final:
                    acc = _mul(acc, self.at(f, tau), self.M)
                sides.append(acc)
            for (ks, e), c in sides[1].items():
                _add(sides[0], (ks, e), -c, self.M)
            row = frozenset(sides[0].items())
            if row not in seen:
                seen.add(row)
                poly = sp.Poly(sum(c * _Z**e for (_, e), c in row), _Z, domain="QQ")
                if not poly.rem(phi).is_zero:
                    raise NetUnsupported("the networks differ at a boundary value")
            return {}

        self.table(bnd, entry)

    def source_values(
        self,
        name: str,
        sqs: list[Any],
        plans: list[Any],
        lcd: int,
        vecs: list[list[int]],
        hfs: list[str],
    ) -> str:
        out = self.out
        M, env = self.M, out.env
        dim = f"{env}.shape.dim"
        unfold = "E, Φ"
        fsl = _ints_nat([*self.zs, *self.tabs, *self.polys])
        keys, ckeys = _list_pairs(self.keys), _list_pairs(self.ckeys)
        phok = ", ".join(self.phase_proof(ph, j, unfold) for ph, j in self.keys)
        coefok = ", ".join(
            f"by rw [show Qt {ph} = {self.qtab[ph]} from rfl]; norm_num, {self.coef_proof(ph, j)}"
            for ph, j in self.ckeys
        )
        phi = _coeff_list(self.phi(), 1)
        hphi = self.combination(sp.expand(self.phi().as_expr()), [])
        decls = self.table_decls()
        sides = [(self.a, plans[0], sqs[0])]
        if self.b.name != self.a.name:
            sides.append((self.b, plans[1], sqs[1]))
        body = [
            *(f"  {line}" for line in self.rel_lines),
            *(f"  {line}" for line in self.facts),
            f"  have hP : PhOK {env} {M} [] Pt {keys} := {_anon(phok)}",
            f"  have hC : CoefOK {env} {M} (([] : List ℝ).map ex) Ct Qt {ckeys} := {_anon(coefok)}",
            (
                f"  have hF : ∀ i ∈ ({fsl} : List ℕ), ∀ k, ex ({env}.phase i k) = "
                f"om {M} ^ (Pt i k).1 * mono (([] : List ℝ).map ex) (Pt i k).2 := "
                f"{self.vector_proof(unfold)}"
            ),
        ]
        for i, (side, plan, _sq) in enumerate(sides):
            tag = side.name
            decls += self.plan_decls(tag, plan, dim)
            decls.append(
                f"set_option maxHeartbeats 0 in\ntheorem LV{tag} : ({tag}.nodes.zip L{tag}).all "
                f"(fun p => leafOKW {env}.shape {M} Pt Ct p.1 p.2) = true := by decide +kernel"
            )
            body.append(
                f"  have e{i} := eval_veW {env} {M} [] Pt Ct Qt {keys} {ckeys} {fsl} {tag} "
                f"(by norm_num) {K} hP hC hF L{tag} {K} LV{tag} ST{tag} FN{tag} {K} CH{tag} {K}"
            )
        last = len(sides) - 1
        t0, t1 = self.a.name, self.b.name
        decls.append(
            "set_option maxHeartbeats 0 in\n"
            "/-- The two tables agree at every boundary value. -/\n"
            f"theorem rows : (assigns {dim} {t0}.bnd).all (rowOK {M} {dim} {_ints(phi)} "
            f"{_ints(vecs[0])} {_ints(vecs[1])} FN{t0} FN{t1}) = true := by decide +kernel"
        )
        body.append(
            f"  refine equal_of_values {M} (by norm_num) [] FN{t0} FN{t1} {K} e0 e{last} "
            f"{self.l_text(lcd)} ?_ {_ints(phi)} {_ints(vecs[0])} {_ints(vecs[1])} ?_ ?_ ?_ "
            f"{K} {K} rows"
        )
        body.append(f"  · {self.factor_ne(lcd)}")
        cvz = "simp only [cvz] <;> (try push_cast) <;> "
        body.append(f"  · {cvz}{hphi}")
        for (tag, sq), hf in zip([(t0, sqs[0]), (t1, sqs[1])], hfs, strict=True):
            o, den = _kw_nf(sq)
            body += [
                f"  · rw [KW_nf {env}.shape Qt {tag} {_ints_nat(o)} {_nat_lit(den)} {K}]",
                (
                    "    simp only [rtInv, List.map_cons, List.map_nil, List.prod_cons, "
                    "List.prod_nil, cvz, pow_zero, pow_one, mul_one, Nat.cast_one, inv_one] <;> "
                    f"(try push_cast) <;> {hf}"
                ),
            ]
        sl, sr = self.scalar_text(self.s0), self.scalar_text(self.s1)
        head = out.statement(sl, self.a, sr, self.b)
        out.decls += [
            *decls,
            (
                "set_option maxHeartbeats 0 in\n"
                "/-- The two networks are equal, compared at every boundary value. -/\n"
                f"theorem {name} :\n    {head} := by\n" + "\n".join(body)
            ),
        ]
        out.diagram_theorem(name, "", "", sl, self.a, sr, self.b)
        return out.source(
            lead=f"  proof by exact contraction at every boundary value, ζ = om {M}",
            imports=VALUE_IMPORTS,
        )

    def factor_ne(self, lcd: int) -> str:
        """The proof that the common factor is not zero."""
        if self.lmul == 1:
            return "norm_num"
        x = int(self.lmul.args[0])
        return f"exact mul_ne_zero (by norm_num) (rt_ne {x} (by norm_num))"


__all__ = ["MAX_VALUES", "export_values", "lighter"]
