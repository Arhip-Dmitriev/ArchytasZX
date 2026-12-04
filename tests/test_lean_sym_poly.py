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

"""lean_sym's merged ``ip_add``, filtered ``ip_modc`` and ``ip_lin`` against term-by-term
insertion, and the one-pass ``ren_list`` against ``ren_one`` in turn."""

from __future__ import annotations

import random

from archytaszx.semantics import lean_sym as ls


def _add_ref(p: ls.IPoly, q: ls.IPoly) -> ls.IPoly:
    out = p
    for m, c in reversed(q):
        out = ls.ip_ins(m, c, out)
    return out


def _modc_ref(k: int, p: ls.IPoly) -> ls.IPoly:
    acc: ls.IPoly = ()
    for m, c in reversed(p):
        acc = ls.ip_ins(m, ls._emod(c, k), acc)
    return acc


def _poly(rng: random.Random, strict: bool) -> ls.IPoly:
    mons = [
        tuple(sorted(rng.choices(range(4), k=rng.randint(0, 2)))) for _ in range(rng.randint(0, 6))
    ]
    terms = [(m, rng.randint(-3, 3)) for m in mons]
    if strict:
        terms = sorted({m: c for m, c in terms}.items())
    return tuple(terms)


def test_ip_add_matches_insertion() -> None:
    rng = random.Random(84)
    for _ in range(4000):
        p, q = _poly(rng, rng.random() < 0.8), _poly(rng, rng.random() < 0.8)
        assert ls.ip_add(p, q) == _add_ref(p, q)


def test_ip_modc_matches_insertion() -> None:
    rng = random.Random(85)
    for _ in range(4000):
        p = _poly(rng, rng.random() < 0.8)
        for k in (-3, 0, 1, 2, 5):
            assert ls.ip_modc(k, p) == _modc_ref(k, p)


def test_modc_pm() -> None:
    p = (((), 3), ((1,), -1), ((1, 2), 4))
    assert ls._modc_pm(4, p) == ((((), 3), ((1,), 3)), ls.ip_modc(4, ls.ip_smul(-1, p)))


def _lin_ref(x: int, p: ls.IPoly) -> tuple[ls.IPoly, ls.IPoly] | None:
    if not all(m.count(x) <= 1 for m, _ in p):
        return None
    a: ls.IPoly = ()
    b: ls.IPoly = ()
    for m, c in reversed(p):
        if x in m:
            mm = list(m)
            mm.remove(x)
            a = ls.ip_ins(tuple(mm), c, a)
        else:
            b = ls.ip_ins(m, c, b)
    return a, b


def test_ip_lin_matches_insertion() -> None:
    rng = random.Random(86)
    for _ in range(4000):
        p = _poly(rng, rng.random() < 0.8)
        for x in range(4):
            assert ls.ip_lin(x, p) == _lin_ref(x, p)


def test_geo_am_matches_geo_data() -> None:
    rng = random.Random(88)
    for _ in range(3000):
        ps = tuple(((rng.choice((2, 4, 3)), ()), _poly(rng, rng.random() < 0.9)) for _ in range(3))
        for x in range(4):
            for k, big_l in ((2, 4), (4, 8), (3, 12)):
                got = ls.geo_data(x, big_l, ps)
                want = None if got is None else ls.ip_modc(k, got[0])
                assert ls._geo_am(x, k, big_l, ps) == want


def _ren_ref(t: ls.STm, k: int, xs: list[int]) -> ls.STm:
    for x in xs:
        r = ls.ren_one(t, x, ls.RBASE + k)
        t = t if r is None else r
        k += 1
    return t


def test_ren_list_matches_ren_one() -> None:
    rng = random.Random(87)
    names = [0, 1, 2, 3, ls.RBASE, ls.RBASE + 1, ls.RBASE + 2]
    for _ in range(3000):

        def poly() -> ls.IPoly:
            acc: ls.IPoly = ()
            for _ in range(rng.randint(0, 4)):
                m = tuple(sorted(rng.choices(names, k=rng.randint(0, 2))))
                acc = ls.ip_add(acc, ((m, rng.randint(-2, 2)),))
            return acc

        sums = tuple((rng.choice(names), (2, ())) for _ in range(rng.randint(0, 4)))
        ds = tuple(((3, ()), poly()) for _ in range(rng.randint(0, 3)))
        ps = tuple(((4, ()), poly()) for _ in range(rng.randint(0, 3)))
        t: ls.STm = (ls.of_q(1), sums, ds, ps)
        xs = [v for v, _ in sums] + rng.choices(names, k=2)
        k = rng.randint(0, 2)
        assert ls.ren_list(t, k, xs) == _ren_ref(t, k, xs)


if __name__ == "__main__":
    test_ip_add_matches_insertion()
    test_ip_modc_matches_insertion()
    test_modc_pm()
    test_ip_lin_matches_insertion()
    test_geo_am_matches_geo_data()
    test_ren_list_matches_ren_one()
    print("ok")
