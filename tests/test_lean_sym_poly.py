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

"""The merged ``ip_add`` and filtered ``ip_modc`` of lean_sym against term-by-term insertion."""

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


if __name__ == "__main__":
    test_ip_add_matches_insertion()
    test_ip_modc_matches_insertion()
    test_modc_pm()
    print("ok")
