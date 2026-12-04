"""F95: the sign of a delta over an even constant modulus whose constant is half of it."""

from __future__ import annotations

from archytaszx.semantics import lean_sym


def test_half_constant_delta_has_one_normal_form() -> None:
    plus = ((4, ()), (((), 2), ((1,), 1)))
    minus = ((4, ()), (((), 2), ((1,), -1)))
    assert lean_sym.del_poly(plus) == lean_sym.del_poly(minus) == (((), 2), ((1,), 1))


def test_odd_modulus_sign_is_the_first_coefficient() -> None:
    f = ((5, ()), (((), -2), ((1,), 1)))
    assert lean_sym.del_poly(f) == (((), 2), ((1,), -1))


def test_all_half_coefficients_stay() -> None:
    f = ((2, ()), (((), 1), ((1,), 1)))
    assert lean_sym.del_poly(f) == (((), 1), ((1,), 1))
