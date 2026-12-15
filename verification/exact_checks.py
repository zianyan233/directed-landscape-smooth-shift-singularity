#!/usr/bin/env python3
"""Rational replay of the split identity and the two averaging exponents."""
from fractions import Fraction as Q
from itertools import product


def check_parabolic_split():
    coords = list(map(Q, range(-3, 4))) + [Q(-2, 3), Q(4, 7)]
    durations = [Q(1, 64), Q(1, 7), Q(1, 3), Q(1), Q(2)]
    count = 0
    for x, y, z, a, b in product(coords, coords, coords, durations, durations):
        d = a + b
        chord = (b * x + a * y) / d
        lhs = (z - x) ** 2 / a + (y - z) ** 2 / b - (y - x) ** 2 / d
        assert lhs == (z - chord) ** 2 * d / (a * b)
        assert lhs >= 4 * (z - chord) ** 2 / d
        count += 1
    print(f"Parabolic split identity and off-chord loss: {count} exact cases")


def check_observation_grid():
    for ell in (Q(1, 8), Q(1), Q(8), Q(27, 8)):
        cube_root = {Q(1, 8): Q(1, 2), Q(1): Q(1), Q(8): Q(2), Q(27, 8): Q(3, 2)}[ell]
        for k in range(20):
            q = 2 ** k
            n, m = q ** 6, q ** 3
            d = ell / n
            d13 = cube_root / q ** 2
            assert d13 ** 3 == d
            assert m * d13 ** 2 == cube_root ** 2 / q
            assert n * d13 ** 2 / m == cube_root ** 2 / q
            for drift in (Q(-2, 3), Q(0), Q(5, 7)):
                # Constant potential on the paths: its net contribution is exact.
                assert n * m * d * drift / m == ell * drift
    print("Shrinking spatial width, geometric variance factor, signed signal: 80 grids")


def check_covariance_row_and_independence():
    # A summable symmetric envelope with an exact telescoping total.
    # It is not asserted to be the exact Airy covariance.
    def envelope(j):
        r = abs(j)
        return Q(1, (1 + r) * (2 + r))

    envelope_sum = Q(3, 2)
    for m in range(1, 130):
        row_sums = [sum(envelope(l - j) for l in range(m)) for j in range(m)]
        assert max(row_sums) <= envelope_sum
        assert sum(row_sums) <= m * envelope_sum
        # Multiplying a covariance block by n models n independent slabs.
        # Test the normalization rather than iterating over n*m points.
        for n in (1, 13, 64):
            normalized = n * sum(row_sums) / m ** 2
            assert normalized <= Q(n, m) * envelope_sum
    print("Finite covariance block bounds: 129 widths, 3 slab counts each")


if __name__ == "__main__":
    check_parabolic_split()
    check_observation_grid()
    check_covariance_row_and_independence()
    print("PASS: exact rational checks (not a numerical simulation of the landscape)")
