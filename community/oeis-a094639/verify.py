"""Verify the rational irreducibility of the degree-1023 and degree-4095
Catalan-square truncations in OEIS A094639. Requires python-flint 0.9.0.

The monic integer reciprocal has the same factor degrees over Q as the source.
Its monic integral factors retain their degrees at every prime. Therefore
every rational factor degree is a subset sum of the modular irreducible
degrees, counted with multiplicity. The intersection of these sets here
excludes all degrees from 1 to floor(n/2). Rabin's criterion proves each
modular factor irreducible via Frobenius powers.
"""
import json
from math import prod
from pathlib import Path

from flint import fmpz, nmod_poly


def frobenius_power(x, prime, iterations, modulus):
    """Compute x^(prime^iterations) by modular composition."""
    frobenius = x.pow_mod(prime, modulus)
    result = x
    while iterations:
        if iterations % 2:
            result = result.compose_mod(frobenius, modulus)
        iterations //= 2
        if iterations:
            frobenius = frobenius.compose_mod(frobenius, modulus)
    return result


def verify_irreducible(factor, prime):
    degree = factor.degree()
    assert degree > 0 and factor.leading_coefficient() == 1
    x = nmod_poly([0, 1], prime) % factor
    assert frobenius_power(x, prime, degree, factor) == x
    for divisor, _ in fmpz(degree).factor():
        power = frobenius_power(x, prime, degree // int(divisor), factor)
        assert (power - x).gcd(factor).degree() == 0


def verify_truncation(n, certificates):
    catalans = [1]
    for index in range(1, n + 1):
        value, remainder = divmod(catalans[-1] * (4 * index - 2), index + 1)
        assert remainder == 0
        catalans.append(value)

    candidates = set(range(1, n // 2 + 1))
    for record in certificates:
        prime = record["p"]
        assert fmpz(prime).is_prime()
        reciprocal = nmod_poly([int(c % prime)**2 % prime for c in reversed(catalans)], prime)
        unit, factors = reciprocal.factor()
        assert unit == 1 and prod(factor**e for factor, e in factors) == reciprocal
        degrees = []
        for factor, multiplicity in factors:
            verify_irreducible(factor, prime)
            degrees.extend([factor.degree()] * multiplicity)

        expected = [d for d, count in record["degrees"] for _ in range(count)]
        assert sorted(degrees) == sorted(expected)
        possible = {0}
        for degree in degrees:
            possible |= {subtotal + degree for subtotal in possible}
        candidates &= possible
        assert len(candidates) == record["left"]
        print(f"n={n}, prime={prime}, remaining candidate degrees={len(candidates)}")
    assert not candidates


if __name__ == "__main__":
    records = json.loads(Path(__file__).with_name("factor-degrees.json").read_text())
    for truncation in sorted({row["n"] for row in records}):
        verify_truncation(truncation, [row for row in records if row["n"] == truncation])
