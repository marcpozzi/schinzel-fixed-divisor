#!/usr/bin/env python3
"""Construct primitive integral forms attaining both Schinzel maxima."""
from functools import lru_cache
from itertools import product
from math import gcd, prod
from pathlib import Path
import json

def dot(x, y):
    return sum(a*b for a, b in zip(x, y))
def explicit_form(x,y,z):
    A=x+y+z
    B=x*y+x*z+y*z
    C=x*y*z
    return A*(A*B-C)*(
        A*C*C*(A*B-C)-24*A**7*C+160*B**5-168*A*A*B**4
        +26*A**4*C*C+160*A**6*B*B+2*A**3*B*B*C-8*A**5*B*C
    )





MODULI = (256, 81, 25, 7, 11, 13)
PRIMES = (2, 3, 5, 7, 11, 13)


def crt(values, moduli):
    q = prod(moduli)
    return sum(v*(q//m)*pow(q//m, -1, m) for m, v in zip(moduli, values)) % q


def projective_form_factors(p):
    if p == 3:
        factors = [a for a in product(range(p), repeat=3)
                   if next((t for t in a if t), 0) == 1]
        return factors + [(0, 0, 1)]
    a = (1, 1, 1)
    b = (0, 1, 2)
    pencil = [tuple((x+i*y) % p for x, y in zip(a, b)) for i in range(p)] + [b]
    copies, extra = divmod(14, len(pencil))
    return copies*pencil + extra*[a]


def align(local_factors, positions, p, modulus):
    # Match a unit coordinate in each local factor to the same coefficient of
    # the final factors. That coefficient will be the integral number one.
    @lru_cache(None)
    def search(rest, i):
        if i == len(positions):
            return []
        j = positions[i]
        for k, factor in enumerate(rest):
            if factor[j] % p:
                tail = search(rest[:k]+rest[k+1:], i+1)
                if tail is not None:
                    u = pow(factor[j], -1, modulus)
                    return [tuple(v*u % modulus for v in factor), *tail]
        return None

    result = search(tuple(local_factors), 0)
    assert result is not None
    assert all(f[j] == 1 for f, j in zip(result, positions))
    return result


def main():
    root = Path(__file__).parent
    two = [tuple(a) for a in json.loads(
        (root/"rank_three_split_d14_witness.json").read_text())]
    pivots = [next(j for j, a in enumerate(factor) if a % 2) for factor in two]
    local = [align(two if p == 2 else projective_form_factors(p), pivots, p, m)
             for p, m in zip(PRIMES, MODULI)]
    factors = [tuple(crt(coordinate, MODULI) for coordinate in zip(*rows))
               for rows in zip(*local)]
    assert all(f[j] == 1 for f, j in zip(factors, pivots))
    D1 = prod(MODULI)
    D = 2*D1
    odd = D1//256
    a = crt((1, 0), (512, odd))
    b = crt((0, 1), (512, odd))

    def split(x):
        return prod(dot(x, factor) for factor in factors)

    adjustment = D-b*split((1, 0, 0))

    def ordinary(x):
        return a*explicit_form(*x)+b*split(x)+adjustment*x[0]**14

    simplex = [x for x in product(range(15), repeat=3) if sum(x) <= 14]
    assert gcd(*(split(x) for x in simplex)) == D1
    assert gcd(*(ordinary(x) for x in simplex)) == D
    assert all(split(x) % D1 == ordinary(x) % D == 0
               for x in product(range(-8, 9), repeat=3))
    # The X^14 coefficient equals D. Every possible common prime must divide
    # D, and all those primes are excluded by the local reductions.
    assert ordinary((1, 0, 0)) == D and adjustment % D == 0
    print(f"{len(simplex)} exact simplex values, signed-grid replay, and exact gcds")
    print(f"split={D1} ordinary={D}, CRT weights {a}, {b}")
    print(f"coefficient adjustment={adjustment}")
    print(factors)
    return dict(split_factors=factors,pivots=pivots,split_maximum=D1,
                ordinary_maximum=D,ordinary_even_weight=a,ordinary_odd_weight=b,
                ordinary_adjustment=adjustment)


if __name__ == "__main__":
    main()
