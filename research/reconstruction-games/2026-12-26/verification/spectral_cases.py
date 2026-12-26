"""Graviterra. Independent finite cross-check for SPECTRAL and BINARY.

Run with Python 3.11+ and SymPy 1.14. The Lean proofs of both theorems
are independent of these small-size counts. A mask stores erased entries.
"""

from collections.abc import Iterator
from functools import cache, reduce
from itertools import permutations
from operator import or_

from sympy import QQ, Matrix, Poly, Rational, Symbol

X = Symbol("x")
Mask = tuple[int, ...]
Band = tuple[Rational, Rational]


def relabel(rows: Mask, perm: Mask) -> Mask:
    """New vertex j comes from old vertex perm[j]."""
    return tuple(
        sum(((rows[i] >> k) & 1) << j for j, k in enumerate(perm)) for i in perm
    )


def orbits(m: int) -> Iterator[Mask]:
    """Fix the empty row last. Send the empty column last or first."""
    last = m - 1
    all_bits = (1 << m) - 1
    for empty in (last, 0):
        valid = all_bits ^ (1 << empty)
        choices = [i for i in range(1, 1 << m) if i & valid == i]
        group = [
            g for g in permutations(range(m)) if g[last] == last and g[empty] == empty
        ]
        seen = set()
        for prefix in permutations(choices, last):
            if reduce(or_, prefix) != valid:
                continue
            rows = prefix + (0,)
            if rows not in seen:
                seen.update(relabel(rows, g) for g in group)
                yield rows


@cache
def isolate(coeffs: tuple[int, ...]) -> Band | None:
    poly = Poly.from_list(coeffs, X, domain=QQ)
    if not poly.is_irreducible:
        return None
    return max(band for band, _ in poly.intervals(eps=Rational(1, 10**9)))


def winner(m: int, contenders: list[tuple[Band, Mask]], diagonal: bool) -> str:
    best, rows = max(contenders)
    if any(band[1] >= best[0] for band, other in contenders if other != rows):
        raise ArithmeticError("root bands fail to prove a unique winner")
    path = tuple(1 << (i + 1) for i in range(m - 1)) + (0,)
    target = path if diagonal or m % 2 else path[:-2] + (0, 1 << (m - 1))
    if rows not in {relabel(target, g) for g in permutations(range(m))}:
        raise ArithmeticError("unexpected winning orbit")
    return "path" if target == path else "path+loop"


def check(m: int) -> None:
    count = off_diagonal = 0
    all_cases, fixed = [], []
    for rows in orbits(m):
        count += 1
        allowed = all(not (row >> i) & 1 for i, row in enumerate(rows))
        off_diagonal += int(allowed)
        q = Matrix([[1 - ((row >> j) & 1) for j in range(m)] for row in rows])
        band = isolate(tuple(map(int, q.charpoly(X).all_coeffs())))
        if band is not None:
            all_cases.append((band, rows))
            if allowed:
                fixed.append((band, rows))
    print(m, count, len(all_cases), winner(m, all_cases, False), off_diagonal,
          len(fixed), winner(m, fixed, True), sep="\t")


if __name__ == "__main__":
    print("size\torbits\tirreducible\twinner\tunit_diag\tirreducible_diag\twinner_diag")
    for order in (3, 4, 5):
        check(order)
