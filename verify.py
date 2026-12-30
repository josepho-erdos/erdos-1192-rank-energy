"""Independent finite checks for the low-rank energy note. Python 3.9+.

The data were generated via numerical Fourier transforms. This checker uses
exact counts over integers. No package, network connection or assertion flag
is needed. It does not purport to decide the asymptotic conjecture.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod
from operator import add, xor
from pathlib import Path
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digits(x, p, length):
    result = []
    for _ in range(length):
        x, a = divmod(x, p)
        result.append(a)
    return result


def pack(values, p):
    return sum((x % p) * p**i for i, x in enumerate(values))


def matrix_rank(x, p, m, n):
    """Eliminate rows modulo the prime p. The units digit is entry (0,0)."""
    entries = digits(x, p, m * n)
    pivots = {}
    for i in range(m):
        row = entries[i * n:(i + 1) * n]
        for col in range(n):
            if not row[col]:
                continue
            if col not in pivots:
                inv = pow(row[col], -1, p)
                pivots[col] = [v * inv % p for v in row]
                break
            row = [(v - row[col] * w) % p for v, w in zip(row, pivots[col])]
    return len(pivots)


def subspaces(p, n, t):
    if t > n:
        return 0
    return prod(p**n - p**i for i in range(t)) // prod(p**t - p**i for i in range(t))


def span(basis, p, d):
    vectors = [digits(x, p, d) for x in basis]
    return {pack([sum(a * x for a, x in zip(coef, col)) for col in zip(*vectors)], p)
            for coef in product(range(p), repeat=len(basis))}


def sums(points, r, op):
    """Count all ordered tuples with replacement by integer convolution."""
    counts = {0: 1}
    for _ in range(r):
        nxt = {}
        for a, multiplicity in counts.items():
            for b in points:
                s = op(a, b)
                nxt[s] = nxt.get(s, 0) + multiplicity
        counts = nxt
    require(sum(counts.values()) == len(points)**r, "lost a tuple")
    return counts


def energy(counts):
    return sum(t * t for t in counts.values())


@lru_cache(maxsize=None)
def rank_histogram(p, m, n):
    return Counter(matrix_rank(y, p, m, n) for y in range(p**(m*n)))


def exact_kernel_test(field_energy, N, p, m, n, k, err):
    """Use raw kernel counts, with no unspecified asymptotic constants."""
    r = n // k
    Q = p**(m * n)
    ranks = rank_histogram(p, m, n)
    for j in range(n + 1):
        ways = subspaces(p, n, j) * prod(p**m - p**i for i in range(j))
        require(ranks[j] == ways, f"rank count {j}")
    for t in range(n - k + 1):
        second = sum(num * subspaces(p, n-j, t)**2 for j, num in ranks.items())
        all_t = subspaces(p, n, t)
        small_t = subspaces(p, n - k, t)
        lhs = field_energy * err * second * all_t**(2*r - 2)
        require(lhs >= (N * small_t)**(2*r), f"kernel lower bound at t={t}")
    require(field_energy >= N**r and Q * field_energy >= N**(2*r), "basic lower bounds")


def check_case(case, spec):
    p, m, n, basis, axes = spec
    r, d = n, n * m  # These six examples have k = 1.
    Q = p**d
    require([case[key] for key in ("p", "m", "n", "error_basis", "axes")] ==
            [p, m, n, basis, axes], "unexpected case data")
    points = case["points"]
    expect = 1 + n * (p**m - 1) if axes else p**m
    require(len(points) == expect and sorted(set(points)) == points, "size or duplicates")
    require(all(type(x) is int and 0 <= x < Q for x in points), "invalid point")
    errors = span(basis, p, d)
    require(len(errors) == p**len(basis), "dependent errors")

    def digit_sum(x, y):
        return pack([a + b for a, b in zip(digits(x, p, d), digits(y, p, d))], p)

    op = xor if p == 2 else digit_sum
    for x in points:
        # The error set is a subspace, so subtraction can be replaced by addition.
        require(any(matrix_rank(op(x, e), p, m, n) <= 1 for e in errors),
                f"{x} outside the allowed set")
    if axes:
        require(all(sum(any(digits(x, p, d)[col::n]) for col in range(n)) <= 1
                    for x in points), "expected single-column matrices")
    fields = sums(points, r, op)
    integers = sums(points, r, add)
    for name, counts in [("field", fields), ("integer", integers)]:
        actual = energy(counts), len(counts), max(counts.values())
        stored = case[name + "_energy"], case[name + "_support"], case["max_" + name + "_f"]
        require(all(type(v) is int for v in stored) and actual == stored, f"{name} data mismatch")
    if axes:
        require(len(fields) == Q, "the explicit cover misses a matrix")
    ef, ez = energy(fields), energy(integers)
    require(max(ef, ez) <= r**d * min(ef, ez), "carry comparison")
    exact_kernel_test(ef, len(points), p, m, n, 1, len(errors))
    print(f"OK   F_{p}^{m}x{n}  h={len(basis)}  N={len(points):3d}"
          f"  E_field={ef}  E_integer={ez}  covered={len(fields)}/{Q}")


def check_shift_average():
    """Section 4 for every line T in F_2^(4 x 2), with label multiplicities."""
    Q = 256
    orbit = [x for x in range(Q) if matrix_rank(x, 2, 4, 2) == 1]
    require(len(orbit) == 45, "size of R_1")
    for s in (1, 2):
        unshifted = energy(sums(orbit, s, xor))
        total = 0
        for direction in range(1, Q):
            labels = orbit + [x ^ direction for x in orbit]
            total += energy(sums(labels, s, xor))
        expected = 2**(2*s - 1) * ((Q - 2) * unshifted + len(orbit)**(2*s))
        require(total == expected, f"random subspace average for s={s}")
    print("OK   Both collision identities over all 255 binary error lines")


def check_projections(m, n, k, expected):
    """Enumerate decompositions by their terms, independently of the proof.

    Each term is an m by n binary matrix. For the tested r=2 or 3 the
    final summand is determined once the first r-1 have been chosen.
    """
    r = n // k
    ranks = [matrix_rank(x, 2, m, n) for x in range(2**(m * n))]
    totals = []
    for d in range(1, n + 1):
        target = sum(1 << (i * n + i) for i in range(d))
        j = min(d, k)
        population = {x for x, rk in enumerate(ranks)
                      if rk == j and (d >= k or x < 2**(d * n))}
        # In the low-target branch the column space is the span of the
        # first d coordinate vectors. Distinct full-size row spaces in
        # the other branch must actually be in direct sum.
        count = 0
        for prefix in product(population, repeat=r-1):
            if r == 3 and prefix[0] >= prefix[1]:
                continue
            last = target
            for x in prefix:
                last ^= x
            if last not in population or last <= prefix[-1]:
                continue
            if d >= k:
                stacked = sum(x << (m*n*i) for i, x in enumerate(prefix + (last,)))
                if matrix_rank(stacked, 2, m*r, n) != n:
                    continue
                require(all(ranks[target ^ x] >= k for x in prefix + (last,)),
                        "residual rank too small")
            count += 1
        totals.append(count)
    require(totals == expected, f"edge totals {totals}, expected {expected}")
    print(f"OK   Binary {m}x{n} k={k} decomposition counts by target rank {totals}")


def main():
    specs = [
        (2, 6, 3, [], False),
        (2, 6, 3, [273], False),
        (2, 6, 3, [273, 242274], False),
        (2, 6, 3, [], True),
        (3, 4, 2, [], False),
        (3, 4, 2, [28], False),
    ]
    path = Path(__file__).resolve().parent / "certificates" / "cases.json"
    cases = json.loads(path.read_text(encoding="utf-8"))
    require(isinstance(cases, list) and len(cases) == len(specs), "expected six examples")
    for case, spec in zip(cases, specs):
        check_case(case, spec)
    check_shift_average()
    check_projections(6, 3, 1, [4, 16, 28])
    check_projections(4, 4, 2, [7, 48, 168, 280])
    print("OK   All finite checks passed. The asymptotic proofs are in WRITEUP.md.")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        raise SystemExit(f"FALLO / FAIL   {exc}") from exc
