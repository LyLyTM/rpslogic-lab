"""Exact small-scale reconstruction of rock-paper-scissors (RPS) logic:
chirality as a resource for physical computation.

Source of inspiration: Young-Kyun Kwon, "Rock-paper-scissors logic:
chirality as a resource for physical computation", arXiv:2612.32960
(submitted 20 Dec 2026). Only the abstract was read; everything here is an
explicit reconstruction, not a reproduction of the author's proofs or
oscillator simulations.

Model
-----
States are Z_n. A binary operation f is cyclic-translation equivariant iff
f(a, b) = a + g(b - a) for some g : Z_n -> Z_n. Commutativity is exactly
g(-d) = g(d) - d, idempotence is g(0) = 0, and "conservative" (selective)
means g(d) in {0, d}: the output is always one of the two inputs.

Phasor realization: state k is the phasor exp(2*pi*i*k/n); the gate outputs
the state nearest in angle to exp(i*phi) * (zeta^a + zeta^b), where phi is
a constant phase bias. All angle comparisons are exact Fractions (angles
measured in units of pi).

Expression trees: leaves are the variables x, y and the constants 0, 1, 2
(size 0); each gate application adds 1 to the size. Functions
{0,1,2}^2 -> {0,1,2} are encoded as 9-byte strings and breadth-first search
over sizes is exact, so minimum tree sizes are proven, not estimated.
"""

import cmath
import itertools
import math
from fractions import Fraction
from operator import itemgetter

# --------------------------------------------------------------------------
# 1. Census of equivariant commutative operations on Z_n
# --------------------------------------------------------------------------


def census_ops(n):
    """All g with g(0)=0 and g(-d)=g(d)-d (mod n), enumerated by the free
    choices on each pair {d, -d}. Returns a list of tuples g[0..n-1].

    For even n the self-pair d = n/2 would need g(d) = g(d) - n/2, which is
    impossible, so the census is empty: no commutative equivariant
    idempotent operation exists at all, selective or not.
    """
    if n % 2 == 0:
        return []
    pairs = [(d, n - d) for d in range(1, n // 2 + 1)]
    ops = []
    for choices in itertools.product(range(n), repeat=len(pairs)):
        g = [0] * n
        for (d, nd), v in zip(pairs, choices):
            g[d] = v
            g[nd] = (v - d) % n
        ops.append(tuple(g))
    return ops


def is_selective(g, n):
    """Conservative: output always one of the inputs, g(d) in {0, d}."""
    return all(g[d] in (0, d) for d in range(n))


def is_reflection_symmetric(g, n):
    """f(-a, -b) = -f(a, b), i.e. g(-d) = -g(d)."""
    return all(g[(-d) % n] == (-g[d]) % n for d in range(n))


def op_table(g, n):
    return [[(a + g[(b - a) % n]) % n for b in range(n)] for a in range(n)]


def mirror(g, n):
    """Reflection conjugate: g'(d) = -g(-d). Maps selective ops to selective
    ops and swaps the two chiralities."""
    return tuple((-g[(-d) % n]) % n for d in range(n))


# The two selective operations on Z_3 (1 beats 0, 2 beats 1, 0 beats 2).
WIN_G = (0, 1, 0)    # g(1)=1, g(2)=0: output is the winner of the pair
LOSE_G = (0, 0, 2)   # g(1)=0: output is the loser (mirror image)


def win(a, b):
    return a if a == b else (a if (a - b) % 3 == 1 else b)


def lose(a, b):
    return a if a == b else (b if (a - b) % 3 == 1 else a)


OPS = {"W": win, "L": lose}

# --------------------------------------------------------------------------
# 2. Phasor realization with constant phase bias (exact angle arithmetic)
# --------------------------------------------------------------------------


def phasor_op(n, phi):
    """Table {(a, b): output} for nearest-state selection on
    exp(i*phi) * (zeta^a + zeta^b), phi given in units of pi as a Fraction.
    Returns None if any input pair ties or the phasor sum vanishes."""
    tab = {}
    for a in range(n):
        for b in range(n):
            d = (b - a) % n
            dd = d if 2 * d < n else d - n
            if 2 * abs(dd) == n:
                return None  # antipodal inputs: sum is exactly zero
            # direction of zeta^a + zeta^b, in units of pi (the scalar
            # 2*cos(pi*dd/n) is positive for |dd| < n/2)
            ang = Fraction(2 * a + dd, n) + phi
            dists = []
            for k in range(n):
                diff = (ang - Fraction(2 * k, n)) % 2
                dists.append(min(diff, 2 - diff))
            m = min(dists)
            if dists.count(m) > 1:
                return None
            tab[(a, b)] = dists.index(m)
    return tab


def angular_margin(phi):
    """Worst-case angular distance (units of pi) from the biased phasor sum
    direction to a decision boundary, over all input pairs on Z_3, for
    |phi| < 1/3. Distinct inputs bind through |phi| (the unbiased sum sits
    exactly on a boundary); equal inputs bind through 1/3 - |phi|."""
    phi = abs(phi)
    return min(phi, Fraction(1, 3) - phi)


# --------------------------------------------------------------------------
# 3. Expression-tree BFS over ternary functions of two variables
# --------------------------------------------------------------------------

PAIRS = [(x, y) for x in range(3) for y in range(3)]
LEAF_X = bytes(x for x, y in PAIRS)
LEAF_Y = bytes(y for x, y in PAIRS)
LEAVES = [LEAF_X, LEAF_Y] + [bytes([c] * 9) for c in range(3)]
LEAF_NAMES = {LEAF_X: "x", LEAF_Y: "y",
              bytes([0] * 9): "0", bytes([1] * 9): "1", bytes([2] * 9): "2"}

TARGETS = {
    "max": bytes(max(x, y) for x, y in PAIRS),
    "min": bytes(min(x, y) for x, y in PAIRS),
    "sum3": bytes((x + y) % 3 for x, y in PAIRS),
    "carry": bytes((x + y) // 3 for x, y in PAIRS),
    "med(x,y,1)": bytes(sorted((x, y, 1))[1] for x, y in PAIRS),
    "shift_x": bytes((x + 1) % 3 for x, y in PAIRS),
    "refl_x": bytes((-x) % 3 for x, y in PAIRS),
    "eq": bytes(1 if x == y else 0 for x, y in PAIRS),
    "lt": bytes(1 if x < y else 0 for x, y in PAIRS),
    "diff": bytes((x - y) % 3 for x, y in PAIRS),
    "prod": bytes((x * y) % 3 for x, y in PAIRS),
}

_TRANS = {
    name: {c: bytes(op(c, v) if v < 3 else v for v in range(256))
           for c in range(3)}
    for name, op in OPS.items()
}


def _columns(level):
    return [bytes(map(itemgetter(k), level)) for k in range(9)]


def bfs_levels(gates, leaves=LEAVES, max_size=None, unary=None):
    """Exact BFS by expression-tree size. `gates` is a string over 'WL';
    `unary`, if given, is a function on values applied pointwise at cost 1
    (an auxiliary shift/reflection). Returns (levels, size_of) where
    levels[s] lists the functions whose minimum size is exactly s."""
    seen = set(leaves)
    levels = [list(leaves)]
    cols = [_columns(levels[0])]
    size_of = {f: 0 for f in leaves}
    size = 0
    while max_size is None or size < max_size:
        size += 1
        new = set()
        if unary is not None:
            for f in levels[size - 1]:
                new.add(bytes(unary(v) for v in f))
        for i in range(size):
            j = size - 1 - i
            if j < i:
                continue
            for gname in gates:
                tr = _TRANS[gname]
                for f in levels[i]:
                    hcols = [cols[j][k].translate(tr[f[k]]) for k in range(9)]
                    new.update(zip(*hcols))
        newb = list(dict.fromkeys(
            bytes(t) for t in new if bytes(t) not in seen))
        for f in newb:
            size_of[f] = size
        seen.update(newb)
        levels.append(newb)
        cols.append(_columns(newb))
        if not newb:
            break
    return levels, size_of


def find_expr(target, gates, levels, size_of):
    """Reconstruct one minimum-size expression for `target` by preimage
    enumeration against the BFS levels."""
    memo = {}

    def rec(f):
        if f in LEAF_NAMES:
            return LEAF_NAMES[f]
        if f in memo:
            return memo[f]
        s = size_of[f]
        for i in range(s):
            j = s - 1 - i
            setj = set(levels[j])
            for gname in gates:
                op = OPS[gname]
                for f1 in levels[i]:
                    opts = []
                    for k in range(9):
                        pre = [v for v in range(3) if op(f1[k], v) == f[k]]
                        if not pre:
                            break
                        opts.append(pre)
                    else:
                        for combo in itertools.product(*opts):
                            f2 = bytes(combo)
                            if f2 in setj:
                                e = f"{gname}({rec(f1)},{rec(f2)})"
                                memo[f] = e
                                return e
        raise RuntimeError("expression not found")

    return rec(target)


def eval_expr(expr, x, y):
    """Evaluate an expression string over W/L/x/y/0/1/2 at one input pair."""
    pos = 0

    def parse():
        nonlocal pos
        ch = expr[pos]
        if ch in "WL":
            pos += 2  # gate letter and '('
            a = parse()
            pos += 1  # ','
            b = parse()
            pos += 1  # ')'
            return OPS[ch](a, b)
        pos += 1
        return {"x": x, "y": y, "0": 0, "1": 1, "2": 2}[ch]

    return parse()


def expr_size(expr):
    return sum(1 for ch in expr if ch in "WL")


# --------------------------------------------------------------------------
# 4. Trade-offs: input weights, injected signal, phasor majority (numeric)
# --------------------------------------------------------------------------


def _nearest(z, n):
    if abs(z) < 1e-9:
        return None
    angs = [abs((math.atan2(z.imag, z.real) - 2 * math.pi * k / n
                 + math.pi) % (2 * math.pi) - math.pi) for k in range(n)]
    if sorted(angs)[1] - sorted(angs)[0] < 1e-9:
        return None
    return min(range(n), key=lambda k: angs[k])


def weighted_op(ratio, phi_deg=15.0):
    """Phasor gate on Z_3 with unequal input weights (1, ratio) and bias.
    Returns the table {(a, b): output} or None on a tie."""
    tab = {}
    for a in range(3):
        for b in range(3):
            z = (cmath.exp(2j * math.pi * a / 3)
                 + ratio * cmath.exp(2j * math.pi * b / 3))
            z *= cmath.exp(1j * math.radians(phi_deg))
            out = _nearest(z, 3)
            if out is None:
                return None
            tab[(a, b)] = out
    return tab


def injected_op(n, beta, s, phi=0.0):
    """Phasor gate with an injected fixed signal beta * zeta^s added to the
    input sum. Returns the table or None on a tie / vanishing sum."""
    tab = {}
    for a in range(n):
        for b in range(n):
            z = (cmath.exp(2j * math.pi * a / n)
                 + cmath.exp(2j * math.pi * b / n)
                 + beta * cmath.exp(2j * math.pi * s / n))
            z *= cmath.exp(1j * phi)
            out = _nearest(z, n)
            if out is None:
                return None
            tab[(a, b)] = out
    return tab


def phasor_majority(a, b, c):
    """Three-input equal-weight phasor majority on Z_3 (no bias)."""
    z = sum(cmath.exp(2j * math.pi * v / 3) for v in (a, b, c))
    return _nearest(z, 3)


def eta_flip(phi_deg):
    """Amplitude mismatch eta (second input weight 1 + eta, eta < 0) at
    which the biased gate on inputs (0, 1) flips from winner 1 to loser 0,
    by bisection on the exact direction formula."""
    def direction(eta):
        z = 1 + (1 + eta) * cmath.exp(2j * math.pi / 3)
        return math.degrees(math.atan2(z.imag, z.real)) + phi_deg

    lo, hi = -0.999999, 0.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if direction(mid) > 60.0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


# --------------------------------------------------------------------------
# 5. Phase-noise capture: exact gambler's-ruin first passage on phase bins
# --------------------------------------------------------------------------


def capture_probability(k, n_bins, p):
    """Probability that a biased random walk on phase bins 0..n_bins,
    stepping +1 with probability p (Fraction), is absorbed at n_bins
    rather than 0, starting from bin k. Exact Fraction."""
    if k <= 0:
        return Fraction(0)
    if k >= n_bins:
        return Fraction(1)
    if p == Fraction(1, 2):
        return Fraction(k, n_bins)
    r = (1 - p) / p
    return (1 - r ** k) / (1 - r ** n_bins)


def capture_mfpt(k, n_bins, p):
    """Mean first-passage time (steps) to either absorbing bin, exact
    Fraction, from the standard biased-walk formula."""
    if k <= 0 or k >= n_bins:
        return Fraction(0)
    if p == Fraction(1, 2):
        return Fraction(k * (n_bins - k))
    q = 1 - p
    return (k - n_bins * capture_probability(k, n_bins, p)) / (q - p)
