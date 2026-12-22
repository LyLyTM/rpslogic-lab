"""Print the exact tables quoted in the README. Fractions are exact;
floats appear only in the weight/injection trade-off tables, which are
grid searches over numeric phasor sums and are labelled as such."""

import math
from fractions import Fraction as F

from rpslogic.core import (
    TARGETS, angular_margin, bfs_levels, capture_mfpt, capture_probability,
    census_ops, eta_flip, find_expr, injected_op, is_reflection_symmetric,
    is_selective, phasor_majority, phasor_op, weighted_op,
)

print("== 1. Census of equivariant commutative idempotent ops on Z_n ==")
for n in range(1, 10):
    ops = census_ops(n)
    sel = sum(1 for g in ops if is_selective(g, n))
    refl = sum(1 for g in ops if is_reflection_symmetric(g, n))
    print(f"n={n}: total={len(ops)} selective={sel} "
          f"reflection-symmetric={refl}")

print("\n== 2. Phasor + constant bias: nearest-state operation ==")
for n in (3, 5, 7, 9):
    for phi in (F(1, 4 * n), F(-1, 4 * n)):
        t = phasor_op(n, phi)
        sel = all(t[(a, b)] in (a, b) for a in range(n) for b in range(n))
        print(f"n={n} phi/pi={phi}: row0={[t[(0, b)] for b in range(n)]} "
              f"selective={sel}")
print("n=3 bias interval: win for phi/pi in (0, 1/3), lose for (-1/3, 0), "
      "tie at 0 and +-1/3")
for phi in (F(1, 36), F(1, 12), F(1, 6), F(1, 4), F(11, 36)):
    print(f"  phi/pi={phi}: angular margin/pi={angular_margin(phi)}")

print("\n== 3. Expression-tree BFS: both chiralities vs one ==")
results = {}
for label, gates, unary in [
        ("both W+L", "WL", None),
        ("win only", "W", None),
        ("win + reflection unary", "W", lambda v: (-v) % 3),
        ("win + shift unary", "W", lambda v: (v + 1) % 3),
        ("both + reflection unary", "WL", lambda v: (-v) % 3)]:
    levels, size_of = bfs_levels(gates, unary=unary)
    counts = [len(l) for l in levels]
    total = sum(counts)
    mean = sum(F(s * c) for s, c in enumerate(counts)) / total
    diameter = max(s for s, c in enumerate(counts) if c)
    results[label] = (levels, size_of)
    print(f"{label}: levels={counts}")
    print(f"  total={total} diameter={diameter} mean size={mean} "
          f"({float(mean):.3f})")
    print("  " + " ".join(f"{t}={size_of[v]}" for t, v in TARGETS.items()))

print("\n== 4. Minimum expressions for max/min/carry ==")
for label, gates in (("both W+L", "WL"), ("win only", "W")):
    levels, size_of = results[label]
    for t in ("max", "min", "carry", "sum3"):
        print(f"{label} {t} size={size_of[TARGETS[t]]}: "
              f"{find_expr(TARGETS[t], gates, levels, size_of)}")

print("\n== 5. No constants: closure of {x, y} ==")
from rpslogic.core import LEAVES
for gates in ("WL", "W"):
    levels, _ = bfs_levels(gates, leaves=LEAVES[:2])
    print(f"gates={gates}: levels={[len(l) for l in levels]} "
          f"(max/min unreachable)")

print("\n== 6. Unequal input weights break commutativity (numeric) ==")
for ratio in (F(1, 2), F(3, 4), F(1), F(5, 4), F(3, 2), F(2)):
    t = weighted_op(float(ratio))
    viol = sum(1 for a in range(3) for b in range(3)
               if t[(a, b)] != t[(b, a)])
    print(f"weight ratio={ratio}: commutativity violations={viol}/9 "
          f"row0={[t[(0, b)] for b in range(3)]}")
for phi_deg in (0, 5, 15, 30):
    print(f"  bias={phi_deg} deg: amplitude-mismatch flip eta="
          f"{eta_flip(phi_deg):.6f}")

print("\n== 7. Injected signal cannot make n=5 selective (grid search) ==")
best = (0, None)
for s in range(5):
    for phi in (0.0, math.pi / 20, -math.pi / 20, math.pi / 10,
                -math.pi / 10):
        for bi in range(0, 121):
            beta = bi / 40
            t = injected_op(5, beta, s, phi)
            if t is None:
                continue
            if not all(t[(a, b)] == t[(b, a)]
                       for a in range(5) for b in range(5)):
                continue
            if not all(t[(a, a)] == a for a in range(5)):
                continue
            sel = sum(1 for a in range(5) for b in range(5)
                      if t[(a, b)] in (a, b))
            if sel > best[0]:
                best = (sel, (s, round(phi, 3), beta))
print(f"best selective entries under commutativity+idempotence: "
      f"{best[0]}/25 at (s, phi, beta)={best[1]}")

print("\n== 8. Three-input phasor majority ==")
mismatch = [(a, b, c, phasor_majority(a, b, c))
            for a in range(3) for b in range(3) for c in range(3)
            if phasor_majority(a, b, c) != sorted((a, b, c))[1]]
print(f"equals median except all-distinct inputs (phasor sum = 0): "
      f"{mismatch}")

print("\n== 9. Phase-noise capture: exact first passage on 12 bins ==")
for p in (F(1, 2), F(3, 5), F(2, 3)):
    print(f"p={p}: P(capture at target | start 1/6/11) = "
          f"{[str(capture_probability(k, 12, p)) for k in (1, 6, 11)]}")
    print(f"      MFPT(start 1/6) = "
          f"{[str(capture_mfpt(k, 12, p)) for k in (1, 6)]}")
