import itertools
import math
import unittest
from fractions import Fraction as F

from rpslogic.core import (
    LEAVES, LOSE_G, TARGETS, WIN_G, angular_margin, bfs_levels,
    capture_mfpt, capture_probability, census_ops, eta_flip, eval_expr,
    expr_size, find_expr, injected_op, is_reflection_symmetric,
    is_selective, lose, mirror, op_table, phasor_majority, phasor_op,
    weighted_op, win,
)


class CensusTest(unittest.TestCase):
    def test_counts(self):
        # odd n: n^((n-1)/2) equivariant+commutative+idempotent ops,
        # 2^((n-1)/2) selective, exactly 1 reflection-symmetric (midpoint);
        # even n: none at all.
        for n in range(1, 10):
            ops = census_ops(n)
            if n % 2 == 0:
                self.assertEqual(ops, [])
                continue
            self.assertEqual(len(ops), n ** ((n - 1) // 2))
            self.assertEqual(
                sum(1 for g in ops if is_selective(g, n)),
                2 ** ((n - 1) // 2))
            refl = [g for g in ops if is_reflection_symmetric(g, n)]
            self.assertEqual(len(refl), 1)
            # midpoint op g(d) = d*(n+1)/2 mod n
            self.assertEqual(
                refl[0], tuple(d * (n + 1) // 2 % n for d in range(n)))

    def test_brute_force_small_n(self):
        for n in range(1, 7):
            brute = [g for g in itertools.product(range(n), repeat=n)
                      if g[0] == 0 and all(
                          g[(-d) % n] == (g[d] - d) % n for d in range(n))]
            self.assertEqual(sorted(brute), sorted(census_ops(n)))

    def test_selective_breaks_reflection_and_mirrors(self):
        for n in (3, 5, 7):
            sel = [g for g in census_ops(n) if is_selective(g, n)]
            for g in sel:
                self.assertFalse(is_reflection_symmetric(g, n))
                self.assertIn(mirror(g, n), sel)
                self.assertNotEqual(mirror(g, n), g)
            # mirror pairs partition the selective ops
            self.assertEqual(len(sel) % 2, 0)

    def test_win_lose_tables(self):
        self.assertEqual(op_table(WIN_G, 3),
                         [[win(a, b) for b in range(3)] for a in range(3)])
        self.assertEqual(op_table(LOSE_G, 3),
                         [[lose(a, b) for b in range(3)] for a in range(3)])
        self.assertEqual(mirror(WIN_G, 3), LOSE_G)
        # the third equivariant op on Z_3 is the midpoint, output is the
        # state neither input chose: f(0,1) = 2
        mid = [g for g in census_ops(3)
               if is_reflection_symmetric(g, 3)][0]
        self.assertEqual(op_table(mid, 3)[0][1], 2)


class PhasorTest(unittest.TestCase):
    def test_n3_bias_sign_selects_chirality(self):
        for k in range(1, 12):
            phi = F(k, 36)
            t = phasor_op(3, phi)
            self.assertEqual([t[(0, b)] for b in range(3)], [0, 1, 0])
            t = phasor_op(3, -phi)
            self.assertEqual([t[(0, b)] for b in range(3)], [0, 0, 2])

    def test_n3_endpoints_tie(self):
        self.assertIsNone(phasor_op(3, F(0)))
        self.assertIsNone(phasor_op(3, F(1, 3)))
        self.assertIsNone(phasor_op(3, F(-1, 3)))

    def test_larger_odd_n_not_selective(self):
        # witness pair (0, 2): the sum points exactly at state 1
        for n in (5, 7, 9, 11):
            for phi in (F(1, 4 * n), F(-1, 4 * n)):
                t = phasor_op(n, phi)
                self.assertEqual(t[(0, 2)], 1)
                self.assertFalse(all(t[(a, b)] in (a, b)
                                     for a in range(n) for b in range(n)))

    def test_even_n_antipodal_vanishes(self):
        self.assertIsNone(phasor_op(4, F(1, 16)))
        self.assertIsNone(phasor_op(6, F(1, 24)))

    def test_margin(self):
        self.assertEqual(angular_margin(F(1, 6)), F(1, 6))   # optimum 30 deg
        self.assertEqual(angular_margin(F(1, 12)), F(1, 12))
        self.assertEqual(angular_margin(F(1, 4)), F(1, 12))
        self.assertEqual(angular_margin(F(0)), F(0))


class ExpressionTreeTest(unittest.TestCase):
    def test_both_chiralities_max_min_4(self):
        levels, size_of = bfs_levels("WL", max_size=4)
        self.assertEqual([len(l) for l in levels], [5, 14, 48, 300, 736])
        self.assertEqual(size_of[TARGETS["max"]], 4)
        self.assertEqual(size_of[TARGETS["min"]], 4)
        self.assertEqual(size_of[TARGETS["carry"]], 3)
        for name in ("max", "min", "carry"):
            e = find_expr(TARGETS[name], "WL", levels, size_of)
            self.assertEqual(expr_size(e), size_of[TARGETS[name]])
            for x in range(3):
                for y in range(3):
                    self.assertEqual(eval_expr(e, x, y),
                                     TARGETS[name][3 * x + y])

    def test_single_chirality_not_by_8(self):
        levels, size_of = bfs_levels("W", max_size=8)
        self.assertEqual([len(l) for l in levels],
                         [5, 7, 15, 48, 110, 215, 407, 656, 1169])
        self.assertNotIn(TARGETS["max"], size_of)
        self.assertNotIn(TARGETS["min"], size_of)
        # lose-only mirrors win-only level counts
        levels_l, _ = bfs_levels("L", max_size=8)
        self.assertEqual([len(l) for l in levels_l],
                         [len(l) for l in levels])

    def test_explicit_size14_expressions(self):
        # minimum is exactly 14 (full BFS in benchmarks); here we verify
        # explicit 14-gate expressions evaluate to max/min
        exprs = {
            "max": "W(W(1,W(2,W(0,W(1,W(2,W(x,y)))))),"
                   "W(2,W(0,W(1,W(2,W(0,W(x,W(y,1))))))))",
            "min": "W(W(2,W(0,W(1,W(2,W(x,W(y,0)))))),"
                   "W(0,W(1,W(2,W(0,W(1,W(x,W(y,2))))))))",
            "carry": "W(0,W(1,W(2,W(0,W(1,W(x,y))))))",
        }
        self.assertEqual(expr_size(exprs["max"]), 14)
        self.assertEqual(expr_size(exprs["min"]), 14)
        self.assertEqual(expr_size(exprs["carry"]), 6)
        for name, e in exprs.items():
            for x in range(3):
                for y in range(3):
                    self.assertEqual(eval_expr(e, x, y),
                                     TARGETS[name][3 * x + y])

    def test_no_constants_closure_tiny(self):
        levels, size_of = bfs_levels("WL", leaves=LEAVES[:2])
        self.assertEqual([len(l) for l in levels], [2, 2, 0])
        self.assertNotIn(TARGETS["max"], size_of)
        levels, _ = bfs_levels("W", leaves=LEAVES[:2])
        self.assertEqual([len(l) for l in levels], [2, 1, 0])


class TradeoffTest(unittest.TestCase):
    def test_weights_break_commutativity(self):
        for ratio in (F(3, 4), F(1), F(5, 4)):
            t = weighted_op(float(ratio))
            self.assertTrue(all(t[(a, b)] == t[(b, a)]
                                for a in range(3) for b in range(3)))
            self.assertEqual([t[(0, b)] for b in range(3)], [0, 1, 0])
        for ratio in (F(1, 2), F(3, 2), F(2)):
            t = weighted_op(float(ratio))
            self.assertTrue(any(t[(a, b)] != t[(b, a)]
                                for a in range(3) for b in range(3)))

    def test_injected_signal_cannot_fix_n5(self):
        best = 0
        for s in range(5):
            for phi in (0.0, math.pi / 20, -math.pi / 20):
                for bi in range(0, 31):
                    t = injected_op(5, bi / 10, s, phi)
                    if t is None:
                        continue
                    comm = all(t[(a, b)] == t[(b, a)]
                               for a in range(5) for b in range(5))
                    idem = all(t[(a, a)] == a for a in range(5))
                    if comm and idem:
                        sel = sum(1 for a in range(5) for b in range(5)
                                  if t[(a, b)] in (a, b))
                        best = max(best, sel)
        self.assertLess(best, 25)

    def test_phasor_majority_is_median_except_all_distinct(self):
        for a in range(3):
            for b in range(3):
                for c in range(3):
                    m = phasor_majority(a, b, c)
                    if len({a, b, c}) == 3:
                        self.assertIsNone(m)  # phasors cancel exactly
                    else:
                        self.assertEqual(m, sorted((a, b, c))[1])

    def test_eta_flip_special_values(self):
        self.assertAlmostEqual(eta_flip(30.0), -0.5, places=6)
        self.assertAlmostEqual(eta_flip(15.0), -(2 - math.sqrt(3)), places=6)
        self.assertAlmostEqual(eta_flip(0.0), 0.0, places=6)


class CaptureTest(unittest.TestCase):
    def test_ruin_exact(self):
        self.assertEqual(capture_probability(1, 12, F(1, 2)), F(1, 12))
        self.assertEqual(capture_probability(6, 12, F(2, 3)), F(64, 65))
        self.assertEqual(capture_probability(1, 12, F(2, 3)), F(2048, 4095))
        self.assertEqual(capture_probability(11, 12, F(3, 5)),
                         F(525297, 527345))

    def test_mfpt_exact(self):
        self.assertEqual(capture_mfpt(6, 12, F(1, 2)), F(36))
        self.assertEqual(capture_mfpt(1, 12, F(1, 2)), F(11))
        # drift toward the target raises capture probability but lengthens
        # mean absorption time from bin 1: the walk stops being absorbed
        # quickly at the near barrier and instead travels to the target
        self.assertEqual(capture_mfpt(1, 12, F(2, 3)), F(6827, 455))
        self.assertGreater(capture_mfpt(1, 12, F(2, 3)),
                           capture_mfpt(1, 12, F(1, 2)))

    def test_mfpt_against_dp(self):
        # independent check: solve the first-step equations exactly
        for n_bins, p in ((4, F(2, 3)), (5, F(3, 7))):
            # unknowns t_1..t_{n-1}: t_k - p t_{k+1} - (1-p) t_{k-1} = 1
            m = n_bins - 1
            A = [[F(0)] * (m + 1) for _ in range(m)]
            for k in range(1, n_bins):
                A[k - 1][k - 1] = F(1)
                if k + 1 < n_bins:
                    A[k - 1][k] = -p
                if k - 1 >= 1:
                    A[k - 1][k - 2] = -(1 - p)
                A[k - 1][m] = F(1)
            for col in range(m):
                piv = next(r for r in range(col, m) if A[r][col])
                A[col], A[piv] = A[piv], A[col]
                for r in range(m):
                    if r != col and A[r][col]:
                        f = A[r][col] / A[col][col]
                        A[r] = [a - f * b for a, b in zip(A[r], A[col])]
            for k in range(1, n_bins):
                self.assertEqual(A[k - 1][m] / A[k - 1][k - 1],
                                 capture_mfpt(k, n_bins, p))


if __name__ == "__main__":
    unittest.main()
