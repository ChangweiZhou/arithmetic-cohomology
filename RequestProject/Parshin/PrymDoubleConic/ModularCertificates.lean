import Mathlib.Tactic
import Mathlib.FieldTheory.Separable

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
noncomputable section
namespace ArithCoh.Parshin.PrymDoubleConic.Mod101

private instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩

def q (x y : ZMod 101) : ZMod 101 :=
  (1 : ZMod 101) * x +
    (100 : ZMod 101) * y ^ 2

def f (x y : ZMod 101) : ZMod 101 :=
  (1 : ZMod 101) * x ^ 4 +
    (1 : ZMod 101) * x ^ 3 * y +
    (2 : ZMod 101) * x * y +
    (1 : ZMod 101) * y ^ 4 +
    (1 : ZMod 101) * y ^ 3 +
    (3 : ZMod 101) * y +
    (1 : ZMod 101)

def fX (x y : ZMod 101) : ZMod 101 :=
  (4 : ZMod 101) * x ^ 3 +
    (3 : ZMod 101) * x ^ 2 * y +
    (2 : ZMod 101) * y

def fY (x y : ZMod 101) : ZMod 101 :=
  (1 : ZMod 101) * x ^ 3 +
    (2 : ZMod 101) * x +
    (4 : ZMod 101) * y ^ 3 +
    (3 : ZMod 101) * y ^ 2 +
    (3 : ZMod 101)

def A (x y : ZMod 101) : ZMod 101 :=
  (99 : ZMod 101) * x ^ 4 +
    (4 : ZMod 101) * x ^ 3 * y ^ 2 +
    (100 : ZMod 101) * x ^ 3 * y +
    (3 : ZMod 101) * x ^ 2 * y ^ 3 +
    (2 : ZMod 101) * x * y +
    (2 : ZMod 101) * y ^ 4 +
    (4 : ZMod 101) * y ^ 3 +
    (6 : ZMod 101) * y +
    (2 : ZMod 101)

def C (x y : ZMod 101) : ZMod 101 :=
  (8 : ZMod 101) * x ^ 3 * y +
    (1 : ZMod 101) * x ^ 3 +
    (6 : ZMod 101) * x ^ 2 * y ^ 2 +
    (2 : ZMod 101) * x +
    (4 : ZMod 101) * y ^ 3 +
    (7 : ZMod 101) * y ^ 2 +
    (3 : ZMod 101)

def r (y : ZMod 101) : ZMod 101 :=
  (74 : ZMod 101) * y ^ 13 +
    (14 : ZMod 101) * y ^ 12 +
    (15 : ZMod 101) * y ^ 11 +
    (71 : ZMod 101) * y ^ 10 +
    (92 : ZMod 101) * y ^ 9 +
    (45 : ZMod 101) * y ^ 8 +
    (55 : ZMod 101) * y ^ 7 +
    (7 : ZMod 101) * y ^ 6 +
    (13 : ZMod 101) * y ^ 5 +
    (51 : ZMod 101) * y ^ 4 +
    (37 : ZMod 101) * y ^ 3 +
    (46 : ZMod 101) * y ^ 2 +
    (13 : ZMod 101) * y

def rDerivative (y : ZMod 101) : ZMod 101 :=
  (53 : ZMod 101) * y ^ 12 +
    (67 : ZMod 101) * y ^ 11 +
    (64 : ZMod 101) * y ^ 10 +
    (3 : ZMod 101) * y ^ 9 +
    (20 : ZMod 101) * y ^ 8 +
    (57 : ZMod 101) * y ^ 7 +
    (82 : ZMod 101) * y ^ 6 +
    (42 : ZMod 101) * y ^ 5 +
    (65 : ZMod 101) * y ^ 4 +
    (2 : ZMod 101) * y ^ 3 +
    (10 : ZMod 101) * y ^ 2 +
    (92 : ZMod 101) * y +
    (13 : ZMod 101)

def p (T : ZMod 101) : ZMod 101 :=
  (68 : ZMod 101) * T ^ 13 +
    (12 : ZMod 101) * T ^ 12 +
    (68 : ZMod 101) * T ^ 11 +
    (10 : ZMod 101) * T ^ 10 +
    (47 : ZMod 101) * T ^ 9 +
    (78 : ZMod 101) * T ^ 8 +
    (38 : ZMod 101) * T ^ 7 +
    (8 : ZMod 101) * T ^ 6 +
    (3 : ZMod 101) * T ^ 5 +
    (32 : ZMod 101) * T ^ 4 +
    (32 : ZMod 101) * T ^ 3 +
    (1 : ZMod 101) * T ^ 2 +
    (91 : ZMod 101) * T +
    (94 : ZMod 101)

def pDerivative (T : ZMod 101) : ZMod 101 :=
  (76 : ZMod 101) * T ^ 12 +
    (43 : ZMod 101) * T ^ 11 +
    (41 : ZMod 101) * T ^ 10 +
    (100 : ZMod 101) * T ^ 9 +
    (19 : ZMod 101) * T ^ 8 +
    (18 : ZMod 101) * T ^ 7 +
    (64 : ZMod 101) * T ^ 6 +
    (48 : ZMod 101) * T ^ 5 +
    (15 : ZMod 101) * T ^ 4 +
    (27 : ZMod 101) * T ^ 3 +
    (96 : ZMod 101) * T ^ 2 +
    (2 : ZMod 101) * T +
    (91 : ZMod 101)

def octavic (y : ZMod 101) : ZMod 101 :=
  (1 : ZMod 101) * y ^ 8 +
    (1 : ZMod 101) * y ^ 7 +
    (1 : ZMod 101) * y ^ 4 +
    (3 : ZMod 101) * y ^ 3 +
    (3 : ZMod 101) * y +
    (1 : ZMod 101)

def octavicDerivative (y : ZMod 101) : ZMod 101 :=
  (8 : ZMod 101) * y ^ 7 +
    (7 : ZMod 101) * y ^ 6 +
    (4 : ZMod 101) * y ^ 3 +
    (9 : ZMod 101) * y ^ 2 +
    (3 : ZMod 101)

def jacobian (x y : ZMod 101) : ZMod 101 :=
  (37 : ZMod 101) * x ^ 6 +
    (5 : ZMod 101) * x ^ 5 * y ^ 2 +
    (82 : ZMod 101) * x ^ 5 * y +
    (3 : ZMod 101) * x ^ 5 +
    (82 : ZMod 101) * x ^ 4 * y ^ 3 +
    (50 : ZMod 101) * x ^ 4 * y ^ 2 +
    (65 : ZMod 101) * x ^ 3 * y ^ 4 +
    (5 : ZMod 101) * x ^ 3 * y ^ 2 +
    (42 : ZMod 101) * x ^ 3 * y +
    (97 : ZMod 101) * x ^ 3 +
    (53 : ZMod 101) * x ^ 2 * y ^ 4 +
    (22 : ZMod 101) * x ^ 2 * y ^ 3 +
    (5 : ZMod 101) * x ^ 2 * y ^ 2 +
    (58 : ZMod 101) * x ^ 2 * y +
    (83 : ZMod 101) * x ^ 2 +
    (77 : ZMod 101) * x * y ^ 5 +
    (41 : ZMod 101) * x * y ^ 4 +
    (29 : ZMod 101) * x * y ^ 2 +
    (97 : ZMod 101) * x +
    (8 : ZMod 101) * y ^ 3 +
    (4 : ZMod 101) * y ^ 2 +
    (89 : ZMod 101)

def infinityX (x : ZMod 101) : ZMod 101 :=
  (8 : ZMod 101) * x ^ 4 +
    (6 : ZMod 101) * x ^ 3

def infinityY (x : ZMod 101) : ZMod 101 :=
  (2 : ZMod 101) * x ^ 4 +
    (8 : ZMod 101) * x +
    (4 : ZMod 101)

private def w_branch_squarefree_U (y : ZMod 101) : ZMod 101 :=
  (55 : ZMod 101) * y ^ 6 +
    (37 : ZMod 101) * y ^ 5 +
    (61 : ZMod 101) * y ^ 4 +
    (1 : ZMod 101) * y ^ 3 +
    (2 : ZMod 101) * y ^ 2 +
    (83 : ZMod 101) * y +
    (58 : ZMod 101)

private def w_branch_squarefree_V (y : ZMod 101) : ZMod 101 :=
  (31 : ZMod 101) * y ^ 7 +
    (75 : ZMod 101) * y ^ 6 +
    (61 : ZMod 101) * y ^ 5 +
    (2 : ZMod 101) * y ^ 4 +
    (26 : ZMod 101) * y ^ 3 +
    (71 : ZMod 101) * y ^ 2 +
    (49 : ZMod 101) * y +
    (27 : ZMod 101)

private def w_r_derivative_U (y : ZMod 101) : ZMod 101 :=
  (96 : ZMod 101) * y ^ 11 +
    (19 : ZMod 101) * y ^ 10 +
    (39 : ZMod 101) * y ^ 9 +
    (71 : ZMod 101) * y ^ 8 +
    (28 : ZMod 101) * y ^ 7 +
    (43 : ZMod 101) * y ^ 6 +
    (64 : ZMod 101) * y ^ 5 +
    (73 : ZMod 101) * y ^ 4 +
    (72 : ZMod 101) * y ^ 3 +
    (36 : ZMod 101) * y ^ 2 +
    (26 : ZMod 101) * y +
    (41 : ZMod 101)

private def w_r_derivative_V (y : ZMod 101) : ZMod 101 :=
  (47 : ZMod 101) * y ^ 12 +
    (24 : ZMod 101) * y ^ 11 +
    (74 : ZMod 101) * y ^ 10 +
    (3 : ZMod 101) * y ^ 9 +
    (6 : ZMod 101) * y ^ 8 +
    (29 : ZMod 101) * y ^ 7 +
    (94 : ZMod 101) * y ^ 6 +
    (90 : ZMod 101) * y ^ 5 +
    (82 : ZMod 101) * y ^ 4 +
    (99 : ZMod 101) * y ^ 3 +
    (56 : ZMod 101) * y ^ 2 +
    (89 : ZMod 101) * y +
    (98 : ZMod 101)

private def w_critical_values_squarefree_U (T : ZMod 101) : ZMod 101 :=
  (5 : ZMod 101) * T ^ 11 +
    (27 : ZMod 101) * T ^ 10 +
    (16 : ZMod 101) * T ^ 9 +
    (19 : ZMod 101) * T ^ 8 +
    (90 : ZMod 101) * T ^ 7 +
    (43 : ZMod 101) * T ^ 6 +
    (47 : ZMod 101) * T ^ 5 +
    (52 : ZMod 101) * T ^ 4 +
    (47 : ZMod 101) * T ^ 3 +
    (69 : ZMod 101) * T ^ 2 +
    (83 : ZMod 101) * T +
    (48 : ZMod 101)

private def w_critical_values_squarefree_V (T : ZMod 101) : ZMod 101 :=
  (54 : ZMod 101) * T ^ 12 +
    (96 : ZMod 101) * T ^ 11 +
    (45 : ZMod 101) * T ^ 10 +
    (16 : ZMod 101) * T ^ 9 +
    (36 : ZMod 101) * T ^ 8 +
    (99 : ZMod 101) * T ^ 7 +
    (80 : ZMod 101) * T ^ 6 +
    (51 : ZMod 101) * T ^ 5 +
    (71 : ZMod 101) * T ^ 4 +
    (34 : ZMod 101) * T ^ 3 +
    (99 : ZMod 101) * T ^ 2 +
    (4 : ZMod 101) * T +
    (96 : ZMod 101)

private def w_infinity_gradients_U (x : ZMod 101) : ZMod 101 :=
  (12 : ZMod 101) * x ^ 3 +
    (18 : ZMod 101) * x ^ 2 +
    (74 : ZMod 101) * x +
    (75 : ZMod 101)

private def w_infinity_gradients_V (x : ZMod 101) : ZMod 101 :=
  (53 : ZMod 101) * x ^ 3 +
    (94 : ZMod 101) * x ^ 2 +
    (54 : ZMod 101) * x +
    (74 : ZMod 101)

private def w_f_smooth_U (y : ZMod 101) : ZMod 101 :=
  (78 : ZMod 101) * y ^ 11 +
    (43 : ZMod 101) * y ^ 10 +
    (57 : ZMod 101) * y ^ 9 +
    (15 : ZMod 101) * y ^ 8 +
    (21 : ZMod 101) * y ^ 7 +
    (10 : ZMod 101) * y ^ 6 +
    (72 : ZMod 101) * y ^ 5 +
    (19 : ZMod 101) * y ^ 4 +
    (73 : ZMod 101) * y ^ 3 +
    (48 : ZMod 101) * y ^ 2 +
    (16 : ZMod 101) * y +
    (98 : ZMod 101)

private def w_f_smooth_V (y : ZMod 101) : ZMod 101 :=
  (23 : ZMod 101) * y ^ 11 +
    (58 : ZMod 101) * y ^ 10 +
    (26 : ZMod 101) * y ^ 9 +
    (28 : ZMod 101) * y ^ 8 +
    (27 : ZMod 101) * y ^ 7 +
    (78 : ZMod 101) * y ^ 6 +
    (78 : ZMod 101) * y ^ 5 +
    (13 : ZMod 101) * y ^ 4 +
    (44 : ZMod 101) * y ^ 3 +
    (17 : ZMod 101) * y ^ 2 +
    (51 : ZMod 101) * y +
    (62 : ZMod 101)

private def w_f_fx_resultant (y : ZMod 101) : ZMod 101 :=
  (27 : ZMod 101) * y ^ 12 +
    (7 : ZMod 101) * y ^ 11 +
    (54 : ZMod 101) * y ^ 10 +
    (14 : ZMod 101) * y ^ 9 +
    (5 : ZMod 101) * y ^ 8 +
    (44 : ZMod 101) * y ^ 7 +
    (91 : ZMod 101) * y ^ 6 +
    (14 : ZMod 101) * y ^ 5 +
    (23 : ZMod 101) * y ^ 4 +
    (23 : ZMod 101) * y ^ 3 +
    (64 : ZMod 101) * y ^ 2 +
    (82 : ZMod 101) * y +
    (54 : ZMod 101)

private def w_f_fy_resultant (y : ZMod 101) : ZMod 101 :=
  (27 : ZMod 101) * y ^ 12 +
    (7 : ZMod 101) * y ^ 11 +
    (40 : ZMod 101) * y ^ 10 +
    (57 : ZMod 101) * y ^ 9 +
    (96 : ZMod 101) * y ^ 8 +
    (1 : ZMod 101) * y ^ 7 +
    (39 : ZMod 101) * y ^ 6 +
    (89 : ZMod 101) * y ^ 5 +
    (35 : ZMod 101) * y ^ 4 +
    (6 : ZMod 101) * y ^ 3 +
    (64 : ZMod 101) * y ^ 2 +
    (77 : ZMod 101)

private def w_f_fx_membership_U (x y : ZMod 101) : ZMod 101 :=
  (48 : ZMod 101) * x ^ 2 * y ^ 6 +
    (48 : ZMod 101) * x ^ 2 * y ^ 5 +
    (48 : ZMod 101) * x ^ 2 * y ^ 4 +
    (43 : ZMod 101) * x ^ 2 * y ^ 3 +
    (18 : ZMod 101) * x ^ 2 * y ^ 2 +
    (56 : ZMod 101) * x * y ^ 5 +
    (20 : ZMod 101) * x * y ^ 4 +
    (76 : ZMod 101) * x * y ^ 3 +
    (60 : ZMod 101) * x * y ^ 2 +
    (20 : ZMod 101) * x * y +
    (27 : ZMod 101) * y ^ 8 +
    (81 : ZMod 101) * y ^ 7 +
    (5 : ZMod 101) * y ^ 6 +
    (93 : ZMod 101) * y ^ 5 +
    (5 : ZMod 101) * y ^ 4 +
    (62 : ZMod 101) * y ^ 3 +
    (33 : ZMod 101) * y ^ 2 +
    (21 : ZMod 101) * y +
    (54 : ZMod 101)

private def w_f_fx_membership_V (x y : ZMod 101) : ZMod 101 :=
  (89 : ZMod 101) * x ^ 3 * y ^ 6 +
    (89 : ZMod 101) * x ^ 3 * y ^ 5 +
    (89 : ZMod 101) * x ^ 3 * y ^ 4 +
    (65 : ZMod 101) * x ^ 3 * y ^ 3 +
    (46 : ZMod 101) * x ^ 3 * y ^ 2 +
    (98 : ZMod 101) * x ^ 2 * y ^ 7 +
    (98 : ZMod 101) * x ^ 2 * y ^ 6 +
    (84 : ZMod 101) * x ^ 2 * y ^ 5 +
    (87 : ZMod 101) * x ^ 2 * y ^ 4 +
    (43 : ZMod 101) * x ^ 2 * y ^ 3 +
    (86 : ZMod 101) * x ^ 2 * y ^ 2 +
    (96 : ZMod 101) * x ^ 2 * y +
    (46 : ZMod 101) * x * y ^ 8 +
    (83 : ZMod 101) * x * y ^ 7 +
    (48 : ZMod 101) * x * y ^ 6 +
    (58 : ZMod 101) * x * y ^ 5 +
    (99 : ZMod 101) * x * y ^ 4 +
    (6 : ZMod 101) * x * y ^ 3 +
    (41 : ZMod 101) * x * y ^ 2 +
    (20 : ZMod 101) * x * y +
    (37 : ZMod 101) * x +
    (85 : ZMod 101) * y ^ 9 +
    (69 : ZMod 101) * y ^ 8 +
    (71 : ZMod 101) * y ^ 7 +
    (92 : ZMod 101) * y ^ 6 +
    (58 : ZMod 101) * y ^ 5 +
    (27 : ZMod 101) * y ^ 4 +
    (30 : ZMod 101) * y ^ 3 +
    (5 : ZMod 101) * y ^ 2 +
    (85 : ZMod 101) * y

private def w_f_fy_membership_U (x y : ZMod 101) : ZMod 101 :=
  (16 : ZMod 101) * x ^ 2 * y ^ 6 +
    (24 : ZMod 101) * x ^ 2 * y ^ 5 +
    (3 : ZMod 101) * x ^ 2 * y ^ 4 +
    (20 : ZMod 101) * x ^ 2 * y ^ 3 +
    (18 : ZMod 101) * x ^ 2 * y ^ 2 +
    (19 : ZMod 101) * x ^ 2 +
    (89 : ZMod 101) * x * y ^ 7 +
    (84 : ZMod 101) * x * y ^ 6 +
    (95 : ZMod 101) * x * y ^ 5 +
    (92 : ZMod 101) * x * y ^ 4 +
    (83 : ZMod 101) * x * y ^ 3 +
    (92 : ZMod 101) * x * y ^ 2 +
    (92 : ZMod 101) * x +
    (9 : ZMod 101) * y ^ 8 +
    (12 : ZMod 101) * y ^ 7 +
    (68 : ZMod 101) * y ^ 6 +
    (96 : ZMod 101) * y ^ 5 +
    (6 : ZMod 101) * y ^ 4 +
    (76 : ZMod 101) * y ^ 3 +
    (72 : ZMod 101) * y ^ 2 +
    (61 : ZMod 101)

private def w_f_fy_membership_V (x y : ZMod 101) : ZMod 101 :=
  (85 : ZMod 101) * x ^ 3 * y ^ 6 +
    (77 : ZMod 101) * x ^ 3 * y ^ 5 +
    (98 : ZMod 101) * x ^ 3 * y ^ 4 +
    (81 : ZMod 101) * x ^ 3 * y ^ 3 +
    (83 : ZMod 101) * x ^ 3 * y ^ 2 +
    (82 : ZMod 101) * x ^ 3 +
    (97 : ZMod 101) * x ^ 2 * y ^ 7 +
    (94 : ZMod 101) * x ^ 2 * y ^ 6 +
    (3 : ZMod 101) * x ^ 2 * y ^ 5 +
    (90 : ZMod 101) * x ^ 2 * y ^ 4 +
    (9 : ZMod 101) * x ^ 2 * y ^ 2 +
    (82 : ZMod 101) * x ^ 2 * y +
    (9 : ZMod 101) * x ^ 2 +
    (3 : ZMod 101) * x * y ^ 8 +
    (5 : ZMod 101) * x * y ^ 7 +
    (71 : ZMod 101) * x * y ^ 6 +
    (62 : ZMod 101) * x * y ^ 5 +
    (18 : ZMod 101) * x * y ^ 4 +
    (74 : ZMod 101) * x * y ^ 3 +
    (65 : ZMod 101) * x * y ^ 2 +
    (9 : ZMod 101) * x * y +
    (78 : ZMod 101) * x +
    (55 : ZMod 101) * y ^ 9 +
    (31 : ZMod 101) * y ^ 8 +
    (93 : ZMod 101) * y ^ 7 +
    (7 : ZMod 101) * y ^ 6 +
    (85 : ZMod 101) * y ^ 5 +
    (70 : ZMod 101) * y ^ 4 +
    (28 : ZMod 101) * y ^ 3 +
    (93 : ZMod 101) * y ^ 2 +
    (40 : ZMod 101) * y +
    (39 : ZMod 101)

private def w_branch_squarefree_carry (y : ZMod 101) : ZMod 101 :=
  (3 : ZMod 101) * y ^ 14 +
    (9 : ZMod 101) * y ^ 13 +
    (11 : ZMod 101) * y ^ 12 +
    (5 : ZMod 101) * y ^ 11 +
    (4 : ZMod 101) * y ^ 10 +
    (16 : ZMod 101) * y ^ 9 +
    (21 : ZMod 101) * y ^ 8 +
    (16 : ZMod 101) * y ^ 7 +
    (7 : ZMod 101) * y ^ 6 +
    (10 : ZMod 101) * y ^ 5 +
    (12 : ZMod 101) * y ^ 4 +
    (8 : ZMod 101) * y ^ 3 +
    (7 : ZMod 101) * y ^ 2 +
    (4 : ZMod 101) * y +
    (1 : ZMod 101)

private theorem branch_squarefree_bezout (y : ZMod 101) :
    w_branch_squarefree_U y * octavic y + w_branch_squarefree_V y * octavicDerivative y = (38 : ZMod 101) := by
  have h : w_branch_squarefree_U y * octavic y + w_branch_squarefree_V y * octavicDerivative y =
      (38 : ZMod 101) + 101 * w_branch_squarefree_carry y := by
    dsimp [w_branch_squarefree_U, w_branch_squarefree_V, octavic, octavicDerivative, w_branch_squarefree_carry]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, zero_mul, add_zero] using h

private def w_r_derivative_carry (y : ZMod 101) : ZMod 101 :=
  (95 : ZMod 101) * y ^ 24 +
    (71 : ZMod 101) * y ^ 23 +
    (130 : ZMod 101) * y ^ 22 +
    (195 : ZMod 101) * y ^ 21 +
    (199 : ZMod 101) * y ^ 20 +
    (188 : ZMod 101) * y ^ 19 +
    (342 : ZMod 101) * y ^ 18 +
    (397 : ZMod 101) * y ^ 17 +
    (461 : ZMod 101) * y ^ 16 +
    (461 : ZMod 101) * y ^ 15 +
    (477 : ZMod 101) * y ^ 14 +
    (584 : ZMod 101) * y ^ 13 +
    (589 : ZMod 101) * y ^ 12 +
    (590 : ZMod 101) * y ^ 11 +
    (500 : ZMod 101) * y ^ 10 +
    (388 : ZMod 101) * y ^ 9 +
    (375 : ZMod 101) * y ^ 8 +
    (441 : ZMod 101) * y ^ 7 +
    (349 : ZMod 101) * y ^ 6 +
    (269 : ZMod 101) * y ^ 5 +
    (227 : ZMod 101) * y ^ 4 +
    (106 : ZMod 101) * y ^ 3 +
    (120 : ZMod 101) * y ^ 2 +
    (106 : ZMod 101) * y +
    (12 : ZMod 101)

private theorem r_derivative_bezout (y : ZMod 101) :
    w_r_derivative_U y * r y + w_r_derivative_V y * rDerivative y = (62 : ZMod 101) := by
  have h : w_r_derivative_U y * r y + w_r_derivative_V y * rDerivative y =
      (62 : ZMod 101) + 101 * w_r_derivative_carry y := by
    dsimp [w_r_derivative_U, w_r_derivative_V, r, rDerivative, w_r_derivative_carry]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, zero_mul, add_zero] using h

private def w_critical_values_squarefree_carry (T : ZMod 101) : ZMod 101 :=
  (44 : ZMod 101) * T ^ 24 +
    (114 : ZMod 101) * T ^ 23 +
    (114 : ZMod 101) * T ^ 22 +
    (157 : ZMod 101) * T ^ 21 +
    (236 : ZMod 101) * T ^ 20 +
    (239 : ZMod 101) * T ^ 19 +
    (322 : ZMod 101) * T ^ 18 +
    (356 : ZMod 101) * T ^ 17 +
    (436 : ZMod 101) * T ^ 16 +
    (433 : ZMod 101) * T ^ 15 +
    (517 : ZMod 101) * T ^ 14 +
    (531 : ZMod 101) * T ^ 13 +
    (541 : ZMod 101) * T ^ 12 +
    (554 : ZMod 101) * T ^ 11 +
    (452 : ZMod 101) * T ^ 10 +
    (486 : ZMod 101) * T ^ 9 +
    (438 : ZMod 101) * T ^ 8 +
    (411 : ZMod 101) * T ^ 7 +
    (353 : ZMod 101) * T ^ 6 +
    (293 : ZMod 101) * T ^ 5 +
    (307 : ZMod 101) * T ^ 4 +
    (184 : ZMod 101) * T ^ 3 +
    (320 : ZMod 101) * T ^ 2 +
    (126 : ZMod 101) * T +
    (131 : ZMod 101)

private theorem critical_values_squarefree_bezout (T : ZMod 101) :
    w_critical_values_squarefree_U T * p T + w_critical_values_squarefree_V T * pDerivative T = (17 : ZMod 101) := by
  have h : w_critical_values_squarefree_U T * p T + w_critical_values_squarefree_V T * pDerivative T =
      (17 : ZMod 101) + 101 * w_critical_values_squarefree_carry T := by
    dsimp [w_critical_values_squarefree_U, w_critical_values_squarefree_V, p, pDerivative, w_critical_values_squarefree_carry]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, zero_mul, add_zero] using h

private def w_infinity_gradients_carry (x : ZMod 101) : ZMod 101 :=
  (2 : ZMod 101) * x ^ 7 +
    (4 : ZMod 101) * x ^ 6 +
    (8 : ZMod 101) * x ^ 5 +
    (16 : ZMod 101) * x ^ 4 +
    (14 : ZMod 101) * x ^ 3 +
    (8 : ZMod 101) * x ^ 2 +
    (8 : ZMod 101) * x +
    (2 : ZMod 101)

private theorem infinity_gradients_bezout (x : ZMod 101) :
    w_infinity_gradients_U x * infinityX x + w_infinity_gradients_V x * infinityY x = (94 : ZMod 101) := by
  have h : w_infinity_gradients_U x * infinityX x + w_infinity_gradients_V x * infinityY x =
      (94 : ZMod 101) + 101 * w_infinity_gradients_carry x := by
    dsimp [w_infinity_gradients_U, w_infinity_gradients_V, infinityX, infinityY, w_infinity_gradients_carry]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, zero_mul, add_zero] using h

private def w_f_smooth_carry (y : ZMod 101) : ZMod 101 :=
  (27 : ZMod 101) * y ^ 23 +
    (34 : ZMod 101) * y ^ 22 +
    (80 : ZMod 101) * y ^ 21 +
    (87 : ZMod 101) * y ^ 20 +
    (121 : ZMod 101) * y ^ 19 +
    (160 : ZMod 101) * y ^ 18 +
    (212 : ZMod 101) * y ^ 17 +
    (218 : ZMod 101) * y ^ 16 +
    (326 : ZMod 101) * y ^ 15 +
    (283 : ZMod 101) * y ^ 14 +
    (327 : ZMod 101) * y ^ 13 +
    (381 : ZMod 101) * y ^ 12 +
    (441 : ZMod 101) * y ^ 11 +
    (436 : ZMod 101) * y ^ 10 +
    (359 : ZMod 101) * y ^ 9 +
    (302 : ZMod 101) * y ^ 8 +
    (271 : ZMod 101) * y ^ 7 +
    (339 : ZMod 101) * y ^ 6 +
    (289 : ZMod 101) * y ^ 5 +
    (171 : ZMod 101) * y ^ 4 +
    (180 : ZMod 101) * y ^ 3 +
    (153 : ZMod 101) * y ^ 2 +
    (127 : ZMod 101) * y +
    (99 : ZMod 101)

private theorem f_smooth_bezout (y : ZMod 101) :
    w_f_smooth_U y * w_f_fx_resultant y + w_f_smooth_V y * w_f_fy_resultant y = (67 : ZMod 101) := by
  have h : w_f_smooth_U y * w_f_fx_resultant y + w_f_smooth_V y * w_f_fy_resultant y =
      (67 : ZMod 101) + 101 * w_f_smooth_carry y := by
    dsimp [w_f_smooth_U, w_f_smooth_V, w_f_fx_resultant, w_f_fy_resultant, w_f_smooth_carry]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, zero_mul, add_zero] using h

private def w_f_fx_carry (x y : ZMod 101) : ZMod 101 :=
  (4 : ZMod 101) * x ^ 6 * y ^ 6 +
    (4 : ZMod 101) * x ^ 6 * y ^ 5 +
    (4 : ZMod 101) * x ^ 6 * y ^ 4 +
    (3 : ZMod 101) * x ^ 6 * y ^ 3 +
    (2 : ZMod 101) * x ^ 6 * y ^ 2 +
    (7 : ZMod 101) * x ^ 5 * y ^ 7 +
    (7 : ZMod 101) * x ^ 5 * y ^ 6 +
    (7 : ZMod 101) * x ^ 5 * y ^ 5 +
    (6 : ZMod 101) * x ^ 5 * y ^ 4 +
    (4 : ZMod 101) * x ^ 5 * y ^ 3 +
    (4 : ZMod 101) * x ^ 5 * y ^ 2 +
    (4 : ZMod 101) * x ^ 5 * y +
    (5 : ZMod 101) * x ^ 4 * y ^ 8 +
    (7 : ZMod 101) * x ^ 4 * y ^ 7 +
    (5 : ZMod 101) * x ^ 4 * y ^ 6 +
    (6 : ZMod 101) * x ^ 4 * y ^ 5 +
    (6 : ZMod 101) * x ^ 4 * y ^ 4 +
    (4 : ZMod 101) * x ^ 4 * y ^ 3 +
    (5 : ZMod 101) * x ^ 4 * y ^ 2 +
    (1 : ZMod 101) * x ^ 4 * y +
    (2 : ZMod 101) * x ^ 4 +
    (5 : ZMod 101) * x ^ 3 * y ^ 9 +
    (6 : ZMod 101) * x ^ 3 * y ^ 8 +
    (7 : ZMod 101) * x ^ 3 * y ^ 7 +
    (9 : ZMod 101) * x ^ 3 * y ^ 6 +
    (8 : ZMod 101) * x ^ 3 * y ^ 5 +
    (4 : ZMod 101) * x ^ 3 * y ^ 4 +
    (4 : ZMod 101) * x ^ 3 * y ^ 3 +
    (1 : ZMod 101) * x ^ 3 * y ^ 2 +
    (5 : ZMod 101) * x ^ 3 * y +
    (3 : ZMod 101) * x ^ 2 * y ^ 10 +
    (3 : ZMod 101) * x ^ 2 * y ^ 9 +
    (5 : ZMod 101) * x ^ 2 * y ^ 8 +
    (7 : ZMod 101) * x ^ 2 * y ^ 7 +
    (7 : ZMod 101) * x ^ 2 * y ^ 6 +
    (5 : ZMod 101) * x ^ 2 * y ^ 5 +
    (5 : ZMod 101) * x ^ 2 * y ^ 4 +
    (4 : ZMod 101) * x ^ 2 * y ^ 3 +
    (5 : ZMod 101) * x ^ 2 * y ^ 2 +
    (2 : ZMod 101) * x * y ^ 9 +
    (4 : ZMod 101) * x * y ^ 8 +
    (2 : ZMod 101) * x * y ^ 7 +
    (6 : ZMod 101) * x * y ^ 6 +
    (4 : ZMod 101) * x * y ^ 5 +
    (4 : ZMod 101) * x * y ^ 4 +
    (4 : ZMod 101) * x * y ^ 3 +
    (2 : ZMod 101) * x * y ^ 2 +
    (2 : ZMod 101) * x * y +
    (1 : ZMod 101) * y ^ 11 +
    (2 : ZMod 101) * y ^ 10 +
    (3 : ZMod 101) * y ^ 9 +
    (5 : ZMod 101) * y ^ 8 +
    (3 : ZMod 101) * y ^ 7 +
    (4 : ZMod 101) * y ^ 6 +
    (2 : ZMod 101) * y ^ 5 +
    (3 : ZMod 101) * y ^ 4 +
    (2 : ZMod 101) * y ^ 3 +
    (2 : ZMod 101) * y ^ 2 +
    (1 : ZMod 101) * y

private theorem f_fx_membership (x y : ZMod 101) :
    w_f_fx_resultant y = w_f_fx_membership_U x y * f x y + w_f_fx_membership_V x y * fX x y := by
  have h : w_f_fx_membership_U x y * f x y + w_f_fx_membership_V x y * fX x y =
      w_f_fx_resultant y + 101 * w_f_fx_carry x y := by
    dsimp [w_f_fx_resultant, w_f_fx_membership_U, w_f_fx_membership_V, f, fX, w_f_fx_carry]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, zero_mul, add_zero] using h.symm

private def w_f_fy_carry (x y : ZMod 101) : ZMod 101 :=
  (1 : ZMod 101) * x ^ 6 * y ^ 6 +
    (1 : ZMod 101) * x ^ 6 * y ^ 5 +
    (1 : ZMod 101) * x ^ 6 * y ^ 4 +
    (1 : ZMod 101) * x ^ 6 * y ^ 3 +
    (1 : ZMod 101) * x ^ 6 * y ^ 2 +
    (1 : ZMod 101) * x ^ 6 +
    (2 : ZMod 101) * x ^ 5 * y ^ 7 +
    (2 : ZMod 101) * x ^ 5 * y ^ 6 +
    (1 : ZMod 101) * x ^ 5 * y ^ 5 +
    (2 : ZMod 101) * x ^ 5 * y ^ 4 +
    (1 : ZMod 101) * x ^ 5 * y ^ 3 +
    (1 : ZMod 101) * x ^ 5 * y ^ 2 +
    (1 : ZMod 101) * x ^ 5 * y +
    (1 : ZMod 101) * x ^ 5 +
    (1 : ZMod 101) * x ^ 4 * y ^ 8 +
    (1 : ZMod 101) * x ^ 4 * y ^ 7 +
    (4 : ZMod 101) * x ^ 4 * y ^ 6 +
    (4 : ZMod 101) * x ^ 4 * y ^ 5 +
    (3 : ZMod 101) * x ^ 4 * y ^ 4 +
    (4 : ZMod 101) * x ^ 4 * y ^ 3 +
    (3 : ZMod 101) * x ^ 4 * y ^ 2 +
    (1 : ZMod 101) * x ^ 4 * y +
    (3 : ZMod 101) * x ^ 4 +
    (4 : ZMod 101) * x ^ 3 * y ^ 9 +
    (6 : ZMod 101) * x ^ 3 * y ^ 8 +
    (10 : ZMod 101) * x ^ 3 * y ^ 7 +
    (12 : ZMod 101) * x ^ 3 * y ^ 6 +
    (9 : ZMod 101) * x ^ 3 * y ^ 5 +
    (9 : ZMod 101) * x ^ 3 * y ^ 4 +
    (7 : ZMod 101) * x ^ 3 * y ^ 3 +
    (6 : ZMod 101) * x ^ 3 * y ^ 2 +
    (3 : ZMod 101) * x ^ 3 * y +
    (3 : ZMod 101) * x ^ 3 +
    (4 : ZMod 101) * x ^ 2 * y ^ 10 +
    (7 : ZMod 101) * x ^ 2 * y ^ 9 +
    (5 : ZMod 101) * x ^ 2 * y ^ 8 +
    (9 : ZMod 101) * x ^ 2 * y ^ 7 +
    (10 : ZMod 101) * x ^ 2 * y ^ 6 +
    (4 : ZMod 101) * x ^ 2 * y ^ 5 +
    (9 : ZMod 101) * x ^ 2 * y ^ 4 +
    (7 : ZMod 101) * x ^ 2 * y ^ 3 +
    (2 : ZMod 101) * x ^ 2 * y ^ 2 +
    (5 : ZMod 101) * x ^ 2 * y +
    (2 : ZMod 101) * x ^ 2 +
    (1 : ZMod 101) * x * y ^ 11 +
    (2 : ZMod 101) * x * y ^ 10 +
    (6 : ZMod 101) * x * y ^ 9 +
    (10 : ZMod 101) * x * y ^ 8 +
    (11 : ZMod 101) * x * y ^ 7 +
    (13 : ZMod 101) * x * y ^ 6 +
    (13 : ZMod 101) * x * y ^ 5 +
    (10 : ZMod 101) * x * y ^ 4 +
    (12 : ZMod 101) * x * y ^ 3 +
    (7 : ZMod 101) * x * y ^ 2 +
    (5 : ZMod 101) * x * y +
    (4 : ZMod 101) * x +
    (2 : ZMod 101) * y ^ 12 +
    (3 : ZMod 101) * y ^ 11 +
    (5 : ZMod 101) * y ^ 10 +
    (6 : ZMod 101) * y ^ 9 +
    (5 : ZMod 101) * y ^ 8 +
    (11 : ZMod 101) * y ^ 7 +
    (8 : ZMod 101) * y ^ 6 +
    (8 : ZMod 101) * y ^ 5 +
    (9 : ZMod 101) * y ^ 4 +
    (7 : ZMod 101) * y ^ 3 +
    (4 : ZMod 101) * y ^ 2 +
    (3 : ZMod 101) * y +
    (1 : ZMod 101)

private theorem f_fy_membership (x y : ZMod 101) :
    w_f_fy_resultant y = w_f_fy_membership_U x y * f x y + w_f_fy_membership_V x y * fY x y := by
  have h : w_f_fy_membership_U x y * f x y + w_f_fy_membership_V x y * fY x y =
      w_f_fy_resultant y + 101 * w_f_fy_carry x y := by
    dsimp [w_f_fy_resultant, w_f_fy_membership_U, w_f_fy_membership_V, f, fY, w_f_fy_carry]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, zero_mul, add_zero] using h.symm

theorem branch_derivative_nonzero {y : ZMod 101} (h : octavic y = 0) :
    octavicDerivative y ≠ 0 := by
  intro hder
  have hb := branch_squarefree_bezout y
  rw [h, hder, mul_zero, mul_zero, zero_add] at hb
  exact (by decide : (0 : ZMod 101) ≠ 38) hb

theorem shape_derivative_nonzero {y : ZMod 101} (h : r y = 0) :
    rDerivative y ≠ 0 := by
  intro hder
  have hb := r_derivative_bezout y
  rw [h, hder, mul_zero, mul_zero, zero_add] at hb
  exact (by decide : (0 : ZMod 101) ≠ 62) hb

theorem value_derivative_nonzero {T : ZMod 101} (h : p T = 0) :
    pDerivative T ≠ 0 := by
  intro hder
  have hb := critical_values_squarefree_bezout T
  rw [h, hder, mul_zero, mul_zero, zero_add] at hb
  exact (by decide : (0 : ZMod 101) ≠ 17) hb

theorem affine_f_smooth (x y : ZMod 101) :
    f x y ≠ 0 ∨ fX x y ≠ 0 ∨ fY x y ≠ 0 := by
  by_contra h
  push_neg at h
  rcases h with ⟨hf, hfx, hfy⟩
  have hx := f_fx_membership x y
  have hy := f_fy_membership x y
  simp only [hf, hfx, hfy, mul_zero, add_zero] at hx hy
  have hb := f_smooth_bezout y
  rw [hx, hy, mul_zero, mul_zero, zero_add] at hb
  exact (by decide : (0 : ZMod 101) ≠ 67) hb

theorem p_zero : p (0 : ZMod 101) = 94 := by
  norm_num [p]

theorem infinity_gradients_no_common_zero (x : ZMod 101) :
    infinityX x ≠ 0 ∨ infinityY x ≠ 0 := by
  by_contra h
  push_neg at h
  have hb := infinity_gradients_bezout x
  rw [h.1, h.2, mul_zero, mul_zero, zero_add] at hb
  exact (by decide : (0 : ZMod 101) ≠ 94) hb


/-- The three homogeneous gradient coordinates on Z=0, Y=1. -/
def infinityGradientX (x T : ZMod 101) : ZMod 101 := -T * (4 * x ^ 3 + 3 * x ^ 2)
def infinityGradientY (x T : ZMod 101) : ZMod 101 := 4 - T * (x ^ 3 + 4)
def infinityGradientZ (x T : ZMod 101) : ZMod 101 := -2 * x - T

theorem infinity_no_singular (x T : ZMod 101) :
    infinityGradientX x T ≠ 0 ∨ infinityGradientY x T ≠ 0 ∨
      infinityGradientZ x T ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨hX, hY, hZ⟩ := h
  have hT : T = -2 * x := (sub_eq_zero.mp hZ).symm
  have hX' : infinityX x = 0 := by
    rw [hT] at hX
    convert hX using 1 <;> dsimp [infinityX, infinityGradientX] <;> ring_nf <;> norm_num
  have hY' : infinityY x = 0 := by
    rw [hT] at hY
    convert hY using 1 <;> dsimp [infinityY, infinityGradientY] <;> ring_nf <;> norm_num
  have hb := infinity_gradients_bezout x
  rw [hX', hY', mul_zero, mul_zero, zero_add] at hb
  exact (by decide : (0 : ZMod 101) ≠ 94) hb

/-- The missing projective chart Y=Z=0. -/
theorem infinity_Y_zero_gradient_nonzero {X T : ZMod 101} (hX : X ≠ 0) (hT : T ≠ 0) :
    -(4 : ZMod 101) * T * X ^ 3 ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by decide) hT) (pow_ne_zero _ hX)

def fInfinityX (X Y : ZMod 101) : ZMod 101 := 4 * X ^ 3 + 3 * X ^ 2 * Y
def fInfinityZ (Y : ZMod 101) : ZMod 101 := Y ^ 3

/-- At infinity the limiting quartic has a nonzero partial at every point. -/
theorem f_infinity_smooth {X Y : ZMod 101} (hpoint : X ≠ 0 ∨ Y ≠ 0) :
    fInfinityX X Y ≠ 0 ∨ fInfinityZ Y ≠ 0 := by
  by_cases hY : Y = 0
  · have hX : X ≠ 0 := hpoint.resolve_right (fun h => h hY)
    left
    simpa [fInfinityX, hY] using mul_ne_zero (by decide : (4 : ZMod 101) ≠ 0) (pow_ne_zero 3 hX)
  · right
    exact pow_ne_zero 3 hY

/-- The branch form has no root at the point b=0 of the conic parameter. -/
def homogeneousOctavic (a b : ZMod 101) : ZMod 101 :=
    a ^ 8 + a ^ 7 * b + a ^ 4 * b ^ 4 + 3 * a ^ 3 * b ^ 5 +
      3 * a * b ^ 7 + b ^ 8

theorem branch_no_root_at_infinity {a : ZMod 101} (ha : a ≠ 0) :
    homogeneousOctavic a 0 ≠ 0 := by
  simpa [homogeneousOctavic] using pow_ne_zero 8 ha

theorem branch_chart_restriction (y : ZMod 101) : homogeneousOctavic y 1 = octavic y := by
  dsimp [homogeneousOctavic, octavic]
  ring_nf <;> norm_num


def octavicPolynomial : Polynomial (ZMod 101) :=
  Polynomial.C (1 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (1 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (1 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (3 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (3 : ZMod 101) * Polynomial.X ^ 1 +
    Polynomial.C (1 : ZMod 101)

private def octavicPolynomialDerivative : Polynomial (ZMod 101) :=
  Polynomial.C (8 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (7 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (4 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (9 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (3 : ZMod 101)

private def octavicPolynomialU : Polynomial (ZMod 101) :=
  Polynomial.C (55 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (37 : ZMod 101) * Polynomial.X ^ 5 +
    Polynomial.C (61 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (1 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (2 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (83 : ZMod 101) * Polynomial.X ^ 1 +
    Polynomial.C (58 : ZMod 101)

private def octavicPolynomialV : Polynomial (ZMod 101) :=
  Polynomial.C (31 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (75 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (61 : ZMod 101) * Polynomial.X ^ 5 +
    Polynomial.C (2 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (26 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (71 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (49 : ZMod 101) * Polynomial.X ^ 1 +
    Polynomial.C (27 : ZMod 101)

@[simp] theorem octavicPolynomial_eval (z : ZMod 101) : octavicPolynomial.eval z = octavic z := by
  simp [octavicPolynomial, octavic]

private def octavicPolynomialDerivativeCarry : Polynomial (ZMod 101) :=
  0

private theorem octavicPolynomial_derivative :
    octavicPolynomial.derivative = octavicPolynomialDerivative := by
  have h : octavicPolynomial.derivative = octavicPolynomialDerivative + Polynomial.C (101 : ZMod 101) * octavicPolynomialDerivativeCarry := by
    dsimp [octavicPolynomial, octavicPolynomialDerivative, octavicPolynomialDerivativeCarry]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X_pow, zero_mul, zero_add]
    simp only [Polynomial.C_ofNat, Polynomial.C_eq_natCast, Polynomial.C_0, Polynomial.C_1, Polynomial.C_neg]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, Polynomial.C_0, zero_mul, add_zero] using h

private def octavicPolynomialBezoutCarry : Polynomial (ZMod 101) :=
  Polynomial.C (3 : ZMod 101) * Polynomial.X ^ 14 +
    Polynomial.C (9 : ZMod 101) * Polynomial.X ^ 13 +
    Polynomial.C (11 : ZMod 101) * Polynomial.X ^ 12 +
    Polynomial.C (5 : ZMod 101) * Polynomial.X ^ 11 +
    Polynomial.C (4 : ZMod 101) * Polynomial.X ^ 10 +
    Polynomial.C (16 : ZMod 101) * Polynomial.X ^ 9 +
    Polynomial.C (21 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (16 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (7 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (10 : ZMod 101) * Polynomial.X ^ 5 +
    Polynomial.C (12 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (8 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (7 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (4 : ZMod 101) * Polynomial.X +
    Polynomial.C (1 : ZMod 101)

private theorem octavicPolynomial_bezout :
    octavicPolynomialU * octavicPolynomial + octavicPolynomialV * octavicPolynomialDerivative = Polynomial.C (38 : ZMod 101) := by
  have h : octavicPolynomialU * octavicPolynomial + octavicPolynomialV * octavicPolynomialDerivative =
      Polynomial.C (38 : ZMod 101) + Polynomial.C (101 : ZMod 101) * octavicPolynomialBezoutCarry := by
    dsimp [octavicPolynomialU, octavicPolynomialV, octavicPolynomial, octavicPolynomialDerivative, octavicPolynomialBezoutCarry]
    simp only [Polynomial.C_ofNat, Polynomial.C_eq_natCast, Polynomial.C_0, Polynomial.C_1, Polynomial.C_neg]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, Polynomial.C_0, zero_mul, add_zero] using h

theorem octavicPolynomial_separable : octavicPolynomial.Separable := by
  rw [Polynomial.separable_def']
  refine ⟨Polynomial.C ((38 : ZMod 101)⁻¹) * octavicPolynomialU,
    Polynomial.C ((38 : ZMod 101)⁻¹) * octavicPolynomialV, ?_⟩
  rw [octavicPolynomial_derivative]
  calc
    _ = Polynomial.C ((38 : ZMod 101)⁻¹) *
        (octavicPolynomialU * octavicPolynomial + octavicPolynomialV * octavicPolynomialDerivative) := by ring
    _ = Polynomial.C ((38 : ZMod 101)⁻¹) * Polynomial.C (38 : ZMod 101) := by rw [octavicPolynomial_bezout]
    _ = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ (by decide : (38 : ZMod 101) ≠ 0), Polynomial.C_1]

theorem octavicPolynomial_natDegree : octavicPolynomial.natDegree = 8 := by
  unfold octavicPolynomial
  compute_degree!

def rPolynomial : Polynomial (ZMod 101) :=
  Polynomial.C (74 : ZMod 101) * Polynomial.X ^ 13 +
    Polynomial.C (14 : ZMod 101) * Polynomial.X ^ 12 +
    Polynomial.C (15 : ZMod 101) * Polynomial.X ^ 11 +
    Polynomial.C (71 : ZMod 101) * Polynomial.X ^ 10 +
    Polynomial.C (92 : ZMod 101) * Polynomial.X ^ 9 +
    Polynomial.C (45 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (55 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (7 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (13 : ZMod 101) * Polynomial.X ^ 5 +
    Polynomial.C (51 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (37 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (46 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (13 : ZMod 101) * Polynomial.X ^ 1

private def rPolynomialDerivative : Polynomial (ZMod 101) :=
  Polynomial.C (53 : ZMod 101) * Polynomial.X ^ 12 +
    Polynomial.C (67 : ZMod 101) * Polynomial.X ^ 11 +
    Polynomial.C (64 : ZMod 101) * Polynomial.X ^ 10 +
    Polynomial.C (3 : ZMod 101) * Polynomial.X ^ 9 +
    Polynomial.C (20 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (57 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (82 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (42 : ZMod 101) * Polynomial.X ^ 5 +
    Polynomial.C (65 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (2 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (10 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (92 : ZMod 101) * Polynomial.X ^ 1 +
    Polynomial.C (13 : ZMod 101)

private def rPolynomialU : Polynomial (ZMod 101) :=
  Polynomial.C (96 : ZMod 101) * Polynomial.X ^ 11 +
    Polynomial.C (19 : ZMod 101) * Polynomial.X ^ 10 +
    Polynomial.C (39 : ZMod 101) * Polynomial.X ^ 9 +
    Polynomial.C (71 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (28 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (43 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (64 : ZMod 101) * Polynomial.X ^ 5 +
    Polynomial.C (73 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (72 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (36 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (26 : ZMod 101) * Polynomial.X ^ 1 +
    Polynomial.C (41 : ZMod 101)

private def rPolynomialV : Polynomial (ZMod 101) :=
  Polynomial.C (47 : ZMod 101) * Polynomial.X ^ 12 +
    Polynomial.C (24 : ZMod 101) * Polynomial.X ^ 11 +
    Polynomial.C (74 : ZMod 101) * Polynomial.X ^ 10 +
    Polynomial.C (3 : ZMod 101) * Polynomial.X ^ 9 +
    Polynomial.C (6 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (29 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (94 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (90 : ZMod 101) * Polynomial.X ^ 5 +
    Polynomial.C (82 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (99 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (56 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (89 : ZMod 101) * Polynomial.X ^ 1 +
    Polynomial.C (98 : ZMod 101)

@[simp] theorem rPolynomial_eval (z : ZMod 101) : rPolynomial.eval z = r z := by
  simp [rPolynomial, r]

private def rPolynomialDerivativeCarry : Polynomial (ZMod 101) :=
  Polynomial.C (9 : ZMod 101) * Polynomial.X ^ 12 +
    Polynomial.C (1 : ZMod 101) * Polynomial.X ^ 11 +
    Polynomial.C (1 : ZMod 101) * Polynomial.X ^ 10 +
    Polynomial.C (7 : ZMod 101) * Polynomial.X ^ 9 +
    Polynomial.C (8 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (3 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (3 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (2 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (1 : ZMod 101) * Polynomial.X ^ 2

private theorem rPolynomial_derivative :
    rPolynomial.derivative = rPolynomialDerivative := by
  have h : rPolynomial.derivative = rPolynomialDerivative + Polynomial.C (101 : ZMod 101) * rPolynomialDerivativeCarry := by
    dsimp [rPolynomial, rPolynomialDerivative, rPolynomialDerivativeCarry]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X_pow, zero_mul, zero_add]
    simp only [Polynomial.C_ofNat, Polynomial.C_eq_natCast, Polynomial.C_0, Polynomial.C_1, Polynomial.C_neg]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, Polynomial.C_0, zero_mul, add_zero] using h

private def rPolynomialBezoutCarry : Polynomial (ZMod 101) :=
  Polynomial.C (95 : ZMod 101) * Polynomial.X ^ 24 +
    Polynomial.C (71 : ZMod 101) * Polynomial.X ^ 23 +
    Polynomial.C (130 : ZMod 101) * Polynomial.X ^ 22 +
    Polynomial.C (195 : ZMod 101) * Polynomial.X ^ 21 +
    Polynomial.C (199 : ZMod 101) * Polynomial.X ^ 20 +
    Polynomial.C (188 : ZMod 101) * Polynomial.X ^ 19 +
    Polynomial.C (342 : ZMod 101) * Polynomial.X ^ 18 +
    Polynomial.C (397 : ZMod 101) * Polynomial.X ^ 17 +
    Polynomial.C (461 : ZMod 101) * Polynomial.X ^ 16 +
    Polynomial.C (461 : ZMod 101) * Polynomial.X ^ 15 +
    Polynomial.C (477 : ZMod 101) * Polynomial.X ^ 14 +
    Polynomial.C (584 : ZMod 101) * Polynomial.X ^ 13 +
    Polynomial.C (589 : ZMod 101) * Polynomial.X ^ 12 +
    Polynomial.C (590 : ZMod 101) * Polynomial.X ^ 11 +
    Polynomial.C (500 : ZMod 101) * Polynomial.X ^ 10 +
    Polynomial.C (388 : ZMod 101) * Polynomial.X ^ 9 +
    Polynomial.C (375 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (441 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (349 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (269 : ZMod 101) * Polynomial.X ^ 5 +
    Polynomial.C (227 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (106 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (120 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (106 : ZMod 101) * Polynomial.X +
    Polynomial.C (12 : ZMod 101)

private theorem rPolynomial_bezout :
    rPolynomialU * rPolynomial + rPolynomialV * rPolynomialDerivative = Polynomial.C (62 : ZMod 101) := by
  have h : rPolynomialU * rPolynomial + rPolynomialV * rPolynomialDerivative =
      Polynomial.C (62 : ZMod 101) + Polynomial.C (101 : ZMod 101) * rPolynomialBezoutCarry := by
    dsimp [rPolynomialU, rPolynomialV, rPolynomial, rPolynomialDerivative, rPolynomialBezoutCarry]
    simp only [Polynomial.C_ofNat, Polynomial.C_eq_natCast, Polynomial.C_0, Polynomial.C_1, Polynomial.C_neg]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, Polynomial.C_0, zero_mul, add_zero] using h

theorem rPolynomial_separable : rPolynomial.Separable := by
  rw [Polynomial.separable_def']
  refine ⟨Polynomial.C ((62 : ZMod 101)⁻¹) * rPolynomialU,
    Polynomial.C ((62 : ZMod 101)⁻¹) * rPolynomialV, ?_⟩
  rw [rPolynomial_derivative]
  calc
    _ = Polynomial.C ((62 : ZMod 101)⁻¹) *
        (rPolynomialU * rPolynomial + rPolynomialV * rPolynomialDerivative) := by ring
    _ = Polynomial.C ((62 : ZMod 101)⁻¹) * Polynomial.C (62 : ZMod 101) := by rw [rPolynomial_bezout]
    _ = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ (by decide : (62 : ZMod 101) ≠ 0), Polynomial.C_1]

theorem rPolynomial_natDegree : rPolynomial.natDegree = 13 := by
  unfold rPolynomial
  compute_degree!

def pPolynomial : Polynomial (ZMod 101) :=
  Polynomial.C (68 : ZMod 101) * Polynomial.X ^ 13 +
    Polynomial.C (12 : ZMod 101) * Polynomial.X ^ 12 +
    Polynomial.C (68 : ZMod 101) * Polynomial.X ^ 11 +
    Polynomial.C (10 : ZMod 101) * Polynomial.X ^ 10 +
    Polynomial.C (47 : ZMod 101) * Polynomial.X ^ 9 +
    Polynomial.C (78 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (38 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (8 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (3 : ZMod 101) * Polynomial.X ^ 5 +
    Polynomial.C (32 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (32 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (1 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (91 : ZMod 101) * Polynomial.X ^ 1 +
    Polynomial.C (94 : ZMod 101)

private def pPolynomialDerivative : Polynomial (ZMod 101) :=
  Polynomial.C (76 : ZMod 101) * Polynomial.X ^ 12 +
    Polynomial.C (43 : ZMod 101) * Polynomial.X ^ 11 +
    Polynomial.C (41 : ZMod 101) * Polynomial.X ^ 10 +
    Polynomial.C (100 : ZMod 101) * Polynomial.X ^ 9 +
    Polynomial.C (19 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (18 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (64 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (48 : ZMod 101) * Polynomial.X ^ 5 +
    Polynomial.C (15 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (27 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (96 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (2 : ZMod 101) * Polynomial.X ^ 1 +
    Polynomial.C (91 : ZMod 101)

private def pPolynomialU : Polynomial (ZMod 101) :=
  Polynomial.C (5 : ZMod 101) * Polynomial.X ^ 11 +
    Polynomial.C (27 : ZMod 101) * Polynomial.X ^ 10 +
    Polynomial.C (16 : ZMod 101) * Polynomial.X ^ 9 +
    Polynomial.C (19 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (90 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (43 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (47 : ZMod 101) * Polynomial.X ^ 5 +
    Polynomial.C (52 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (47 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (69 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (83 : ZMod 101) * Polynomial.X ^ 1 +
    Polynomial.C (48 : ZMod 101)

private def pPolynomialV : Polynomial (ZMod 101) :=
  Polynomial.C (54 : ZMod 101) * Polynomial.X ^ 12 +
    Polynomial.C (96 : ZMod 101) * Polynomial.X ^ 11 +
    Polynomial.C (45 : ZMod 101) * Polynomial.X ^ 10 +
    Polynomial.C (16 : ZMod 101) * Polynomial.X ^ 9 +
    Polynomial.C (36 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (99 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (80 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (51 : ZMod 101) * Polynomial.X ^ 5 +
    Polynomial.C (71 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (34 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (99 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (4 : ZMod 101) * Polynomial.X ^ 1 +
    Polynomial.C (96 : ZMod 101)

@[simp] theorem pPolynomial_eval (z : ZMod 101) : pPolynomial.eval z = p z := by
  simp [pPolynomial, p]

private def pPolynomialDerivativeCarry : Polynomial (ZMod 101) :=
  Polynomial.C (8 : ZMod 101) * Polynomial.X ^ 12 +
    Polynomial.C (1 : ZMod 101) * Polynomial.X ^ 11 +
    Polynomial.C (7 : ZMod 101) * Polynomial.X ^ 10 +
    Polynomial.C (4 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (6 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (2 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (1 : ZMod 101) * Polynomial.X ^ 3

private theorem pPolynomial_derivative :
    pPolynomial.derivative = pPolynomialDerivative := by
  have h : pPolynomial.derivative = pPolynomialDerivative + Polynomial.C (101 : ZMod 101) * pPolynomialDerivativeCarry := by
    dsimp [pPolynomial, pPolynomialDerivative, pPolynomialDerivativeCarry]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X_pow, zero_mul, zero_add]
    simp only [Polynomial.C_ofNat, Polynomial.C_eq_natCast, Polynomial.C_0, Polynomial.C_1, Polynomial.C_neg]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, Polynomial.C_0, zero_mul, add_zero] using h

private def pPolynomialBezoutCarry : Polynomial (ZMod 101) :=
  Polynomial.C (44 : ZMod 101) * Polynomial.X ^ 24 +
    Polynomial.C (114 : ZMod 101) * Polynomial.X ^ 23 +
    Polynomial.C (114 : ZMod 101) * Polynomial.X ^ 22 +
    Polynomial.C (157 : ZMod 101) * Polynomial.X ^ 21 +
    Polynomial.C (236 : ZMod 101) * Polynomial.X ^ 20 +
    Polynomial.C (239 : ZMod 101) * Polynomial.X ^ 19 +
    Polynomial.C (322 : ZMod 101) * Polynomial.X ^ 18 +
    Polynomial.C (356 : ZMod 101) * Polynomial.X ^ 17 +
    Polynomial.C (436 : ZMod 101) * Polynomial.X ^ 16 +
    Polynomial.C (433 : ZMod 101) * Polynomial.X ^ 15 +
    Polynomial.C (517 : ZMod 101) * Polynomial.X ^ 14 +
    Polynomial.C (531 : ZMod 101) * Polynomial.X ^ 13 +
    Polynomial.C (541 : ZMod 101) * Polynomial.X ^ 12 +
    Polynomial.C (554 : ZMod 101) * Polynomial.X ^ 11 +
    Polynomial.C (452 : ZMod 101) * Polynomial.X ^ 10 +
    Polynomial.C (486 : ZMod 101) * Polynomial.X ^ 9 +
    Polynomial.C (438 : ZMod 101) * Polynomial.X ^ 8 +
    Polynomial.C (411 : ZMod 101) * Polynomial.X ^ 7 +
    Polynomial.C (353 : ZMod 101) * Polynomial.X ^ 6 +
    Polynomial.C (293 : ZMod 101) * Polynomial.X ^ 5 +
    Polynomial.C (307 : ZMod 101) * Polynomial.X ^ 4 +
    Polynomial.C (184 : ZMod 101) * Polynomial.X ^ 3 +
    Polynomial.C (320 : ZMod 101) * Polynomial.X ^ 2 +
    Polynomial.C (126 : ZMod 101) * Polynomial.X +
    Polynomial.C (131 : ZMod 101)

private theorem pPolynomial_bezout :
    pPolynomialU * pPolynomial + pPolynomialV * pPolynomialDerivative = Polynomial.C (17 : ZMod 101) := by
  have h : pPolynomialU * pPolynomial + pPolynomialV * pPolynomialDerivative =
      Polynomial.C (17 : ZMod 101) + Polynomial.C (101 : ZMod 101) * pPolynomialBezoutCarry := by
    dsimp [pPolynomialU, pPolynomialV, pPolynomial, pPolynomialDerivative, pPolynomialBezoutCarry]
    simp only [Polynomial.C_ofNat, Polynomial.C_eq_natCast, Polynomial.C_0, Polynomial.C_1, Polynomial.C_neg]
    ring
  simpa only [show (101 : ZMod 101) = 0 from rfl, Polynomial.C_0, zero_mul, add_zero] using h

theorem pPolynomial_separable : pPolynomial.Separable := by
  rw [Polynomial.separable_def']
  refine ⟨Polynomial.C ((17 : ZMod 101)⁻¹) * pPolynomialU,
    Polynomial.C ((17 : ZMod 101)⁻¹) * pPolynomialV, ?_⟩
  rw [pPolynomial_derivative]
  calc
    _ = Polynomial.C ((17 : ZMod 101)⁻¹) *
        (pPolynomialU * pPolynomial + pPolynomialV * pPolynomialDerivative) := by ring
    _ = Polynomial.C ((17 : ZMod 101)⁻¹) * Polynomial.C (17 : ZMod 101) := by rw [pPolynomial_bezout]
    _ = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ (by decide : (17 : ZMod 101) ≠ 0), Polynomial.C_1]

theorem pPolynomial_natDegree : pPolynomial.natDegree = 13 := by
  unfold pPolynomial
  compute_degree!

end ArithCoh.Parshin.PrymDoubleConic.Mod101
