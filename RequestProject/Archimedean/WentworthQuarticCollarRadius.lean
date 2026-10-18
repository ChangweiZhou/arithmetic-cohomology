module

public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Explicit shrinking Wentworth collars with a UNIFORM H² tail budget

If δ=b-a→0, the original Dirichlet radial trace energy controls
the squared unwanted signed-Fourier tail at an intermediate circle
s>a by a constant times s-a. The weighted H² three-circle bound
multiplies this by (b-s)^(-4). To avoid a false blow-up one must
choose the intermediate distance s-a=O(δ^4), NOT O(δ).

The concrete choice
   r=a+δ^4/2,   s=a+δ^4,   0<δ≤1/2
satisfies a<r<s<b, b-s≥δ/2, and
   δ^4/(b-s)^4 ≤ 16.

Consequently the squared second-derivative multiplier contributes
at most 256 times the original (nonnegative) energy constant.
This is genuine elementary numerical geometry, not an assumed
uniform elliptic estimate.

Source-only candidate; no Lean/lake compilation or audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

/-- A quartic smaller annular width still leaves at least half the
full collar width when 0<δ≤1/2. -/
theorem quartic_radius_half_gap
    (δ : ℝ) (hδ : 0 < δ) (hHalf : δ ≤ 1 / 2) :
    δ / 2 ≤ δ - δ ^ 4 := by
  have hδ3 : δ ^ 3 ≤ (1 / 2 : ℝ) := by
    have hp := pow_le_pow_left₀ hδ.le hHalf 3
    nlinarith
  have hProd := mul_le_mul_of_nonneg_right hδ3 hδ.le
  nlinarith

/-- Uniform ratio bound for the precise fourth-power shrinking
radius scale: the would-be H² blow-up is canceled by the small
tail coming from the original Dirichlet radial energy estimate. -/
theorem quartic_radius_ratio_le_sixteen
    (δ : ℝ) (hδ : 0 < δ) (hHalf : δ ≤ 1 / 2) :
    δ ^ 4 / (δ - δ ^ 4) ^ 4 ≤ 16 := by
  have hh := quartic_radius_half_gap δ hδ hHalf
  have hy : 0 < δ - δ ^ 4 :=
    lt_of_lt_of_le (by positivity : 0 < δ / 2) hh
  have hPow :
      (δ / 2) ^ 4 ≤ (δ - δ ^ 4) ^ 4 :=
    pow_le_pow_left₀ (by positivity : 0 ≤ δ / 2) hh 4
  have hBound : δ ^ 4 ≤ 16 * (δ - δ ^ 4) ^ 4 := by
    calc
      δ ^ 4 = 16 * (δ / 2) ^ 4 := by ring
      _ ≤ 16 * (δ - δ ^ 4) ^ 4 :=
        mul_le_mul_of_nonneg_left hPow (by norm_num)
  exact (div_le_iff₀ (pow_pos hy 4)).mpr (by simpa only [mul_comm] using hBound)

/-- The geometric radii r,s are strictly nested between the
constrained disk a and target boundary b. No arbitrary hand-picked
cutoff order is required downstream. -/
theorem quartic_collars_nested
    (a b : ℝ) (hab : a < b) (hHalf : b - a ≤ 1 / 2) :
    a < a + (b - a) ^ 4 / 2 ∧
    a + (b - a) ^ 4 / 2 < a + (b - a) ^ 4 ∧
    a + (b - a) ^ 4 < b := by
  let δ : ℝ := b - a
  have hδ : 0 < δ := sub_pos.mpr hab
  have hδ4 : 0 < δ ^ 4 := pow_pos hδ 4
  have hGap := quartic_radius_half_gap δ hδ hHalf
  dsimp only [δ] at *
  constructor
  · linarith
  constructor
  · linarith
  · linarith

/-- The exact TWO-derivative multiplier (4/(b-s)²)² times
the first-order annular squared trace tail remains bounded
uniformly if s-a=(b-a)^4. The scalar K can be any nonnegative
fixed original geometric energy constant. -/
theorem quartic_collars_second_derivative_tail_le
    (a b K : ℝ) (hab : a < b)
    (hHalf : b - a ≤ 1 / 2) (hK : 0 ≤ K) :
    (4 / (b - (a + (b - a) ^ 4)) ^ 2) ^ 2 *
      ((a + (b - a) ^ 4 - a) * K) ≤ 256 * K := by
  let δ : ℝ := b - a
  have hδ : 0 < δ := sub_pos.mpr hab
  have hRatio := quartic_radius_ratio_le_sixteen δ hδ hHalf
  have hGap : b - (a + δ ^ 4) = δ - δ ^ 4 := by
    dsimp [δ]
    ring
  have hTail : a + δ ^ 4 - a = δ ^ 4 := add_sub_cancel_left a (δ ^ 4)
  change (4 / (b - (a + δ ^ 4)) ^ 2) ^ 2 *
    ((a + δ ^ 4 - a) * K) ≤ 256 * K
  rw [hGap, hTail]
  calc
    (4 / (δ - δ ^ 4) ^ 2) ^ 2 * (δ ^ 4 * K) =
        (16 * (δ ^ 4 / (δ - δ ^ 4) ^ 4)) * K := by rw [div_pow, ← pow_mul]; ring
    _ ≤ (16 * 16) * K :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRatio (by norm_num))
        hK
    _ = 256 * K := by ring

end ArithCoh.Archimedean.WentworthCollar
end
