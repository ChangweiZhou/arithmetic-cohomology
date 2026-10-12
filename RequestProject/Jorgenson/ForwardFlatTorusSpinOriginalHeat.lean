module

public import RequestProject.Jorgenson.ForwardFlatTorusSpinOriginalHolonomy
public import RequestProject.Jorgenson.ForwardFiniteLatticeGaussian
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Original elliptic half-spin heat series: honest convergence and growth

For the three nontrivial geometric elliptic spin characters, the
half-frequency Fourier modes now satisfy the original character
holonomies, and the original Laplace differential expression has
already been applied to them.

This module constructs their *actual* full two-dimensional heat
series. It proves absolute summability at every positive heat time
by coercivity against Mathlib's existing translated Gaussian lattice
sum, without inserting a free spectral-trace number.

It also supplies a quantitative small-time O(1/t) bound in terms
of the existing uniform shifted Gaussian upper bound, a required
spectral input to the twisted Mellin determinant.

This does not construct a global plumbed spin operator or compute
a Quillen determinant. No Lean compilation/CI or new branch.
-/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

def spinHalfIndexEigenvalue (a b : ℝ) (ε δ : Bool)
    (k : Fin 2 → ℤ) : ℝ :=
  spinHalfEigenvalue a b ε δ (k 0) (k 1)

def spinHalfFourierHeat (a b : ℝ) (ε δ : Bool) (t : ℝ) : ℝ :=
  ∑' k : Fin 2 → ℤ,
    Real.exp (-t * spinHalfIndexEigenvalue a b ε δ k)

/-- The translated lattice is the EXACT character half-shift
appearing in the genuine original Fourier eigenvalues. -/
def spinHalfGaussianShift (ε δ : Bool) : Fin 2 → ℝ :=
  ![halfTwist ε, halfTwist δ]

theorem spinHalfFourierHeat_summable (a b t : ℝ)
    (hb : b ≠ 0) (ht : 0 < t) (ε δ : Bool) :
    Summable (fun k : Fin 2 → ℤ =>
      Real.exp (-t * spinHalfIndexEigenvalue a b ε δ k)) := by
  let c := flatTorusCoercivity a b
  have hc : 0 < c := flatTorusCoercivity_pos a b
  have htime : 0 < t * c / Real.pi :=
    div_pos (mul_pos ht hc) Real.pi_pos
  have hgauss := finiteLatticeGaussian_summable 2
    (spinHalfGaussianShift ε δ) (t*c/Real.pi) htime
  apply Summable.of_nonneg_of_le
    (fun k => (Real.exp_pos _).le)
    (fun k => ?_) hgauss
  unfold spinHalfIndexEigenvalue spinHalfEigenvalue
  have hq := flatTorusEigenvalue_coercive a b
    (spinHalfFrequencyX ε (k 0))
    (spinHalfFrequencyY δ (k 1)) hb
  unfold finiteLatticeGaussian
  have heq :
      -Real.pi *
        (∑ i : Fin 2, ((k i : ℝ) + spinHalfGaussianShift ε δ i) ^ 2) *
           (t * c / Real.pi) =
        -t * (c *
          ((spinHalfFrequencyX ε (k 0))^2 +
           (spinHalfFrequencyY δ (k 1))^2)) := by
    simp only [Fin.sum_univ_two]
    dsimp [spinHalfGaussianShift,spinHalfFrequencyX,spinHalfFrequencyY]
    field_simp [Real.pi_ne_zero]
    ring
  rw [heq]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hq (neg_nonpos.mpr ht.le))

/-- The actual twisted heat trace is nonnegative. -/
theorem spinHalfFourierHeat_nonneg (a b t : ℝ)
    (ε δ : Bool) :
    0 ≤ spinHalfFourierHeat a b ε δ t :=
  tsum_nonneg (fun _ => (Real.exp_pos _).le)

/-- A quantitative original spin heat bound for all t>0:
unlike the untwisted square case this remains uniform in
the two half-characteristics, including the three nontrivial ones. -/
theorem spinHalfFourierHeat_upper_bound (a b t : ℝ)
    (hb : b ≠ 0) (ht : 0 < t) (ε δ : Bool) :
    spinHalfFourierHeat a b ε δ t ≤
      (2 / (1 - Real.exp (-t * flatTorusCoercivity a b))) ^ 2 := by
  let c := flatTorusCoercivity a b
  have hc : 0 < c := flatTorusCoercivity_pos a b
  have hs : 0 < t*c/Real.pi :=
    div_pos (mul_pos ht hc) Real.pi_pos
  have hcomp :
      spinHalfFourierHeat a b ε δ t ≤
      ∑' k : Fin 2 → ℤ,
        finiteLatticeGaussian 2 (spinHalfGaussianShift ε δ)
          (t*c/Real.pi) k := by
    apply (spinHalfFourierHeat_summable a b t hb ht ε δ).tsum_le_tsum
      (fun k => ?_) (finiteLatticeGaussian_summable 2 _ _ hs)
    unfold spinHalfIndexEigenvalue spinHalfEigenvalue
    have hq := flatTorusEigenvalue_coercive a b
      (spinHalfFrequencyX ε (k 0))
      (spinHalfFrequencyY δ (k 1)) hb
    unfold finiteLatticeGaussian
    have heq :
        -Real.pi *
          (∑ i : Fin 2, ((k i : ℝ) + spinHalfGaussianShift ε δ i) ^ 2) *
           (t*c/Real.pi) =
         -t * (c * ((spinHalfFrequencyX ε (k 0))^2 +
                     (spinHalfFrequencyY δ (k 1))^2)) := by
      simp only [Fin.sum_univ_two]
      dsimp [spinHalfGaussianShift,spinHalfFrequencyX,spinHalfFrequencyY]
      field_simp [Real.pi_ne_zero]
      ring
    rw [heq]
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hq (neg_nonpos.mpr ht.le))
  have hbound := finiteLatticeGaussian_tsum_uniform 2
    (spinHalfGaussianShift ε δ) (t*c/Real.pi) hs
  have heq : -Real.pi * (t*c/Real.pi) = -t*c := by
    field_simp [Real.pi_ne_zero]
  calc
    spinHalfFourierHeat a b ε δ t ≤ _ := hcomp
    _ ≤ (2 / (1 - Real.exp (-Real.pi * (t*c/Real.pi)))) ^ 2 := hbound
    _ = _ := by
      rw [heq]
      rfl


/-- Nontrivial spin sectors have an actual positive heat-mass gap.
For t>=1, the trace is bounded by the t=1 trace times
exp(-(t-1)*coercivity/4), giving the correct large-time
exponential decay necessary for the twisted Mellin integral. -/
theorem spinHalfFourierHeat_largeTime
    (a b t : ℝ) (hb : b ≠ 0) (ht : 1 ≤ t)
    (ε δ : Bool) (htwist : ε = true ∨ δ = true) :
    spinHalfFourierHeat a b ε δ t ≤
      Real.exp (-(t-1)*(flatTorusCoercivity a b/4)) *
        spinHalfFourierHeat a b ε δ 1 := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hsum := spinHalfFourierHeat_summable a b t hb htpos ε δ
  have hsum1 := spinHalfFourierHeat_summable a b 1 hb
    (by norm_num) ε δ
  have hpoint (k : Fin 2 → ℤ) :
      Real.exp (-t*spinHalfIndexEigenvalue a b ε δ k) ≤
        Real.exp (-(t-1)*(flatTorusCoercivity a b/4)) *
        Real.exp (-spinHalfIndexEigenvalue a b ε δ k) := by
    have hg := spinHalfEigenvalue_nontrivial_gap a b hb
      ε δ htwist (k 0) (k 1)
    have hλ :
        flatTorusCoercivity a b / 4 ≤
          spinHalfIndexEigenvalue a b ε δ k := hg.2
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hproduct := mul_le_mul_of_nonpos_left hλ
      (neg_nonpos.mpr (sub_nonneg.mpr ht))
    dsimp [spinHalfIndexEigenvalue] at *
    nlinarith [hproduct]
  unfold spinHalfFourierHeat
  calc
    _ ≤ ∑' k : Fin 2 → ℤ,
        Real.exp (-(t-1)*(flatTorusCoercivity a b/4)) *
          Real.exp (-spinHalfIndexEigenvalue a b ε δ k) :=
      hsum.tsum_le_tsum hpoint
        (hsum1.mul_left _)
    _ = _ := by rw [tsum_mul_left]

end ArithCoh.Jorgenson.ForwardFlatTorus
