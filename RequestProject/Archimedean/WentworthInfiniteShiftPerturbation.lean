module

public import RequestProject.Archimedean.WentworthPerturbedGraph
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# A concrete small perturbation mixing UNBOUNDEDLY MANY Fourier frequencies

A theorem about all bounded K with ‖K‖<1 is only useful if one can
actually produce a K with infinitely many off-diagonal couplings.
Here we construct a one-step shift of all strictly positive real
Fourier coefficients, preserving n=0 exactly.

The shift S is a genuine continuous linear operator on Mathlib lp²,
with ‖S‖≤1 proven from the infinite tail square-sum estimate.
Then K = (1/2) S has norm ≤1/2 <1. Consequently the previously
proved general Banach Neumann inverse and unbounded graph theorem
apply without assuming any inverse or summability.

This example mixes infinitely many frequencies and preserves the
zero mode, but is not claimed to be the self-adjoint geometric
Dirichlet-to-Neumann operator of a punctured compact surface.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthShiftMixing

open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthPerturbedGraph

/-- Shift high modes n+1 into positive mode n; preserve zero mode. -/
def shiftedRaw (f : H) (n : ℕ) : ℝ :=
  if n = 0 then 0 else f (n + 1)

theorem shiftedRaw_sq_le (f : H) (n : ℕ) :
    (shiftedRaw f n)^2 ≤ (f (n+1))^2 := by
  by_cases hn : n = 0
  · subst n
    simpa [shiftedRaw] using sq_nonneg (f 1)
  · simp [shiftedRaw, hn]

/-- Actual square-summability of the infinitely supported shift. -/
theorem shiftedRaw_squareSummable (f : H) :
    SquareSummable (shiftedRaw f) := by
  have ht : Summable (fun n : ℕ => (f (n + 1))^2) :=
    (summable_nat_add_iff 1).mpr (hilbert_squareSummable f)
  exact Summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (shiftedRaw_sq_le f) ht

def shiftedHilbert (f : H) : H :=
  ⟨shiftedRaw f,
    (memℓp_two_iff_squareSummable _).2 (shiftedRaw_squareSummable f)⟩

theorem shiftedHilbert_norm_le (f : H) :
    ‖shiftedHilbert f‖ ≤ ‖f‖ := by
  have hf := hilbert_squareSummable f
  have ht : Summable (fun n : ℕ => (f (n+1))^2) :=
    (summable_nat_add_iff 1).mpr hf
  have hle : (∑' n : ℕ, (shiftedRaw f n)^2) ≤
      ∑' n : ℕ, (f (n+1))^2 :=
    (shiftedRaw_squareSummable f).tsum_le_tsum (shiftedRaw_sq_le f) ht
  have htail := hf.sum_add_tsum_nat_add 1
  have he : (∑' n : ℕ, (shiftedRaw f n)^2) ≤
      ∑' n : ℕ, (f n)^2 := by
    have h0 : ∑ n ∈ Finset.range 1, (f n)^2 = (f 0)^2 := by simp
    rw [h0] at htail
    linarith [sq_nonneg (f 0)]
  have hs : ‖shiftedHilbert f‖^2 ≤ ‖f‖^2 := by
    rw [norm_sq_eq_energy, norm_sq_eq_energy]
    exact he
  nlinarith [norm_nonneg (shiftedHilbert f), norm_nonneg f]

/-- The raw operator is genuinely linear, on *Mathlib lp²*. -/
def shiftedLinear : H →ₗ[ℝ] H where
  toFun := shiftedHilbert
  map_add' := by
    intro f g
    apply lp.ext
    funext n
    by_cases hn : n = 0
    · simp [shiftedHilbert, shiftedRaw, hn]
    · simp [shiftedHilbert, shiftedRaw, hn, Pi.add_apply]
  map_smul' := by
    intro c f
    apply lp.ext
    funext n
    by_cases hn : n = 0
    · simp [shiftedHilbert, shiftedRaw, hn]
    · simp [shiftedHilbert, shiftedRaw, hn, Pi.smul_apply, smul_eq_mul]

/-- Continuous linear shift on the complete Fourier Hilbert space. -/
def shiftedCLM : H →L[ℝ] H :=
  shiftedLinear.mkContinuous 1 (by
    intro f
    simpa using shiftedHilbert_norm_le f)

theorem shiftedCLM_norm_le : ‖shiftedCLM‖ ≤ 1 := by
  apply shiftedCLM.opNorm_le_bound (by norm_num)
  intro f
  simpa [shiftedCLM] using shiftedHilbert_norm_le f

/-- Infinite-range small perturbation. -/
def smallShift : H →L[ℝ] H :=
  (1 / 2 : ℝ) • shiftedCLM

theorem smallShift_norm_le_half : ‖smallShift‖ ≤ 1 / 2 := by
  unfold smallShift
  calc
    ‖(1 / 2 : ℝ) • shiftedCLM‖ =
        (1 / 2 : ℝ) * ‖shiftedCLM‖ := by
          rw [norm_smul]
          norm_num
    _ ≤ (1 / 2 : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left shiftedCLM_norm_le (by norm_num)
    _ = 1 / 2 := by ring

theorem smallShift_norm_lt_one : ‖smallShift‖ < 1 :=
  lt_of_le_of_lt smallShift_norm_le_half (by norm_num)

/-- Mean/constant Fourier mode is untouched by the perturbation. -/
theorem smallShift_zero (f : H) : smallShift f 0 = 0 := by
  simp [smallShift, shiftedCLM, shiftedLinear, shiftedHilbert, shiftedRaw]

/-- Every strictly positive frequency is coupled to its successor.
There are arbitrarily high off-diagonal matrix entries. -/
theorem smallShift_cross (n : ℕ) (hn : 0 < n) :
    smallShift (lp.single (E := fun _ : ℕ => ℝ) 2 (n+1) (1 : ℝ)) n = 1 / 2 := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp [smallShift, shiftedCLM, shiftedLinear, shiftedHilbert,
    shiftedRaw, hne, lp.single_apply_self, smul_eq_mul]

/-- The new infinite-rank-mixing operator has an actual graph inverse:
the hsmall input is discharged by the preceding norm calculation. -/
def shiftedGraphEquiv (t : ℝ) (ht : 0 ≤ t) :
    MixedGraph t smallShift ≃ H :=
  mixedGraphEquiv t ht smallShift smallShift_norm_lt_one

theorem shiftedGraph_inverse_norm_le (t : ℝ) (ht : 0 ≤ t)
    (g : H) :
    ‖((shiftedGraphEquiv t ht).symm g).val‖ ≤
      ‖g‖ / (1 - ‖smallShift‖) :=
  mixedGraphEquiv_symm_norm_le t ht smallShift smallShift_norm_lt_one g

end ArithCoh.Archimedean.WentworthShiftMixing

end
