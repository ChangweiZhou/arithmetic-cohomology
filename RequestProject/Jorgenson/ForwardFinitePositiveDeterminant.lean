module

public import RequestProject.Jorgenson.ForwardFiniteThetaPolarization
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive determinants from strict positivity of the quadratic form

UNCOMPILED CANDIDATE. The proof avoids a spectral-decomposition import.
An injective matrix has nonzero determinant, and the positive quadratic
forms on the segment from the identity to A never become singular.
The intermediate value theorem therefore fixes the determinant sign.
No symmetry assumption is needed, and dimension zero is included.
-/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology Matrix

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Strict positivity of the real quadratic form excludes a matrix kernel. -/
theorem finitePositiveQuadratic_det_ne_zero (g : ℕ)
    (A : Matrix (Fin g) (Fin g) ℝ)
    (hpos : ∀ v : Fin g → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, A i j * v i * v j) :
    A.det ≠ 0 := by
  classical
  have hinj : Function.Injective A.mulVec := by
    intro v w hvw
    by_contra hne
    have hz : A *ᵥ (v - w) = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    have hp := hpos (v - w) (sub_ne_zero.mpr hne)
    have heq (u : Fin g → ℝ) :
        (∑ i, ∑ j, A i j * u i * u j) = ∑ i, u i * (A *ᵥ u) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq, hz] at hp
    simpa using hp
  exact (Matrix.isUnit_iff_isUnit_det A |>.mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

/-- A strictly positive real quadratic form has positive determinant.
The proof follows the actual nonsingular segment from the identity matrix,
so no determinant sign or eigenvalue normalization is assumed. -/
theorem finitePositiveQuadratic_det_pos (g : ℕ)
    (A : Matrix (Fin g) (Fin g) ℝ)
    (hpos : ∀ v : Fin g → ℝ, v ≠ 0 → 0 < ∑ i, ∑ j, A i j * v i * v j) :
    0 < A.det := by
  classical
  let M : ℝ → Matrix (Fin g) (Fin g) ℝ := fun t => (1 - t) • 1 + t • A
  have hquad (t : ℝ) (v : Fin g → ℝ) :
      (∑ i, ∑ j, M t i j * v i * v j) =
        (1 - t) * (∑ i, (v i) ^ 2) + t * (∑ i, ∑ j, A i j * v i * v j) := by
    dsimp [M]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib]
    have hterm (a b x y : ℝ) : (a * b) * x * y = a * (b * x * y) := by ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    simp [Matrix.one_apply, ite_mul, mul_ite, pow_two]
  have hMpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : Fin g → ℝ)
      (hv : v ≠ 0) : 0 < ∑ i, ∑ j, M t i j * v i * v j := by
    have hs : 0 < ∑ i, (v i) ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        simpa only [Function.ne_iff, Pi.zero_apply] using hv
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
    rw [hquad]
    by_cases ht0 : t = 0
    · simpa [ht0] using hs
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) hs.le) (mul_pos htpos (hpos v hv))
  have hnonzero (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (M t).det ≠ 0 :=
    finitePositiveQuadratic_det_ne_zero g (M t) (hMpos t ht)
  have hcont : Continuous (fun t => (M t).det) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply finitePeriod_det_tendsto (𝓝 t) g M (M t)
    intro i j
    exact (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).tendsto t
  by_contra hn
  have hle : A.det ≤ 0 := le_of_not_gt hn
  have hends : 0 ∈ Set.Icc ((M 1).det) ((M 0).det) := by
    simpa [M] using And.intro hle (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    hcont.continuousOn hends
  exact hnonzero t ht heq

end ArithCoh.Jorgenson.ForwardThetaGaussian
