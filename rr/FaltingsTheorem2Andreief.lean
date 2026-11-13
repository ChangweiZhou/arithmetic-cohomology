import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # T2-a, measure-theoretic core: the evaluation determinant of an orthonormal basis (M17)

Faltings, *Calculus on arithmetic surfaces*, p. 398 [p✓]: "the fact that the `f₁, …, f_r` form an
ON-basis leads to the equality `∫_{X^r} ‖det(f_j(P_k))‖² dμ(P₁)…dμ(P_r) = r!`."

Sections of a hermitian line bundle are written in a measurable unitary frame, so a section is
a function `X → ℂ` whose modulus is the fibre norm. Here `(X, μ)` is any finite measure space and
`φ : Fin r → X → ℂ` an `L²(μ)`-orthonormal family.

Proved here:
* `faltingsT2_andreief`: `∫_{X^r} ‖det (φ_j(P_k))‖² dμ^r = r!` (the identity of p. 398);
* `faltingsT2_l2_combination`: `∫ ‖Σ_j c_j φ_j‖² dμ = Σ_j ‖c_j‖²`, so the `L²` unit ball
  `{f ∈ Γ : ∫ ‖f‖² dμ ≤ 1}`, written in the coordinates of the orthonormal basis, is the closed
  unit ball of `EuclideanSpace ℂ (Fin r)` (`faltingsT2_l2UnitBall_eq`);
* `faltingsT2_volume_l2UnitBall`: its Lebesgue volume is `π^r / r!`.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped BigOperators ComplexConjugate

namespace ArithCoh.Faltings.Theorem2

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {r : ℕ}

/-- The evaluation matrix `(φ_j(P_k))_{j,k}`. -/
def faltingsT2EvalMatrix (φ : Fin r → X → ℂ) (P : Fin r → X) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun j k => φ j (P k)

/-- `L²(μ)`-orthonormality of a family of functions. -/
def FaltingsT2Orthonormal (φ : Fin r → X → ℂ) : Prop :=
  ∀ i j, (∫ x, conj (φ i x) * φ j x ∂μ) = if i = j then 1 else 0

omit [IsFiniteMeasure μ] in
theorem faltingsT2_integrable_conj_mul {φ : Fin r → X → ℂ} (hL2 : ∀ j, MemLp (φ j) 2 μ)
    (i j : Fin r) : Integrable (fun x => conj (φ i x) * φ j x) μ := by
  have hi : MemLp (fun x => conj (φ i x)) 2 μ := (hL2 i).star
  exact hi.integrable_mul (hL2 j)

/-- `|det M|²` expanded over two permutations. -/
theorem faltingsT2_normSq_det_expand (M : Matrix (Fin r) (Fin r) ℂ) :
    ((‖M.det‖ ^ 2 : ℝ) : ℂ) = ∑ τ : Equiv.Perm (Fin r), ∑ σ : Equiv.Perm (Fin r),
      ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i, (conj (M (τ i) i) * M (σ i) i) := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul', RingHom.map_det, Matrix.det_apply,
    Matrix.det_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Units.smul_def, zsmul_eq_mul,
    Finset.prod_mul_distrib]
  ring

include μ in
/-- **T2-a (p. 398): `∫_{X^r} ‖det(f_j(P_k))‖² dμ^r = r!`** for an `L²(μ)`-orthonormal family. -/
theorem faltingsT2_andreief (φ : Fin r → X → ℂ) (hL2 : ∀ j, MemLp (φ j) 2 μ)
    (hon : FaltingsT2Orthonormal μ φ) :
    (∫ P, ‖(faltingsT2EvalMatrix φ P).det‖ ^ 2 ∂(Measure.pi fun _ : Fin r => μ)) =
      (r.factorial : ℝ) := by
  have hC : (∫ P, ((‖(faltingsT2EvalMatrix φ P).det‖ ^ 2 : ℝ) : ℂ)
      ∂(Measure.pi fun _ : Fin r => μ)) = (r.factorial : ℂ) := by
    simp_rw [faltingsT2_normSq_det_expand]
    simp only [faltingsT2EvalMatrix, Matrix.of_apply]
    have hint : ∀ τ σ : Equiv.Perm (Fin r), Integrable (fun P : Fin r → X =>
        ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i, (conj (φ (τ i) (P i)) * φ (σ i) (P i)))
        (Measure.pi fun _ : Fin r => μ) := by
      intro τ σ
      refine Integrable.const_mul ?_ _
      exact Integrable.fintype_prod (f := fun i x => conj (φ (τ i) x) * φ (σ i) x)
        (fun i => faltingsT2_integrable_conj_mul μ hL2 (τ i) (σ i))
    rw [integral_finset_sum _ fun τ _ => integrable_finset_sum _ fun σ _ => hint τ σ]
    have hterm : ∀ τ σ : Equiv.Perm (Fin r), (∫ P : Fin r → X,
        ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i, (conj (φ (τ i) (P i)) * φ (σ i) (P i))
          ∂(Measure.pi fun _ : Fin r => μ)) =
        if τ = σ then 1 else 0 := by
      intro τ σ
      rw [integral_const_mul]
      have hp := integral_fintype_prod_eq_prod (𝕜 := ℂ)
        (fun i x => conj (φ (τ i) x) * φ (σ i) x) (μ := fun _ : Fin r => μ)
      rw [hp]
      have hon' : ∀ i j, (∫ x, conj (φ i x) * φ j x ∂μ) = if i = j then 1 else 0 := hon
      simp_rw [hon']
      rw [Finset.prod_boole]
      by_cases hτσ : τ = σ
      · subst hτσ
        rw [if_pos (fun i _ => rfl), if_pos rfl, mul_one]
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
      · have : ¬ ∀ i ∈ (Finset.univ : Finset (Fin r)), τ i = σ i := by
          intro h; exact hτσ (Equiv.ext fun i => h i (Finset.mem_univ i))
        rw [if_neg this, if_neg hτσ, mul_zero]
    have hrow : ∀ τ : Equiv.Perm (Fin r), (∫ P : Fin r → X, ∑ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i, (conj (φ (τ i) (P i)) * φ (σ i) (P i))
          ∂(Measure.pi fun _ : Fin r => μ)) = ∑ σ : Equiv.Perm (Fin r), if τ = σ then 1 else 0 := by
      intro τ
      rw [integral_finset_sum _ fun σ _ => hint τ σ]
      exact Finset.sum_congr rfl fun σ _ => hterm τ σ
    simp_rw [hrow]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [integral_complex_ofReal] at hC
  exact_mod_cast hC

omit [IsFiniteMeasure μ] in
include μ in
/-- `∫ ‖Σ_j c_j φ_j‖² dμ = Σ_j ‖c_j‖²` for an orthonormal family. -/
theorem faltingsT2_l2_combination (φ : Fin r → X → ℂ) (hL2 : ∀ j, MemLp (φ j) 2 μ)
    (hon : FaltingsT2Orthonormal μ φ) (c : Fin r → ℂ) :
    (∫ x, ‖∑ j, c j * φ j x‖ ^ 2 ∂μ) = ∑ j, ‖c j‖ ^ 2 := by
  have hC : (∫ x, ((‖∑ j, c j * φ j x‖ ^ 2 : ℝ) : ℂ) ∂μ) = ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    have hexp : ∀ x, ((‖∑ j, c j * φ j x‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, (conj (c i) * c j) * (conj (φ i x) * φ j x) := by
      intro x
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; ring
    simp_rw [hexp]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (faltingsT2_integrable_conj_mul μ hL2 i j).const_mul _]
    have hon' : ∀ i j, (∫ x, conj (φ i x) * φ j x ∂μ) = if i = j then 1 else 0 := hon
    have hrow : ∀ i, (∫ x, ∑ j, (conj (c i) * c j) * (conj (φ i x) * φ j x) ∂μ) =
        ∑ j, (conj (c i) * c j) * (if i = j then 1 else 0) := by
      intro i
      rw [integral_finset_sum _ fun j _ => (faltingsT2_integrable_conj_mul μ hL2 i j).const_mul _]
      simp_rw [integral_const_mul, hon']
    simp_rw [hrow]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.conj_mul']
  rw [integral_complex_ofReal] at hC
  exact_mod_cast hC

/-- The `L²` unit ball `{f ∈ Γ : ∫ ‖f‖² dμ ≤ 1}` in the coordinates of the family `φ`. -/
def faltingsT2L2UnitBall (φ : Fin r → X → ℂ) : Set (EuclideanSpace ℂ (Fin r)) :=
  {c | (∫ x, ‖∑ j, c j * φ j x‖ ^ 2 ∂μ) ≤ 1}

omit [IsFiniteMeasure μ] in
theorem faltingsT2_l2UnitBall_eq (φ : Fin r → X → ℂ) (hL2 : ∀ j, MemLp (φ j) 2 μ)
    (hon : FaltingsT2Orthonormal μ φ) :
    faltingsT2L2UnitBall μ φ = closedBall (0 : EuclideanSpace ℂ (Fin r)) 1 := by
  ext c
  simp only [faltingsT2L2UnitBall, mem_setOf_eq, mem_closedBall, dist_zero_right]
  rw [faltingsT2_l2_combination μ φ hL2 hon]
  have h := EuclideanSpace.norm_sq_eq c
  constructor
  · intro hc
    have : ‖c‖ ^ 2 ≤ 1 := by rw [h]; exact hc
    nlinarith [norm_nonneg c]
  · intro hc
    have : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
    rw [h] at this; exact this

theorem faltingsT2_finrank_real (r : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin r)) = 2 * r := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin r)), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

/-- The Lebesgue volume of the closed unit ball of `ℂ^r` is `π^r / r!`. -/
theorem faltingsT2_volume_closedBall (hr : 0 < r) :
    volume (closedBall (0 : EuclideanSpace ℂ (Fin r)) 1) =
      ENNReal.ofReal (Real.pi ^ r / (r.factorial : ℝ)) := by
  haveI : Nontrivial (EuclideanSpace ℂ (Fin r)) := by
    haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    infer_instance
  rw [InnerProductSpace.volume_closedBall, faltingsT2_finrank_real, ENNReal.ofReal_one, one_pow,
    one_mul]
  congr 1
  have h1 : ((2 * r : ℕ) : ℝ) / 2 + 1 = (r : ℝ) + 1 := by push_cast; ring
  rw [h1, Real.Gamma_nat_eq_factorial, pow_mul, Real.sq_sqrt Real.pi_pos.le]

omit [IsFiniteMeasure μ] in
/-- **The `L²` unit ball has volume `π^r / r!`** for the Lebesgue measure of the orthonormal
coordinates. -/
theorem faltingsT2_volume_l2UnitBall (φ : Fin r → X → ℂ) (hL2 : ∀ j, MemLp (φ j) 2 μ)
    (hon : FaltingsT2Orthonormal μ φ) (hr : 0 < r) :
    volume (faltingsT2L2UnitBall μ φ) = ENNReal.ofReal (Real.pi ^ r / (r.factorial : ℝ)) := by
  rw [faltingsT2_l2UnitBall_eq μ φ hL2 hon, faltingsT2_volume_closedBall hr]

end ArithCoh.Faltings.Theorem2
