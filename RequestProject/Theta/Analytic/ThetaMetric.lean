module

public import RequestProject.Theta.Analytic.ThetaDivisor
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The theta metric on `O(Θ)` (roadmap row D02, first half)

Faltings p. 401: for `Z = X + iY` in the Siegel space,
`‖1‖(x + iy) = det(Y)^{1/4} · exp(-π yᵀY⁻¹y) · |θ(Z, x + iy)|`.

* `imMat Ω = Im Ω`, `imVec z = Im z`, `thetaWeight Ω z = (Im z)ᵀ (Im Ω)⁻¹ (Im z)`;
* `thetaNorm Ω z = det(Im Ω)^{1/4} · exp(-π · thetaWeight Ω z) · |θ(z, Ω)|`;
* `thetaNorm_add_periodLattice`: `‖1‖` is invariant under `ℤ^ι + Ωℤ^ι`
  (the factor `|e^{-πi mᵀΩm - 2πi mᵀz}|` of T1 is cancelled exactly by the weight);
* `thetaNormJac Ω : Jac Ω → ℝ`, the metric on the Jacobian, continuous, non-negative,
  vanishing exactly on `thetaDivisor Ω` (`thetaNormJac_eq_zero_iff`);
* `thetaWeight_add`: **translation invariance of the curvature**. For every translation `a`,
  `thetaWeight Ω (z + a) = thetaWeight Ω z + Re ℓₐ(z) + cₐ` with `ℓₐ` complex linear. So the
  weight changes by a pluriharmonic function and the curvature form
  `∂∂̄ log ‖1‖² = -2π ∂∂̄ thetaWeight` (off `Θ`) is invariant under all translations.

The `L²`-normalisation `∫_{Jac} ‖1‖² = 2^{-g/2}` is in `ThetaMetricIntegral.lean`.
-/

@[expose] public noncomputable section

open Complex Matrix Set
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Im Ω` as a real matrix. -/
abbrev imMat (Ω : Matrix ι ι ℂ) : Matrix ι ι ℝ := Ω.map Complex.im

/-- `Im z` as a real vector. -/
def imVec (z : ι → ℂ) : ι → ℝ := fun i => (z i).im

/-- An integer vector as a real vector. -/
def intRVec (n : ι → ℤ) : ι → ℝ := fun i => (n i : ℝ)

/-- The weight `(Im z)ᵀ (Im Ω)⁻¹ (Im z)`. -/
def thetaWeight (Ω : Matrix ι ι ℂ) (z : ι → ℂ) : ℝ :=
  imVec z ⬝ᵥ ((imMat Ω)⁻¹ *ᵥ imVec z)

/-- Faltings' metric on `O(Θ)`: `‖1‖(z) = det(Y)^{1/4} exp(-π yᵀY⁻¹y) |θ(Ω, z)|`. -/
def thetaNorm (Ω : Matrix ι ι ℂ) (z : ι → ℂ) : ℝ :=
  (imMat Ω).det ^ (1 / 4 : ℝ) * Real.exp (-π * thetaWeight Ω z) * ‖riemannTheta Ω z‖

theorem imMat_transpose {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm) : (imMat Ω)ᵀ = imMat Ω := by
  rw [imMat, ← Matrix.transpose_map, hΩ.eq]

theorem isUnit_det_imMat {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) :
    IsUnit (imMat Ω).det :=
  (hΩ.det_pos).ne'.isUnit

theorem imVec_add (z w : ι → ℂ) : imVec (z + w) = imVec z + imVec w := by
  funext i; simp [imVec]

theorem imVec_lattice (Ω : Matrix ι ι ℂ) (m n : ι → ℤ) :
    imVec (intVec m + Ω *ᵥ intVec n) = imMat Ω *ᵥ intRVec n := by
  funext k
  simp [imVec, intVec, intRVec, mulVec, dotProduct, Complex.im_sum]

/-- `(y + a)ᵀ Y⁻¹ (y + a) = yᵀY⁻¹y + 2 (Y⁻¹a)·y + aᵀY⁻¹a` for symmetric invertible `Y`. -/
theorem quad_add_of_symm {Y : Matrix ι ι ℝ} (hY : Yᵀ = Y) (y a : ι → ℝ) :
    (y + a) ⬝ᵥ (Y⁻¹ *ᵥ (y + a)) =
      y ⬝ᵥ (Y⁻¹ *ᵥ y) + 2 * ((Y⁻¹ *ᵥ a) ⬝ᵥ y) + a ⬝ᵥ (Y⁻¹ *ᵥ a) := by
  have hYi : (Y⁻¹)ᵀ = Y⁻¹ := by rw [transpose_nonsing_inv, hY]
  have hsym : a ⬝ᵥ (Y⁻¹ *ᵥ y) = (Y⁻¹ *ᵥ a) ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hYi]
  have hsym' : y ⬝ᵥ (Y⁻¹ *ᵥ a) = (Y⁻¹ *ᵥ a) ⬝ᵥ y := dotProduct_comm _ _
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym, hsym']
  ring

theorem thetaWeight_add_lattice {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) (z : ι → ℂ)
    (m n : ι → ℤ) :
    thetaWeight Ω (z + (intVec m + Ω *ᵥ intVec n)) = thetaWeight Ω z +
      2 * (intRVec n ⬝ᵥ imVec z) + intRVec n ⬝ᵥ (imMat Ω *ᵥ intRVec n) := by
  have hY := imMat_transpose hΩ.1
  have hu := isUnit_det_imMat hΩ.2
  rw [thetaWeight, imVec_add, imVec_lattice, quad_add_of_symm hY, thetaWeight,
    mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, dotProduct_comm (imMat Ω *ᵥ intRVec n)]

theorem norm_riemannTheta_add_lattice {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm) (z : ι → ℂ)
    (m n : ι → ℤ) :
    ‖riemannTheta Ω (z + (intVec m + Ω *ᵥ intVec n))‖ =
      Real.exp (π * (intRVec n ⬝ᵥ (imMat Ω *ᵥ intRVec n)) +
        2 * π * (intRVec n ⬝ᵥ imVec z)) * ‖riemannTheta Ω z‖ := by
  rw [← add_assoc, riemannTheta_add_lattice hΩ z m n, norm_mul, Complex.norm_exp]
  congr 2
  have hQ : (thetaQuad Ω (intVec n)).im = intRVec n ⬝ᵥ (imMat Ω *ᵥ intRVec n) := by
    simp only [thetaQuad, Complex.im_sum, intVec, intRVec, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_im, Complex.mul_re]
    ring
  have hP : (thetaPair (intVec n) z).im = intRVec n ⬝ᵥ imVec z := by
    simp [thetaPair, Complex.im_sum, intVec, intRVec, dotProduct, imVec, Complex.mul_im]
  have h1 : (-π * I * thetaQuad Ω (intVec n) - 2 * π * I * thetaPair (intVec n) z).re =
      π * (thetaQuad Ω (intVec n)).im + 2 * π * (thetaPair (intVec n) z).im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [h1, hQ, hP]

/-- **Quasi-periodicity of the metric**: `‖1‖` is invariant under the period lattice. -/
theorem thetaNorm_add_periodLattice {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) (z : ι → ℂ)
    {v : ι → ℂ} (hv : v ∈ periodLattice Ω) : thetaNorm Ω (z + v) = thetaNorm Ω z := by
  obtain ⟨m, n, rfl⟩ := (mem_periodLattice_iff Ω v).1 hv
  rw [thetaNorm, thetaNorm, thetaWeight_add_lattice hΩ, norm_riemannTheta_add_lattice hΩ.1]
  set b := intRVec n ⬝ᵥ imVec z
  set c := intRVec n ⬝ᵥ (imMat Ω *ᵥ intRVec n)
  have e : Real.exp (-π * (thetaWeight Ω z + 2 * b + c)) * Real.exp (π * c + 2 * π * b) =
      Real.exp (-π * thetaWeight Ω z) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← e]
  ring

theorem thetaNorm_nonneg (Ω : Matrix ι ι ℂ) (z : ι → ℂ) : 0 ≤ thetaNorm Ω z := by
  unfold thetaNorm
  have := Real.rpow_nonneg (show (0 : ℝ) ≤ |(imMat Ω).det| from abs_nonneg _)
  by_cases h : 0 ≤ (imMat Ω).det
  · have := Real.rpow_nonneg h (1 / 4 : ℝ)
    positivity
  · -- `Real.rpow` of a negative base is still a real number; use `≥ 0` only on Siegel space
    push_neg at h
    have hr : (imMat Ω).det ^ (1 / 4 : ℝ) = |(imMat Ω).det| ^ (1 / 4 : ℝ) * Real.cos (1 / 4 * π) := by
      rw [Real.rpow_def_of_neg h, Real.rpow_def_of_pos (abs_pos.2 h.ne), Real.log_abs]
    rw [hr]
    have hc : 0 ≤ Real.cos (1 / 4 * π) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have := Real.rpow_nonneg (abs_nonneg (imMat Ω).det) (1 / 4 : ℝ)
    positivity

theorem thetaNorm_eq_zero_iff {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    (z : ι → ℂ) : thetaNorm Ω z = 0 ↔ riemannTheta Ω z = 0 := by
  have hd : 0 < (imMat Ω).det ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hΩ.det_pos _
  rw [thetaNorm, mul_eq_zero, mul_eq_zero, norm_eq_zero]
  constructor
  · rintro ((h | h) | h)
    exacts [absurd h hd.ne', absurd h (Real.exp_ne_zero _), h]
  · exact fun h => Or.inr h

theorem continuous_imVec : Continuous (imVec : (ι → ℂ) → ι → ℝ) :=
  continuous_pi fun i => Complex.continuous_im.comp (continuous_apply i)

theorem continuous_thetaWeight (Ω : Matrix ι ι ℂ) : Continuous (thetaWeight Ω) :=
  continuous_imVec.dotProduct (continuous_const.matrix_mulVec continuous_imVec)

theorem continuous_thetaNorm {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) :
    Continuous (thetaNorm Ω) :=
  (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_thetaWeight Ω)))).mul
    (riemannTheta_continuous hΩ).norm

/-! ### The metric on the Jacobian -/

section Jac

variable (Ω : Matrix ι ι ℂ) [hΩ : Fact (IsSiegel Ω)]

/-- Faltings' metric `‖1‖` on `O(Θ)`, as a function on `Jac Ω`. -/
def thetaNormJac : Jac Ω → ℝ :=
  Quotient.lift (thetaNorm Ω) fun a b hab => by
    have h : -a + b ∈ periodLattice Ω := QuotientAddGroup.leftRel_apply.mp hab
    have hb : b = a + (-a + b) := by abel
    rw [hb, thetaNorm_add_periodLattice hΩ.out a h]

@[simp] theorem thetaNormJac_mk (z : ι → ℂ) : thetaNormJac Ω (Jac.mk Ω z) = thetaNorm Ω z :=
  rfl

theorem continuous_thetaNormJac : Continuous (thetaNormJac Ω) :=
  (Jac.isQuotientMap_mk Ω).continuous_iff.2 (continuous_thetaNorm hΩ.out.2)

theorem thetaNormJac_nonneg (x : Jac Ω) : 0 ≤ thetaNormJac Ω x := by
  obtain ⟨z, rfl⟩ := Jac.mk_surjective Ω x
  exact thetaNorm_nonneg Ω z

/-- `‖1‖` vanishes exactly on the theta divisor. -/
theorem thetaNormJac_eq_zero_iff (x : Jac Ω) : thetaNormJac Ω x = 0 ↔ x ∈ thetaDivisor Ω := by
  obtain ⟨z, rfl⟩ := Jac.mk_surjective Ω x
  rw [thetaNormJac_mk, thetaNorm_eq_zero_iff hΩ.out.2, mk_mem_thetaDivisor_iff hΩ.out.1]

end Jac

/-! ### Translation invariance of the curvature -/

/-- The complex linear form `z ↦ Σᵢ cᵢ zᵢ` for a real vector `c`. -/
def realLinForm (c : ι → ℝ) : (ι → ℂ) →ₗ[ℂ] ℂ where
  toFun z := ∑ i, (c i : ℂ) * z i
  map_add' z w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a z := by simp [Finset.mul_sum, mul_left_comm]

theorem re_I_realLinForm (c : ι → ℝ) (z : ι → ℂ) :
    (-(2 : ℂ) * I * realLinForm c z).re = 2 * (c ⬝ᵥ imVec z) := by
  simp [realLinForm, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    dotProduct, imVec, Finset.mul_sum]

/-- **The curvature of `‖1‖` is translation invariant.** For every `a`, the weight of the
translate differs from the weight by `Re ℓ(z) + c` with `ℓ` complex linear, i.e. by a
pluriharmonic function; hence `∂∂̄ thetaWeight` (the curvature form of the metric off `Θ`, up to
the factor `-2π`) is the same at `z` and `z + a`. -/
theorem thetaWeight_add {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm) (a : ι → ℂ) :
    ∃ (ℓ : (ι → ℂ) →ₗ[ℂ] ℂ) (c : ℝ), ∀ z,
      thetaWeight Ω (z + a) = thetaWeight Ω z + (ℓ z).re + c := by
  refine ⟨-(2 : ℂ) • I • realLinForm ((imMat Ω)⁻¹ *ᵥ imVec a),
    imVec a ⬝ᵥ ((imMat Ω)⁻¹ *ᵥ imVec a), fun z => ?_⟩
  rw [thetaWeight, imVec_add, quad_add_of_symm (imMat_transpose hΩ), thetaWeight]
  have := re_I_realLinForm ((imMat Ω)⁻¹ *ᵥ imVec a) z
  simp only [LinearMap.smul_apply, smul_eq_mul, ← mul_assoc] at this ⊢
  rw [this]

end ArithCoh.Theta
