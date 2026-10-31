module

public import RequestProject.Theta.Surface.DolbeaultReduction
public import RequestProject.Archimedean.ChartForms
public import RequestProject.Archimedean.ChartWeightedAdjointEnergy

/-!
# D1–D3, chart algebra: real covectors versus `(1,0)` and `(0,1)` coefficients

A real covector `c : ℂ →L[ℝ] ℝ` is `v ↦ Re (F v)` for exactly one `F = holoCoef c = c 1 − i c i`
(`reMulCLM_holoCoef`, `reMulCLM_injective`). Its `(0,1)`-coefficient is
`antiCoef c = conj (holoCoef c) / 2 = (c 1 + i c i) / 2`. Both transform by holomorphic
coordinate changes like the coefficients of `dz` resp. `dz̄` (`holoCoef_comp_smul`,
`antiCoef_comp_smul`).

Pointwise PDE facts:
* `localDbar_ofReal`: `∂̄ h = antiCoef (dh)` for a real function `h`;
* `localDpartial_antiCoef_im`: for a closed covector field `a` (symmetric derivative),
  `∂ (antiCoef ∘ a)` is real (its imaginary part is `(d a)/4 = 0`);
* `differentiableAt_of_localDpartial_conj`: if `∂ (conj ∘ G) = 0` then `G` is holomorphic
  (Cauchy–Riemann).
-/

@[expose] public noncomputable section

open Complex
open ArithCoh.Archimedean

namespace ArithCoh.Theta

/-- The `(1,0)`-coefficient `c 1 − i c i` of a real covector, as an `ℝ`-linear map. -/
def holoCoefCLM : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) -
    (ContinuousLinearMap.mul ℝ ℂ I).comp (ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ I))

/-- The `(1,0)`-coefficient of a real covector. -/
def holoCoef (c : ℂ →L[ℝ] ℝ) : ℂ := holoCoefCLM c

theorem holoCoef_apply (c : ℂ →L[ℝ] ℝ) : holoCoef c = (c 1 : ℂ) - I * (c I : ℂ) := rfl

theorem covector_apply (c : ℂ →L[ℝ] ℝ) (v : ℂ) : c v = v.re * c 1 + v.im * c I := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem reMulCLM_holoCoef (c : ℂ →L[ℝ] ℝ) : reMulCLM (holoCoef c) = c := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [reMulCLM_apply, holoCoef_apply, covector_apply c v]
  simp only [mul_re, sub_re, ofReal_re, mul_im, I_re, I_im, ofReal_im, sub_im]
  ring

theorem reMulCLM_injective : Function.Injective reMulCLM := by
  intro a b h
  have h1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h
  have h2 := congrArg (fun L : ℂ →L[ℝ] ℝ => L I) h
  simp only [reMulCLM_apply, mul_one, mul_re, I_re, I_im, mul_zero, zero_sub] at h1 h2
  apply Complex.ext <;> linarith

theorem holoCoef_reMulCLM (a : ℂ) : holoCoef (reMulCLM a) = a :=
  reMulCLM_injective (reMulCLM_holoCoef _)

/-- Holomorphic coordinate change: `holoCoef (c ∘ (a •)) = a · holoCoef c`. -/
theorem holoCoef_comp_smul (c : ℂ →L[ℝ] ℝ) (a : ℂ) :
    holoCoef (c.comp (a • (1 : ℂ →L[ℝ] ℂ))) = a * holoCoef c := by
  apply reMulCLM_injective
  rw [reMulCLM_holoCoef]
  refine ContinuousLinearMap.ext fun v => ?_
  conv_lhs => rw [← reMulCLM_holoCoef c]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul, reMulCLM_apply]
  ring_nf

theorem holoCoef_sub (c d : ℂ →L[ℝ] ℝ) : holoCoef (c - d) = holoCoef c - holoCoef d :=
  map_sub holoCoefCLM c d

/-- The `(0,1)`-coefficient `(c 1 + i c i)/2 = conj (holoCoef c) / 2`, as an `ℝ`-linear map. -/
def antiCoefCLM : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ (2 : ℂ)⁻¹).comp (conjCLE.toContinuousLinearMap.comp holoCoefCLM)

/-- The `(0,1)`-coefficient of a real covector. -/
def antiCoef (c : ℂ →L[ℝ] ℝ) : ℂ := antiCoefCLM c

theorem antiCoef_eq (c : ℂ →L[ℝ] ℝ) : antiCoef c = (2 : ℂ)⁻¹ * (starRingEnd ℂ) (holoCoef c) :=
  rfl

theorem antiCoef_apply (c : ℂ →L[ℝ] ℝ) :
    antiCoef c = (2 : ℂ)⁻¹ * ((c 1 : ℂ) + I * (c I : ℂ)) := by
  rw [antiCoef_eq, holoCoef_apply]
  simp only [map_sub, map_mul, conj_ofReal, conj_I]
  ring

theorem antiCoef_comp_smul (c : ℂ →L[ℝ] ℝ) (a : ℂ) :
    antiCoef (c.comp (a • (1 : ℂ →L[ℝ] ℂ))) = (starRingEnd ℂ) a * antiCoef c := by
  rw [antiCoef_eq, antiCoef_eq, holoCoef_comp_smul, map_mul]
  ring

/-- `form01 (b) (a v) = conj a · form01 b v`. -/
theorem form01_mul (b a v : ℂ) : form01 b (a * v) = star a * form01 b v := by
  simp only [form01, ContinuousLinearMap.smul_apply, dbarz_apply, star_mul', smul_eq_mul]
  ring

theorem form01_comp_smul (b a : ℂ) :
    (form01 b).comp (a • (1 : ℂ →L[ℝ] ℂ)) = form01 ((starRingEnd ℂ) a * b) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [form01, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, dbarz_apply, star_mul', smul_eq_mul]
  simp only [RCLike.star_def]
  ring

@[simp] theorem form01_one (b : ℂ) : form01 b 1 = b := by
  simp [form01]

/-- `∂̄` of a real function is the `(0,1)`-coefficient of its differential. -/
theorem localDbar_ofReal {h : ℂ → ℝ} {z : ℂ} (hh : DifferentiableAt ℝ h z) :
    localDbar (fun w => (h w : ℂ)) z = antiCoef (fderiv ℝ h z) := by
  have hF : HasFDerivAt (fun w => (h w : ℂ)) (ofRealCLM.comp (fderiv ℝ h z)) z :=
    ofRealCLM.hasFDerivAt.comp z hh.hasFDerivAt
  rw [localDbar, hF.fderiv, dbarCoefficient_apply, antiCoef_apply]
  rfl

/-- For a closed covector field, `∂ (antiCoef ∘ a)` is real. -/
theorem localDpartial_antiCoef_im {a : ℂ → (ℂ →L[ℝ] ℝ)} {z : ℂ}
    (ha : DifferentiableAt ℝ a z)
    (hsymm : ∀ v w : ℂ, fderiv ℝ a z v w = fderiv ℝ a z w v) :
    (localDpartial (fun w => antiCoef (a w)) z).im = 0 := by
  have hF : HasFDerivAt (fun w => antiCoef (a w)) (antiCoefCLM.comp (fderiv ℝ a z)) z :=
    antiCoefCLM.hasFDerivAt.comp z ha.hasFDerivAt
  rw [localDpartial, hF.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change ((2 : ℂ)⁻¹ * (antiCoef (fderiv ℝ a z 1) - I * antiCoef (fderiv ℝ a z I))).im = 0
  rw [antiCoef_apply, antiCoef_apply, hsymm I 1]
  simp only [mul_im, mul_re, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im,
    inv_re, inv_im, normSq_ofNat]
  norm_num

/-- **Cauchy–Riemann**: if `∂ (conj ∘ G) = 0` at `z`, then `G` is complex differentiable at `z`. -/
theorem differentiableAt_of_localDpartial_conj {G : ℂ → ℂ} {z : ℂ} (hG : DifferentiableAt ℝ G z)
    (h : localDpartial (fun w => (starRingEnd ℂ) (G w)) z = 0) : DifferentiableAt ℂ G z := by
  set D := fderiv ℝ G z with hD
  have hF : HasFDerivAt (fun w => (starRingEnd ℂ) (G w))
      (conjCLE.toContinuousLinearMap.comp D) z :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hG.hasFDerivAt
  rw [localDpartial, hF.fderiv] at h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply] at h
  have h2 : (starRingEnd ℂ) (D 1) = I * (starRingEnd ℂ) (D I) := by
    have : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
    have := (mul_eq_zero.1 h).resolve_left this
    linear_combination this
  have hCR : D I = I * D 1 := by
    have := congrArg (starRingEnd ℂ) h2
    simp only [map_mul, conj_conj, conj_I] at this
    rw [this, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  refine (differentiableAt_iff_restrictScalars ℝ hG).2 ⟨D 1 • ContinuousLinearMap.id ℂ ℂ, ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  change D 1 * v = D v
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul, hCR]
  conv_lhs => rw [hv]
  simp only [Complex.real_smul]
  ring

end ArithCoh.Theta
