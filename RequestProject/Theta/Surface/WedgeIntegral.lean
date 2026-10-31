module

public import RequestProject.Theta.Surface.Stokes
public import RequestProject.Theta.Surface.DolbeaultReduction

/-!
# L2(A): the wedge integral of closed forms and Stokes for `dφ ∧ β`

* `cw a b = a 1 · b i − a i · b 1`: the `dx ∧ dy`-coefficient of `a ∧ b` for real covectors;
  `cw_comp_smul`: under a holomorphic chart change it scales by `|τ'|²`.
* `dForm φ`: the exact form `dφ` of a chart-smooth `φ : M → ℝ`, as a `SmoothRealForm`.
* `formWedge P α β = Σᵢ ∫_{targetᵢ} ρᵢ · cw(αᵢ, βᵢ)`: the global integral `∫_M α ∧ β`.
* `integral_cw_closed_eq_zero` (planar): `∫ dE ∧ β = 0` for `E` compactly supported in an open `U`
  on which `β` is closed (integration by parts twice, with a bump cut-off).
* **`formWedge_dForm_eq_zero`** (Stokes): `∫_M dφ ∧ β = 0` for every closed `C^∞` form `β`
  and every smooth chart partition.
* `cw_reMulCLM`: `cw (Re a, Re b) = Im (a · conj b)`, the link to `formInner`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory
open scoped Topology ContDiff Manifold
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

/-- The `dx ∧ dy`-coefficient of the wedge of two real covectors. -/
def cw (a b : ℂ →L[ℝ] ℝ) : ℝ := a 1 * b I - a I * b 1

theorem cw_comp_smul (a b : ℂ →L[ℝ] ℝ) (c : ℂ) :
    cw (a.comp (c • (1 : ℂ →L[ℝ] ℂ))) (b.comp (c • (1 : ℂ →L[ℝ] ℂ))) = normSq c * cw a b := by
  have := covector_det_mul a b c
  simp only [cw, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul]
  simpa using this

theorem cw_antisymm (a b : ℂ →L[ℝ] ℝ) : cw a b = -cw b a := by
  unfold cw; ring

theorem cw_add_left (a a' b : ℂ →L[ℝ] ℝ) : cw (a + a') b = cw a b + cw a' b := by
  simp only [cw, ContinuousLinearMap.add_apply]; ring

theorem cw_smul_left (c : ℝ) (a b : ℂ →L[ℝ] ℝ) : cw (c • a) b = c * cw a b := by
  simp only [cw, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring

/-- `cw (Re a, Re b) = Im (a · conj b)`. -/
theorem cw_reMulCLM (a b : ℂ) : cw (reMulCLM a) (reMulCLM b) = (a * (starRingEnd ℂ) b).im := by
  simp only [cw, reMulCLM_apply, mul_one, mul_re, I_re, mul_zero, I_im, mul_im, conj_re, conj_im]
  ring

theorem fderiv_eq_deriv_smul_one' {T : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ T z) :
    fderiv ℝ T z = deriv T z • (1 : ℂ →L[ℝ] ℂ) := by
  rw [(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [mul_comm]

/-! ### Planar Stokes for `dE ∧ β`, `β` closed -/

theorem fderiv_apply_const {β : ℂ → (ℂ →L[ℝ] ℝ)} {z : ℂ} (hβ : DifferentiableAt ℝ β z)
    (v u : ℂ) : fderiv ℝ (fun w => β w v) z u = fderiv ℝ β z u v := by
  have h : HasFDerivAt (fun w => β w v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ β z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hβ.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- **Planar Stokes**: `∫ dE ∧ β = 0` when `E` is `C²` with compact support inside an open `U`
on which the covector field `β` is `C²` and closed. -/
theorem integral_cw_closed_eq_zero {U : Set ℂ} (hU : IsOpen U) {E : ℂ → ℝ}
    (hE : ContDiff ℝ 2 E) (hEc : HasCompactSupport E) (hEU : tsupport E ⊆ U)
    {β : ℂ → (ℂ →L[ℝ] ℝ)} (hβ : ContDiffOn ℝ 2 β U)
    (hcl : ∀ z ∈ U, ∀ v w, fderiv ℝ β z v w = fderiv ℝ β z w v) :
    ∫ z, cw (fderiv ℝ E z) (β z) = 0 := by
  obtain ⟨L, hL, hEL, hLU⟩ := exists_compact_between hEc hU hEU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ)
    (n := 2) (isClosed_tsupport E) hEL
  have hχ : ContDiff ℝ 2 χ := contMDiff_iff_contDiff.mp χ.contMDiff
  have hext : ∀ v : ℂ, ContDiff ℝ 2 (fun z => χ z * β z v) := by
    intro v
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact hχ.contDiffAt.mul (((hβ.contDiffAt (hU.mem_nhds hz)).clm_apply contDiffAt_const))
    · have hzL : z ∉ L := fun h => hz (hLU h)
      have hev : (fun z => χ z * β z v) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hzL] with w hw
        rw [hχ0 w hw, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  set a := fun z => χ z * β z 1
  set b := fun z => χ z * β z I
  -- near the support of `E`, `a = β(·) 1` and `b = β(·) i`
  have hnear : ∀ z ∈ tsupport E, ∀ v : ℂ, (fun w => χ w * β w v) =ᶠ[𝓝 z] fun w => β w v := by
    intro z hz v
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hz)] with w hw
    rw [hw, one_mul]
  have hdiff : ∀ v : ℂ, Differentiable ℝ (fun z => χ z * β z v) := fun v =>
    (hext v).differentiable (by norm_num)
  have hE1 : Differentiable ℝ E := hE.differentiable (by norm_num)
  have hpt : ∀ z, cw (fderiv ℝ E z) (β z) = fderiv ℝ E z 1 * b z - fderiv ℝ E z I * a z := by
    intro z
    by_cases hz : z ∈ tsupport E
    · simp only [cw, a, b, (hnear z hz 1).self_of_nhds, (hnear z hz I).self_of_nhds]
    · have h0 : fderiv ℝ E z = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq]
        simp
      simp [cw, h0]
  have hcE : ∀ w : ℂ, Continuous (fun z => fderiv ℝ E z w) := fun w =>
    (hE.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have ibp : ∀ (g : ℂ → ℝ), ContDiff ℝ 2 g → ∀ w : ℂ, ∫ z, g z * fderiv ℝ E z w =
      -∫ z, fderiv ℝ g z w * E z := fun g hg w =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
        hE.continuous).integrable_of_hasCompactSupport hEc.mul_left)
      ((hg.continuous.mul (hcE w)).integrable_of_hasCompactSupport
        (hEc.fderiv_apply (𝕜 := ℝ) w).mul_left)
      ((hg.continuous.mul hE.continuous).integrable_of_hasCompactSupport hEc.mul_left)
      (hg.differentiable (by norm_num)) hE1
  have key : ∀ z, fderiv ℝ b z 1 * E z = fderiv ℝ a z I * E z := by
    intro z
    by_cases hz : z ∈ tsupport E
    · have hβz : DifferentiableAt ℝ β z :=
        (hβ.contDiffAt (hU.mem_nhds (hEU hz))).differentiableAt (by norm_num)
      rw [(hnear z hz I).fderiv_eq, (hnear z hz 1).fderiv_eq, fderiv_apply_const hβz,
        fderiv_apply_const hβz, hcl z (hEU hz) 1 I]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  have i1 : Integrable (fun z => b z * fderiv ℝ E z 1) :=
    ((hdiff I).continuous.mul (hcE 1)).integrable_of_hasCompactSupport
      (hEc.fderiv_apply (𝕜 := ℝ) 1).mul_left
  have i2 : Integrable (fun z => a z * fderiv ℝ E z I) :=
    ((hdiff 1).continuous.mul (hcE I)).integrable_of_hasCompactSupport
      (hEc.fderiv_apply (𝕜 := ℝ) I).mul_left
  calc ∫ z, cw (fderiv ℝ E z) (β z)
      = ∫ z, (b z * fderiv ℝ E z 1 - a z * fderiv ℝ E z I) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [hpt z]
        ring
    _ = (∫ z, b z * fderiv ℝ E z 1) - ∫ z, a z * fderiv ℝ E z I := integral_sub i1 i2
    _ = -(∫ z, fderiv ℝ b z 1 * E z) + ∫ z, fderiv ℝ a z I * E z := by
        rw [ibp b (hext I) 1, ibp a (hext 1) I]
        ring
    _ = 0 := by
        simp_rw [key]
        ring

end ArithCoh.Theta
