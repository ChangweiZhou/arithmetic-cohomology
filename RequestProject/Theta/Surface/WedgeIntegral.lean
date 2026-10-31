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

theorem continuousOn_cw {s : Set ℂ} {A B : ℂ → (ℂ →L[ℝ] ℝ)} (hA : ContinuousOn A s)
    (hB : ContinuousOn B s) : ContinuousOn (fun z => cw (A z) (B z)) s :=
  ((hA.clm_apply continuousOn_const).mul (hB.clm_apply continuousOn_const)).sub
    ((hA.clm_apply continuousOn_const).mul (hB.clm_apply continuousOn_const))

theorem cw_zero_left (b : ℂ →L[ℝ] ℝ) : cw 0 b = 0 := by simp [cw]

theorem cw_sum_left {ι : Type*} (s : Finset ι) (a : ι → ℂ →L[ℝ] ℝ) (b : ℂ →L[ℝ] ℝ) :
    ∑ i ∈ s, cw (a i) b = cw (∑ i ∈ s, a i) b := by
  simp only [cw, ContinuousLinearMap.sum_apply, Finset.sum_mul, Finset.sum_sub_distrib]

/-! ### Exact forms and the chart change -/

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- The exact form `dφ` of a chart-smooth function. -/
def dForm (φ : M → ℝ) (hφ : ChartSmooth S φ) : SmoothRealForm S where
  coeff i z := fderiv ℝ (φ ∘ (S.chart i).symm) z
  smooth i := (hφ i).fderiv_of_isOpen (S.chart i).open_target (m := ∞) (by simp)
  cocycle i j z hz := by
    have hτ := transition_hasDerivAt S.chart S.holo i j hz
    have hτz : transition S.chart i j z ∈ (S.chart j).target :=
      ((transition S.chart i j).map_source hz).1
    rw [(comp_symm_eventuallyEq_transition φ i j hz).fderiv_eq,
      ← fderiv_eq_deriv_smul_one' hτ.differentiableAt]
    exact fderiv_comp z (hφ.differentiableAt hτz) (hτ.differentiableAt.restrictScalars ℝ)

theorem dForm_coeff (φ : M → ℝ) (hφ : ChartSmooth S φ) (i : S.ι) (z : ℂ) :
    (dForm φ hφ).coeff i z = fderiv ℝ (φ ∘ (S.chart i).symm) z := rfl

/-- The chart densities of `α ∧ β` transform by `|τ'|²`. -/
theorem cw_chart_change (α β : SmoothRealForm S) (i j : S.ι) {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    cw (α.coeff i z) (β.coeff i z) = normSq (deriv (transition S.chart i j) z) *
      cw (α.coeff j (transition S.chart i j z)) (β.coeff j (transition S.chart i j z)) := by
  rw [α.cocycle i j z hz, β.cocycle i j z hz, cw_comp_smul]

theorem fderiv_comp_symm_eq_zero {ψ : M → ℝ} {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target)
    (hψ : (S.chart i).symm z ∉ tsupport ψ) : fderiv ℝ (ψ ∘ (S.chart i).symm) z = 0 := by
  rw [(comp_symm_eventually_zero hz hψ).fderiv_eq]
  simp

/-- **One chart**: `∫ ρ dφ ∧ β = −∫ φ dρ ∧ β` for `β` closed, `ρ` supported in the chart. -/
theorem integral_cutoff_cw [CompactSpace M] {φ ρ : M → ℝ} (hφ : ChartSmooth S φ)
    (hρ : ChartSmooth S ρ) {i : S.ι} (hρs : tsupport ρ ⊆ (S.chart i).source)
    (β : SmoothRealForm S) (hβ : β.IsClosedForm) :
    ∫ z in (S.chart i).target, ρ ((S.chart i).symm z) *
        cw (fderiv ℝ (φ ∘ (S.chart i).symm) z) (β.coeff i z) =
      -∫ z in (S.chart i).target, φ ((S.chart i).symm z) *
        cw (fderiv ℝ (ρ ∘ (S.chart i).symm) z) (β.coeff i z) := by
  set c := S.chart i
  have hs' : tsupport (fun p => ρ p * φ p) ⊆ c.source := tsupport_mul_subset_left.trans hρs
  obtain ⟨hE, hEc, hET, hEloc⟩ := chartExt_spec ((hρ.mul hφ) i) hs'
  set E := chartExt i (fun p => ρ p * φ p)
  have hC : IsCompact (tsupport ρ) := (isClosed_tsupport ρ).isCompact
  have hpt : ∀ z ∈ c.target, ρ (c.symm z) * cw (fderiv ℝ (φ ∘ c.symm) z) (β.coeff i z) =
      cw (fderiv ℝ E z) (β.coeff i z) - φ (c.symm z) * cw (fderiv ℝ (ρ ∘ c.symm) z) (β.coeff i z) := by
    intro z hz
    rw [(hEloc z hz).fderiv_eq]
    have hprod : fderiv ℝ ((fun p => ρ p * φ p) ∘ c.symm) z =
        (ρ ∘ c.symm) z • fderiv ℝ (φ ∘ c.symm) z + (φ ∘ c.symm) z • fderiv ℝ (ρ ∘ c.symm) z :=
      fderiv_mul (hρ.differentiableAt hz) (hφ.differentiableAt hz)
    rw [hprod, cw_add_left, cw_smul_left, cw_smul_left]
    simp only [Function.comp_apply]
    ring
  have hfd : ∀ {ψ : M → ℝ}, ChartSmooth S ψ → ContinuousOn (fun z => fderiv ℝ (ψ ∘ c.symm) z) c.target :=
    fun hψ => (hψ i).continuousOn_fderiv_of_isOpen c.open_target (by simp)
  have hβc : ContinuousOn (β.coeff i) c.target := (β.smooth i).continuousOn
  have ha : IntegrableOn (fun z => cw (fderiv ℝ E z) (β.coeff i z)) c.target := by
    refine integrableOn_target_of_vanish i (continuousOn_cw
      ((hE.continuous_fderiv (by simp)).continuousOn) hβc) hC hρs fun z hz hzC => ?_
    rw [(hEloc z hz).fderiv_eq, fderiv_comp_symm_eq_zero hz
      (fun h => hzC (tsupport_mul_subset_left h)), cw_zero_left]
  have hb : IntegrableOn (fun z => φ (c.symm z) * cw (fderiv ℝ (ρ ∘ c.symm) z) (β.coeff i z))
      c.target := by
    refine integrableOn_target_of_vanish i ((hφ i).continuousOn.mul
      (continuousOn_cw (hfd hρ) hβc)) hC hρs fun z hz hzC => ?_
    rw [fderiv_comp_symm_eq_zero hz hzC, cw_zero_left, mul_zero]
  have hzero : ∫ z in c.target, cw (fderiv ℝ E z) (β.coeff i z) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [(notMem_tsupport_iff_eventuallyEq.mp fun h => hz (hET h)).fderiv_eq]
      simp [cw]]
    exact integral_cw_closed_eq_zero c.open_target (hE.of_le (by decide)) hEc hET
      ((β.smooth i).of_le (by decide)) (hβ i)
  rw [setIntegral_congr_fun c.open_target.measurableSet hpt, integral_sub ha hb, hzero, zero_sub]

variable [CompactSpace M] {ρ : S.ι → M → ℝ} (hρc : ∀ k, ChartSmooth S (ρ k))
  (hρs : ∀ k, tsupport (ρ k) ⊆ (S.chart k).source)
include hρc hρs

/-- **Stokes for `dφ ∧ β`**, `β` closed: `Σᵢ ∫ ρᵢ (dφ ∧ β)ᵢ = 0`. -/
theorem sum_integral_cutoff_cw_eq_zero (hρ1 : ∀ p, ∑ k ∈ @Finset.univ _ S.fintype, ρ k p = 1)
    {φ : M → ℝ} (hφ : ChartSmooth S φ) (β : SmoothRealForm S) (hβ : β.IsClosedForm) :
    ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target, ρ i ((S.chart i).symm z) *
      cw (fderiv ℝ (φ ∘ (S.chart i).symm) z) (β.coeff i z) = 0 := by
  letI := S.fintype
  have hC : ∀ k, IsCompact (tsupport (ρ k)) := fun k => (isClosed_tsupport _).isCompact
  set h : S.ι → S.ι → S.ι → ℂ → ℝ := (fun j i k z => ρ j ((S.chart k).symm z) *
    (φ ((S.chart k).symm z) * cw (fderiv ℝ (ρ i ∘ (S.chart k).symm) z) (β.coeff k z))) with hh
  have hcont : ∀ j i k, ContinuousOn (h j i k) (S.chart k).target := fun j i k =>
    ((hρc j k).continuousOn).mul ((hφ k).continuousOn.mul (continuousOn_cw
      ((hρc i k).continuousOn_fderiv_of_isOpen (S.chart k).open_target (by simp))
      (β.smooth k).continuousOn))
  -- insert `Σⱼ ρⱼ = 1`
  have hsplit : ∀ i, ∫ z in (S.chart i).target, φ ((S.chart i).symm z) *
      cw (fderiv ℝ (ρ i ∘ (S.chart i).symm) z) (β.coeff i z) =
      ∑ j, ∫ z in (S.chart i).target, h j i i z := by
    intro i
    rw [← integral_finset_sum _ fun j _ => integrableOn_target_of_vanish i (hcont j i i) (hC i)
      (hρs i) fun z hz hzC => by
        simp only [hh]
        rw [fderiv_comp_symm_eq_zero hz hzC, cw_zero_left, mul_zero, mul_zero]]
    congr 1
    funext z
    simp only [hh]
    rw [← Finset.sum_mul, hρ1, one_mul]
  -- move to chart `j`
  have hchange : ∀ i j, ∫ z in (S.chart i).target, h j i i z =
      ∫ w in (S.chart j).target, h j i j w := by
    intro i j
    refine setIntegral_density_change (fun k z => h j i k z) i j (fun z hz => ?_)
      (fun z _ hz => ?_) (fun w hw hw' => ?_)
    · have hp : (S.chart j).symm (transition S.chart i j z) = (S.chart i).symm z :=
        (S.chart j).left_inv hz.2
      simp only [hh]
      have := cw_chart_change (dForm (ρ i) (hρc i)) β i j hz
      simp only [dForm_coeff] at this
      rw [this, hp]
      ring
    · simp only [hh]
      rw [image_eq_zero_of_notMem_tsupport fun hh => hz (hρs j hh), zero_mul]
    · simp only [hh]
      rw [fderiv_comp_symm_eq_zero hw fun hh => hw' (hρs i hh), cw_zero_left, mul_zero, mul_zero]
  -- `Σᵢ dρᵢ = 0`
  have hvanish : ∀ j, ∑ i, ∫ w in (S.chart j).target, h j i j w = 0 := by
    intro j
    rw [← integral_finset_sum _ fun i _ => integrableOn_target_of_vanish j (hcont j i j) (hC j)
      (hρs j) fun z hz hzC => by
        simp only [hh]
        rw [image_eq_zero_of_notMem_tsupport hzC, zero_mul]]
    refine (setIntegral_congr_fun (S.chart j).open_target.measurableSet fun w hw => ?_).trans
      (integral_zero _ _)
    simp only [hh]
    rw [← Finset.mul_sum, ← Finset.mul_sum, cw_sum_left]
    have hsum : ∑ i, fderiv ℝ (ρ i ∘ (S.chart j).symm) w =
        fderiv ℝ (fun w => ∑ i, (ρ i ∘ (S.chart j).symm) w) w :=
      (fderiv_fun_sum fun i _ => (hρc i).differentiableAt hw).symm
    have hone : (fun w => ∑ i, (ρ i ∘ (S.chart j).symm) w) = fun _ => (1 : ℝ) :=
      funext fun w => hρ1 _
    rw [hsum, hone]
    simp [cw]
  rw [Finset.sum_congr rfl fun i _ => integral_cutoff_cw hφ (hρc i) (hρs i) β hβ,
    Finset.sum_neg_distrib, neg_eq_zero, Finset.sum_congr rfl fun i _ => hsplit i,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hchange i j, Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => hvanish j

omit hρc hρs

variable (S) in
/-- `∫_M α ∧ β` through a chart partition. -/
def formWedge (P : ChartPartition S) (α β : SmoothRealForm S) : ℝ :=
  ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target,
    P.toPartitionOfUnity i ((S.chart i).symm z) * cw (α.coeff i z) (β.coeff i z)

/-- **Stokes**: `∫_M dφ ∧ β = 0` for every closed `C^∞` form `β`. -/
theorem formWedge_dForm_eq_zero (P : SmoothChartPartition S) {φ : M → ℝ} (hφ : ChartSmooth S φ)
    (β : SmoothRealForm S) (hβ : β.IsClosedForm) :
    formWedge S P.toChartPartition (dForm φ hφ) β = 0 := by
  letI := S.fintype
  refine sum_integral_cutoff_cw_eq_zero P.smooth (fun k => P.subordinate k) (fun p => ?_) hφ β hβ
  rw [← finsum_eq_sum_of_fintype]
  exact P.toPartitionOfUnity.sum_eq_one (mem_univ p)

theorem formWedge_antisymm (P : ChartPartition S) (α β : SmoothRealForm S) :
    formWedge S P α β = -formWedge S P β α := by
  unfold formWedge
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_neg]
  refine setIntegral_congr_fun (S.chart i).open_target.measurableSet fun z _ => ?_
  simp only [cw_antisymm (α.coeff i z)]
  ring

/-- Integrability of the chart densities of `α ∧ β`. -/
theorem integrableOn_wedge_density (P : ChartPartition S) (α β : SmoothRealForm S) (i : S.ι) :
    IntegrableOn (fun z => P.toPartitionOfUnity i ((S.chart i).symm z) *
      cw (α.coeff i z) (β.coeff i z)) (S.chart i).target := by
  have hρc : ContinuousOn (fun z => P.toPartitionOfUnity i ((S.chart i).symm z))
      (S.chart i).target :=
    (P.toPartitionOfUnity i).continuous.comp_continuousOn (S.chart i).continuousOn_symm
  refine integrableOn_target_of_vanish i (hρc.mul (continuousOn_cw (α.smooth i).continuousOn
    (β.smooth i).continuousOn)) (isClosed_tsupport _).isCompact (P.subordinate i)
    fun z _ hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-- **Cohomological invariance**: changing `α` by an exact form does not change `∫ α ∧ β`
for closed `β`. -/
theorem formWedge_add_exact (P : SmoothChartPartition S) (α α' β : SmoothRealForm S)
    (hβ : β.IsClosedForm) {φ : M → ℝ} (hφ : ChartSmooth S φ)
    (h : ∀ i, ∀ z ∈ (S.chart i).target,
      α'.coeff i z = α.coeff i z + fderiv ℝ (φ ∘ (S.chart i).symm) z) :
    formWedge S P.toChartPartition α' β = formWedge S P.toChartPartition α β := by
  have hsplit : formWedge S P.toChartPartition α' β = formWedge S P.toChartPartition α β +
      formWedge S P.toChartPartition (dForm φ hφ) β := by
    unfold formWedge
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_add (integrableOn_wedge_density _ α β i)
      (integrableOn_wedge_density _ (dForm φ hφ) β i)]
    refine setIntegral_congr_fun (S.chart i).open_target.measurableSet fun z hz => ?_
    simp only [h i z hz, cw_add_left, dForm_coeff]
    ring
  rw [hsplit, formWedge_dForm_eq_zero P hφ β hβ, add_zero]

theorem integrableOn_target_of_vanishC (i : S.ι) {u : ℂ → ℂ}
    (hu : ContinuousOn u (S.chart i).target) {C : Set M} (hC : IsCompact C)
    (hCs : C ⊆ (S.chart i).source)
    (hz : ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∉ C → u z = 0) :
    IntegrableOn u (S.chart i).target := by
  set K := (S.chart i) '' C
  have hK : IsCompact K := hC.image_of_continuousOn ((S.chart i).continuousOn.mono hCs)
  have hKT : K ⊆ (S.chart i).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (S.chart i).map_source (hCs hp)
  refine ((hu.mono hKT).integrableOn_compact hK).of_forall_diff_eq_zero
    (S.chart i).open_target.measurableSet fun z hz' => hz z hz'.1 fun h => hz'.2 ?_
  exact ⟨_, h, (S.chart i).right_inv hz'.1⟩

/-- **The link to the area pairing**: `Im ⟨f, g⟩ = ∫_M Re (f dz) ∧ Re (g dz)`. -/
theorem formWedge_realPartForm (P : ChartPartition S) (f g : holForms S) :
    formWedge S P (realPartForm f).toSmooth (realPartForm g).toSmooth = (formInner S P f g).im := by
  letI := S.fintype
  unfold formWedge formInner
  rw [finsum_eq_sum_of_fintype, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hρc : ContinuousOn (fun z => P.toPartitionOfUnity i ((S.chart i).symm z))
      (S.chart i).target :=
    (P.toPartitionOfUnity i).continuous.comp_continuousOn (S.chart i).continuousOn_symm
  have hint : IntegrableOn (fun z => ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ) *
      f.1 i z * (starRingEnd ℂ) (g.1 i z)) (S.chart i).target := by
    refine integrableOn_target_of_vanishC i
      (((continuous_ofReal.comp_continuousOn hρc).mul (f.2.1 i).continuousOn).mul
        (continuous_conj.comp_continuousOn (g.2.1 i).continuousOn))
      (isClosed_tsupport _).isCompact (P.subordinate i) fun z _ hz => ?_
    simp [image_eq_zero_of_notMem_tsupport hz]
  have := integral_im hint
  simp only [RCLike.im_to_complex] at this
  rw [← this]
  refine setIntegral_congr_fun (S.chart i).open_target.measurableSet fun z _ => ?_
  change _ * cw (reMulCLM (f.1 i z)) (reMulCLM (g.1 i z)) = _
  rw [cw_reMulCLM, mul_assoc]
  simp [Complex.mul_im]

end ArithCoh.Theta
