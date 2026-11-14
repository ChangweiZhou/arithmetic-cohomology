module

public import RequestProject.Jorgenson.JoLu.ScalarNeckSplit
public import RequestProject.Jorgenson.JoLu.ScalarNeckDefectMode
public import RequestProject.Jorgenson.JoLu.ScalarCoercForms
public import RequestProject.Jorgenson.JoLu.ScalarConjForm
public import RequestProject.Jorgenson.JoLu.ScalarCapDtN
public import RequestProject.Jorgenson.JoLu.ScalarInfGate

/-!
# R3e, 4-mode constant block: the neck residual at matched radii

The inputs of `ScalarNeck.scalarConstNeckResidual_of_defect` are discharged for matched radii
with `Lcap → ∞`, and the residual is proved:

* **`qform_le_of_R_le`** (abstract): `⟪R'(λ)φ, φ⟫ ≤ k ⟪R(λ)φ, φ⟫ + c(λ) ‖φ‖²` for small `λ`
  with `c(λ) → 0` gives `Q_R(x, y) ≤ k Q_{R'}(x, y)` for the limiting quadratic forms
  `Q(x, y) = D_{xg+yh}(0⁺)` (Cauchy–Schwarz for `R'⁻¹` and `λ → 0`);
* `capOutside_R_eq`: the capped exteriors at two cap lengths have the same DtN map (both are
  `sU τ`-conjugate to one matched fibre exterior); `capped_R_eq`: `R_C = R_ext + scInnerDtN`;
* **`capped_coercive_all`**: `(π/4) ‖Qφ‖² ≤ ⟪R_C(λ)φ, φ⟫` for every trace `φ`;
* **`capped_compare`**: two capped forms of one base compare with
  `k = 1 + 8(e^{−2T} + e^{−2T'})` and `c(λ) = (π/2) capDtN(√(4λ), T', b'₀(λ)) → 0`;
* **`defect_upper`**, **`defect_lower`**: the neck defect against the cap pair at matched radii,
  `η = 8 (2e^{−ℓ} + 4e^{−2T})`, `a = π/(2ℓ)`, `b(λ) = 2πλℓ + π√λ`;
* **`scalarConstNeckResidual_matched`**: `ScalarConstNeckResidual D` for every
  `D : ScalarCutData p` with `MatchedRadii D` and `Lcap → ∞` (connected surfaces).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Manifold
open Set Filter Topology
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarAssembly
open ArithCoh.Jorgenson.JoLu.ScalarCut ArithCoh.Jorgenson.JoLu.ScalarFour
open ArithCoh.Jorgenson.JoLu.ScalarLim ArithCoh.Jorgenson.JoLu.ScalarExtIso
open ArithCoh.Jorgenson.JoLu.ScalarCmp ArithCoh.Jorgenson.JoLu.ScalarZero
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarCapMode
open ArithCoh.Jorgenson.JoLu.ScalarCoerc ArithCoh.Jorgenson.JoLu.ScalarNeck
open ArithCoh.Jorgenson.JoLu.ScalarNeckDefect

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarNeckDefect

/-! ### The limiting quadratic forms under a form comparison -/

section Abstract

variable {V B W V' W' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']

/-- `⟪w, ψ⟫² ≤ ⟪w, R⁻¹ w⟫ ⟪R ψ, ψ⟫` (Cauchy–Schwarz for `R⁻¹`, from the variational principle). -/
theorem inner_sq_le_ntd_mul (F : ClosedForm V B W) {lam : ℝ} (hlam : 0 < lam) (w ψ : B) :
    ⟪w, ψ⟫_ℝ ^ 2 ≤ ⟪w, ntd F hlam w⟫_ℝ * ⟪F.R lam ψ, ψ⟫_ℝ := by
  have hq : ∀ t : ℝ, 0 ≤ ⟪F.R lam ψ, ψ⟫_ℝ * (t * t) + (-2 * ⟪w, ψ⟫_ℝ) * t +
      ⟪w, ntd F hlam w⟫_ℝ := by
    intro t
    have h := variational_ntd F hlam w (t • ψ)
    rw [inner_smul_right, map_smul, inner_smul_left, inner_smul_right] at h
    simp only [RCLike.conj_to_real] at h
    nlinarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith

/-- **The limiting quadratic forms under a form comparison**: if
`⟪R'(λ)φ, φ⟫ ≤ k ⟪R(λ)φ, φ⟫ + c(λ) ‖φ‖²` for all small `λ > 0` with `c(λ) → 0`, then
`Q_R(x, y) ≤ k Q_{R'}(x, y)`. -/
theorem qform_le_of_R_le {F : ClosedForm V B W} {F' : ClosedForm V' B W'} {e : Fin 4 → B}
    (Y : ZeroModeData4 F e) (Y' : ZeroModeData4 F' e) (hT : Y.T = T₀) (hT' : Y'.T = T₀)
    {k : ℝ} (hk : 0 ≤ k) {c : ℝ → ℝ} (hc : Tendsto c (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ, ⟪F'.R lam φ, φ⟫_ℝ ≤ k * ⟪F.R lam φ, φ⟫_ℝ + c lam * ‖φ‖ ^ 2)
    (x y : ℝ) : qform Y x y ≤ k * qform Y' x y := by
  set w := wv e x y
  set Q := qform Y x y
  set Q' := qform Y' x y
  set Bd := ntdBound Y x y
  have hF := tendsto_ntd_wv Y hT x y
  have hF' := tendsto_ntd_wv Y' hT' x y
  have hQ0 : 0 ≤ Q := by
    refine ge_of_tendsto hF ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [dif_pos hlam]; exact inner_ntd_nonneg F hlam _
  have hQ'0 : 0 ≤ Q' := by
    refine ge_of_tendsto hF' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [dif_pos hlam]; exact inner_ntd_nonneg F' hlam _
  have hl : Tendsto (fun lam => (if h : 0 < lam then ⟪w, ntd F h w⟫_ℝ else 0) ^ 2) (𝓝[>] 0)
      (𝓝 (Q ^ 2)) := hF.pow 2
  have hr : Tendsto (fun lam => Q' * (k * (if h : 0 < lam then ⟪w, ntd F h w⟫_ℝ else 0) +
      |c lam| * Bd ^ 2)) (𝓝[>] 0) (𝓝 (Q' * (k * Q + 0 * Bd ^ 2))) :=
    tendsto_const_nhds.mul ((hF.const_mul k).add ((by simpa using hc.abs :
      Tendsto (fun lam => |c lam|) (𝓝[>] 0) (𝓝 0)).mul_const _))
  have hle := le_of_tendsto_of_tendsto hl hr (by
    filter_upwards [h, self_mem_nhdsWithin] with lam hlam' (hlam : 0 < lam)
    rw [dif_pos hlam]
    set ψ := ntd F hlam w
    have h1 := inner_sq_le_ntd_mul F' hlam w ψ
    have h2 := hlam' ψ
    rw [inner_R_ntd] at h2
    have h3 := ntd_wv_le Y' hlam hT' x y
    have h4 := inner_ntd_nonneg F' hlam w
    have h5 := inner_R_nonneg F' hlam ψ
    have h6 := norm_ntd_wv_le Y hlam hT x y
    have h7 : ‖ψ‖ ^ 2 ≤ Bd ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    have h8 : c lam * ‖ψ‖ ^ 2 ≤ |c lam| * Bd ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h7 (abs_nonneg _))
    have h9 : ⟪F'.R lam ψ, ψ⟫_ℝ ≤ k * ⟪w, ψ⟫_ℝ + |c lam| * Bd ^ 2 := by linarith
    calc ⟪w, ψ⟫_ℝ ^ 2 ≤ ⟪w, ntd F' hlam w⟫_ℝ * ⟪F'.R lam ψ, ψ⟫_ℝ := h1
      _ ≤ Q' * ⟪F'.R lam ψ, ψ⟫_ℝ := mul_le_mul_of_nonneg_right h3 h5
      _ ≤ Q' * (k * ⟪w, ψ⟫_ℝ + |c lam| * Bd ^ 2) := mul_le_mul_of_nonneg_left h9 hQ'0)
  rw [zero_mul, add_zero] at hle
  have hkQ : 0 ≤ k * Q' := mul_nonneg hk hQ'0
  by_contra hcon
  push_neg at hcon
  nlinarith

end Abstract

/-! ### Traces: `sU`, the projections, and `g, h` -/

section Trace

theorem conjL_symm_conjL' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] E) : conjL U.symm (conjL U T) = T := by
  ext x; simp [conjL]

theorem sU_compl_proj (τ : Parameter) (φ : TwoCircleTraceSpace) :
    (1 - proj constFrame) (sU τ φ) = sU τ ((1 - proj constFrame) φ) := by
  have h := congrArg (fun T => T (sU τ φ)) (conjL_sU_proj_constFrame τ)
  simp only [conjL, ContinuousLinearMap.comp_apply] at h
  have e : (uLinv (sU τ)) (sU τ φ) = φ := by show (sU τ).symm (sU τ φ) = φ; simp
  rw [e] at h
  change sU τ (proj constFrame φ) = proj constFrame (sU τ φ) at h
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, map_sub, h]
  rfl

theorem norm_compl_proj_sU (τ : Parameter) (φ : TwoCircleTraceSpace) :
    ‖(1 - proj constFrame) (sU τ φ)‖ = ‖(1 - proj constFrame) φ‖ := by
  rw [sU_compl_proj, LinearIsometryEquiv.norm_map]

theorem inner_gvec_eq (ψ : TwoCircleTraceSpace) :
    ⟪gvec constVec4, ψ⟫_ℝ = (down ψ.snd 0).re - (down ψ.fst 0).re := by
  rw [gvec, inner_sub_left, ScalarInf.constVec4_eq, ScalarInf.constVec4_eq]
  have e1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := by decide
  have e0 : (Equiv.swap (1 : Fin 4) 2) 0 = 0 := by decide
  rw [e1, e0]
  show ⟪twoInr (modeVec 0 1), ψ⟫_ℝ - ⟪twoInl (modeVec 0 1), ψ⟫_ℝ = _
  rw [inner_twoInr, inner_twoInl, inner_modeVec_one, inner_modeVec_one]

theorem inner_hvec_eq (ψ : TwoCircleTraceSpace) :
    ⟪hvec constVec4, ψ⟫_ℝ = (down ψ.snd 0).im - (down ψ.fst 0).im := by
  rw [hvec, inner_sub_left, ScalarInf.constVec4_eq, ScalarInf.constVec4_eq]
  have e1 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
  have e0 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := by decide
  rw [e1, e0]
  show ⟪twoInr (modeVec 0 Complex.I), ψ⟫_ℝ - ⟪twoInl (modeVec 0 Complex.I), ψ⟫_ℝ = _
  rw [inner_twoInr, inner_twoInl, inner_modeVec_I, inner_modeVec_I]

theorem normSq_zero_sub_eq (ψ : TwoCircleTraceSpace) :
    Complex.normSq (down ψ.fst 0 - down ψ.snd 0) =
      ⟪gvec constVec4, ψ⟫_ℝ ^ 2 + ⟪hvec constVec4, ψ⟫_ℝ ^ 2 := by
  rw [inner_gvec_eq, inner_hvec_eq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

theorem inner_gvec_sU (τ : Parameter) (φ : TwoCircleTraceSpace) :
    ⟪gvec constVec4, sU τ φ⟫_ℝ ^ 2 = ⟪gvec constVec4, φ⟫_ℝ ^ 2 := by
  have h := inner_wv_U (σ := -1) (by norm_num) (sU_wv τ) 1 0 φ
  have e : wv constVec4 1 0 = gvec constVec4 := by simp [wv]
  rw [e] at h
  rw [h]; ring

theorem inner_hvec_sU (τ : Parameter) (φ : TwoCircleTraceSpace) :
    ⟪hvec constVec4, sU τ φ⟫_ℝ ^ 2 = ⟪hvec constVec4, φ⟫_ℝ ^ 2 := by
  have h := inner_wv_U (σ := -1) (by norm_num) (sU_wv τ) 0 1 φ
  have e : wv constVec4 0 1 = hvec constVec4 := by simp [wv]
  rw [e] at h
  rw [h]; ring

end Trace

/-! ### The scalar capped forms of one base -/

section Base

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  {r₀ : ℝ} (hr₂ : r₀ < 1 / 4)

include hfirst hsecond in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The capped exterior does not depend on the cap length**: through one matched fibre
exterior, `R_ext(L') = R_ext(L)`. -/
theorem capOutside_R_eq {L L' : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀)
    (hr₁' : Real.sqrt 2 * capRadius L' < r₀) {τ : Parameter} {ρ₁ ρ₂ : ℝ}
    (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
    (e₂' : ρ₂ = r₀) (e₁' : ‖τ.value‖ / ρ₁ = r₀) (t : ℝ) :
    (scalarCapOutside B S hcharts A e₁ e₂ he₁ he₂ L' hr₁' hr₂
        (CitedInputs.basePartition S hcharts A)).R t =
      (scalarCapOutside B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
        (CitedInputs.basePartition S hcharts A)).R t := by
  have I := scalarExtTraceIso B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ hr₁ hr₂
    e₂' e₁'
  have I' := scalarExtTraceIso B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L' h₁ h₁₂ h₂ hr₁' hr₂
    e₂' e₁'
  have h := congrArg (conjL (sU τ).symm) ((I'.R_eq_conjL t).symm.trans (I.R_eq_conjL t))
  rwa [conjL_symm_conjL', conjL_symm_conjL'] at h

set_option maxHeartbeats 4000000 in
/-- `R_C = R_ext + scInnerDtN`. -/
theorem capped_R_eq (L : ℝ) (hr₁ : Real.sqrt 2 * capRadius L < r₀) {μ : ℝ} (hμ : 0 < μ) :
    (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).R μ =
      (scalarCapOutside B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
        (CitedInputs.basePartition S hcharts A)).R μ +
      scInnerDtN (capCutLength L r₀) μ (scRobin (capRadius_pos L) μ)
        (scRobin (capRadius_pos L) μ) := by
  have hc := (scalarCapSplitting B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).R_eq hμ
  rw [KerClosedForm.ofClosedForm_R] at hc
  rw [hc, ScalarCapDtN.scalarCapPairDtNIdentity B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ μ hμ]

set_option maxHeartbeats 4000000 in
/-- **Coercivity off the constants for every trace**: `(π/4) ‖Qφ‖² ≤ ⟪R_C(μ) φ, φ⟫`. -/
theorem capped_coercive_all (L : ℝ) (hr₁ : Real.sqrt 2 * capRadius L < r₀)
    (hT : 1 ≤ capCutLength L r₀) {μ : ℝ} (hμ : 0 < μ) (φ : TwoCircleTraceSpace) :
    π / 4 * ‖(1 - proj constFrame) φ‖ ^ 2 ≤
      ⟪(scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).R μ φ, φ⟫_ℝ :=
  perp_coercive_all hμ hT (fun n => scRobin_nonneg _ _ n)
    (capped_R_eq B S hcharts A e₁ e₂ he₁ he₂ hr₂ L hr₁ hμ)
    (KerClosedForm.inner_R_self_nonneg _
      (scalarCapOutside_q_nonneg B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) hμ)
    ((ScalarConj.scalarCappedFormConj B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).inner_R_traceConj_le
      hμ) φ

include hfirst hsecond in
set_option maxHeartbeats 4000000 in
/-- **Comparison of two capped forms of one base** (cut lengths `T, T' ≥ 1`). -/
theorem capped_compare {L L' : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀)
    (hr₁' : Real.sqrt 2 * capRadius L' < r₀) (hT : 1 ≤ capCutLength L r₀)
    (hT' : 1 ≤ capCutLength L' r₀) {τ : Parameter} {ρ₁ ρ₂ : ℝ}
    (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
    (e₂' : ρ₂ = r₀) (e₁' : ‖τ.value‖ / ρ₁ = r₀) {μ : ℝ} (hμ : 0 < μ) (φ : TwoCircleTraceSpace) :
    ⟪(scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L' hr₁' hr₂).R μ φ, φ⟫_ℝ ≤
      (1 + 8 * (Real.exp (-(2 * capCutLength L r₀)) + Real.exp (-(2 * capCutLength L' r₀)))) *
        ⟪(scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).R μ φ, φ⟫_ℝ +
      π / 2 * capDtN (collarKappa 0 μ) (capCutLength L' r₀) (scRobin (capRadius_pos L') μ 0) *
        ‖φ‖ ^ 2 := by
  have hco := capped_coercive_all B S hcharts A e₁ e₂ he₁ he₂ hr₂ L hr₁ hT hμ φ
  rw [capped_R_eq B S hcharts A e₁ e₂ he₁ he₂ hr₂ L' hr₁' hμ,
    capOutside_R_eq B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ hr₂ hr₁ hr₁' h₁ h₁₂ h₂ e₂' e₁' μ]
  rw [capped_R_eq B S hcharts A e₁ e₂ he₁ he₂ hr₂ L hr₁ hμ] at hco ⊢
  simp only [ContinuousLinearMap.add_apply, inner_add_left] at hco ⊢
  have hsub := scInnerDtN_sub_le hμ hT hT' (fun n => scRobin_nonneg (capRadius_pos L) μ n)
    (fun n => scRobin_nonneg (capRadius_pos L') μ n) φ
  set e := Real.exp (-(2 * capCutLength L r₀)) + Real.exp (-(2 * capCutLength L' r₀))
  have he : 0 ≤ e := by positivity
  have h8 := mul_le_mul_of_nonneg_left hco (by positivity : (0 : ℝ) ≤ 8 * e)
  have hpi := Real.pi_pos
  nlinarith

set_option maxHeartbeats 4000000 in
/-- The neck defect against the scalar cap pair in mode form. -/
theorem defect_eq (L : ℝ) (hr₁ : Real.sqrt 2 * capRadius L < r₀) (τ : Parameter) (ℓ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (φ : TwoCircleTraceSpace) :
    2 * π * ⟪annulusDtNOp 0 μ ℓ (sU τ φ), sU τ φ⟫_ℝ -
        ⟪(scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
          (CitedInputs.basePartition S hcharts A)).R μ φ, φ⟫_ℝ =
      2 * π * neckModeDefect μ ℓ (capCutLength L r₀) (scRobin (capRadius_pos L) μ) (sU τ φ) := by
  rw [ScalarCapDtN.scalarCapPairDtNIdentity B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ μ hμ]
  rw [← inner_conjL_apply (sU τ) (scInnerDtN (capCutLength L r₀) μ (scRobin (capRadius_pos L) μ)
      (scRobin (capRadius_pos L) μ)) φ]
  have hc : conjL (sU τ) (scInnerDtN (capCutLength L r₀) μ (scRobin (capRadius_pos L) μ)
      (scRobin (capRadius_pos L) μ)) = (2 * π) • modeBlockOp (scFibreEntry (capCutLength L r₀) μ
        (scRobin (capRadius_pos L) μ) (scRobin (capRadius_pos L) μ)) :=
    conjL_scInnerDtN (norm_phase₀ τ) ExteriorTransfer.norm_one_phase _ _ _ _
  rw [hc, neckModeDefect, annulusDtNOp_eq_modeBlockOp, ContinuousLinearMap.smul_apply,
    real_inner_smul_left]
  ring

set_option maxHeartbeats 4000000 in
/-- **Upper bound of the neck defect** (`ℓ, T ≥ 1`). -/
theorem defect_upper (L : ℝ) (hr₁ : Real.sqrt 2 * capRadius L < r₀)
    (hT : 1 ≤ capCutLength L r₀) (τ : Parameter) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {μ : ℝ} (hμ : 0 < μ)
    (φ : TwoCircleTraceSpace) :
    2 * π * ⟪annulusDtNOp 0 μ ℓ (sU τ φ), sU τ φ⟫_ℝ -
        ⟪(scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
          (CitedInputs.basePartition S hcharts A)).R μ φ, φ⟫_ℝ ≤
      8 * neckEpsPerp ℓ (capCutLength L r₀) *
          ⟪(scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).R μ φ, φ⟫_ℝ +
        π / (2 * ℓ) * (⟪gvec constVec4, φ⟫_ℝ ^ 2 + ⟪hvec constVec4, φ⟫_ℝ ^ 2) +
        2 * π * μ * ℓ * ‖φ‖ ^ 2 := by
  rw [defect_eq B S hcharts A e₁ e₂ he₁ he₂ hr₂ L hr₁ τ ℓ hμ φ]
  have h := neck_mode_upper hμ hℓ hT (fun n => scRobin_nonneg (capRadius_pos L) μ n) (sU τ φ)
  rw [norm_compl_proj_sU, LinearIsometryEquiv.norm_map, normSq_zero_sub_eq, inner_gvec_sU,
    inner_hvec_sU] at h
  have hco := capped_coercive_all B S hcharts A e₁ e₂ he₁ he₂ hr₂ L hr₁ hT hμ φ
  set ε := neckEpsPerp ℓ (capCutLength L r₀)
  have hε : 0 ≤ ε := neckEpsPerp_nonneg _ _
  have h8 := mul_le_mul_of_nonneg_left hco (by positivity : (0 : ℝ) ≤ 8 * ε)
  have hpi := Real.pi_pos
  have e : 2 * π * ((⟪gvec constVec4, φ⟫_ℝ ^ 2 + ⟪hvec constVec4, φ⟫_ℝ ^ 2) / (4 * ℓ)) =
      π / (2 * ℓ) * (⟪gvec constVec4, φ⟫_ℝ ^ 2 + ⟪hvec constVec4, φ⟫_ℝ ^ 2) := by
    field_simp; ring
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **Lower bound of the neck defect** (`ℓ, T ≥ 1`). -/
theorem defect_lower (L : ℝ) (hr₁ : Real.sqrt 2 * capRadius L < r₀)
    (hT : 1 ≤ capCutLength L r₀) (τ : Parameter) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) {μ : ℝ} (hμ : 0 < μ)
    (φ : TwoCircleTraceSpace) :
    -(8 * neckEpsPerp ℓ (capCutLength L r₀) *
          ⟪(scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).R μ φ, φ⟫_ℝ) -
        π / 2 * capDtN (collarKappa 0 μ) (capCutLength L r₀) (scRobin (capRadius_pos L) μ 0) *
          ‖φ‖ ^ 2 ≤
      2 * π * ⟪annulusDtNOp 0 μ ℓ (sU τ φ), sU τ φ⟫_ℝ -
        ⟪(scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂
          (CitedInputs.basePartition S hcharts A)).R μ φ, φ⟫_ℝ := by
  rw [defect_eq B S hcharts A e₁ e₂ he₁ he₂ hr₂ L hr₁ τ ℓ hμ φ]
  have h := neck_mode_lower hμ hℓ hT (fun n => scRobin_nonneg (capRadius_pos L) μ n) (sU τ φ)
  rw [norm_compl_proj_sU, LinearIsometryEquiv.norm_map] at h
  have hco := capped_coercive_all B S hcharts A e₁ e₂ he₁ he₂ hr₂ L hr₁ hT hμ φ
  set ε := neckEpsPerp ℓ (capCutLength L r₀)
  have hε : 0 ≤ ε := neckEpsPerp_nonneg _ _
  have h8 := mul_le_mul_of_nonneg_left hco (by positivity : (0 : ℝ) ≤ 8 * ε)
  have hpi := Real.pi_pos
  nlinarith

theorem tendsto_sqrt_four_mul :
    Tendsto (fun lam : ℝ => π / 2 * Real.sqrt (4 * lam)) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous fun lam : ℝ => π / 2 * Real.sqrt (4 * lam) := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

theorem tendsto_capZero {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    Tendsto (fun lam => π / 2 * capDtN (collarKappa 0 lam) T (scRobin hδ lam 0)) (𝓝[>] 0)
      (𝓝 0) := by
  have hev := eventually_capDtN_zero_le hδ hT
  refine squeeze_zero' ?_ ?_ tendsto_sqrt_four_mul
  · filter_upwards [hev] with lam h
    exact mul_nonneg (by positivity) h.1
  · filter_upwards [hev] with lam h
    exact mul_le_mul_of_nonneg_left h.2 (by positivity)

include hfirst hsecond in
set_option maxHeartbeats 4000000 in
/-- **The capped-base resistances are bounded uniformly in the cap length**, hence
`a_m (D_g^c(0⁺) + D_h^c(0⁺)) → 0` for any `a_m → 0`, `a_m ≥ 0`. -/
theorem member_hθ (Lcap : ℕ → ℝ) (hr₁ : ∀ m, Real.sqrt 2 * capRadius (Lcap m) < r₀)
    (τ : ℕ → Parameter) (ρ₁ ρ₂ : ℕ → ℝ) (h₁ : ∀ m, 4 * ‖(τ m).value‖ < ρ₁ m)
    (h₁₂ : ∀ m, ρ₁ m < ρ₂ m) (h₂ : ∀ m, ρ₂ m < 1 / 4) (e₂' : ∀ m, ρ₂ m = r₀)
    (e₁' : ∀ m, ‖(τ m).value‖ / ρ₁ m = r₀)
    (Y : ∀ m, ZeroModeData4 (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ (Lcap m) (hr₁ m) hr₂)
      constVec4) (hY : ∀ m, (Y m).T = T₀)
    (hT : Tendsto (fun m => capCutLength (Lcap m) r₀) atTop atTop)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha0 : ∀ m, 0 ≤ a m) :
    Tendsto (fun m => a m * ((Y m).D0v ((Y m).ψ 1) + (Y m).D0v ((Y m).ψ 3))) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.eventually_ge_atTop 1)
  set K := (Y N).D0v ((Y N).ψ 1) + (Y N).D0v ((Y N).ψ 3)
  have hbd : ∀ m, N ≤ m → (Y m).D0v ((Y m).ψ 1) + (Y m).D0v ((Y m).ψ 3) ≤ 17 * K := by
    intro m hm
    set k := 1 + 8 * (Real.exp (-(2 * capCutLength (Lcap m) r₀)) +
      Real.exp (-(2 * capCutLength (Lcap N) r₀)))
    have hk0 : 0 ≤ k := by positivity
    have hk17 : k ≤ 17 := by
      have h1 : Real.exp (-(2 * capCutLength (Lcap m) r₀)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith [hN m hm])
      have h2 : Real.exp (-(2 * capCutLength (Lcap N) r₀)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by linarith [hN N le_rfl])
      linarith
    have hcmp : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ,
        ⟪(scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ (Lcap N) (hr₁ N) hr₂).R lam φ, φ⟫_ℝ ≤
          k * ⟪(scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ (Lcap m) (hr₁ m) hr₂).R lam φ,
            φ⟫_ℝ + π / 2 * capDtN (collarKappa 0 lam) (capCutLength (Lcap N) r₀)
              (scRobin (capRadius_pos (Lcap N)) lam 0) * ‖φ‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam) φ
      exact capped_compare B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ hr₂ (hr₁ m) (hr₁ N)
        (hN m hm) (hN N le_rfl) (h₁ m) (h₁₂ m) (h₂ m) (e₂' m) (e₁' m) hlam φ
    have hc := tendsto_capZero (capRadius_pos (Lcap N))
      (by linarith [hN N le_rfl] : (0 : ℝ) < capCutLength (Lcap N) r₀)
    have hg := qform_le_of_R_le (Y m) (Y N) (hY m) (hY N) hk0 hc hcmp 1 0
    have hh := qform_le_of_R_le (Y m) (Y N) (hY m) (hY N) hk0 hc hcmp 0 1
    simp only [qform] at hg hh
    norm_num at hg hh
    have hK0 : 0 ≤ K := add_nonneg ((Y N).D0v_ψ₁_pos orthonormal_constVec4).le
      (D0v_ψ₃_pos (Y N) orthonormal_constVec4).le
    nlinarith
  have hpos : ∀ m, 0 ≤ (Y m).D0v ((Y m).ψ 1) + (Y m).D0v ((Y m).ψ 3) := fun m =>
    add_nonneg ((Y m).D0v_ψ₁_pos orthonormal_constVec4).le
      (D0v_ψ₃_pos (Y m) orthonormal_constVec4).le
  have hlim : Tendsto (fun m => a m * (17 * K)) atTop (𝓝 0) := by
    simpa using ha.mul_const (17 * K)
  refine squeeze_zero' (Eventually.of_forall fun m => mul_nonneg (ha0 m) (hpos m)) ?_ hlim
  filter_upwards [eventually_ge_atTop N] with m hm
  exact mul_le_mul_of_nonneg_left (hbd m hm) (ha0 m)

end Base

/-! ### The pair -/

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀} (D : ScalarCutData p)

/-- The cut length `T_m = capCutLength (Lcap m) r₀`. -/
abbrev cutLength (m : ℕ) : ℝ := capCutLength (D.Lcap m) D.r₀

/-- `η_m = 8 (2e^{−ℓ_m} + 4e^{−2T_m})`. -/
def neckEta (m : ℕ) : ℝ := 8 * neckEpsPerp (neckLength D m) (cutLength D m)

/-- `a_m = π/(2ℓ_m)`. -/
def neckA (m : ℕ) : ℝ := π / (2 * neckLength D m)

/-- `b_m(λ) = 2πλℓ_m + (π/2)√(4λ)`. -/
def neckB (m : ℕ) (lam : ℝ) : ℝ := 2 * π * lam * neckLength D m + π / 2 * Real.sqrt (4 * lam)

theorem tendsto_neckB (m : ℕ) : Tendsto (neckB D m) (𝓝[>] 0) (𝓝 0) := by
  have : Continuous (neckB D m) := by unfold neckB; fun_prop
  simpa [neckB] using (this.tendsto 0).mono_left nhdsWithin_le_nhds

theorem matched_lengths (hD : MatchedRadii D) (hL : Tendsto D.Lcap atTop atTop) :
    Tendsto (neckLength D) atTop atTop ∧ Tendsto (cutLength D) atTop atTop := by
  have hr : 0 < D.r₀ := (sqrt_two_mul_capRadius_pos (D.Lcap 0)).trans (D.hr₁ 0)
  refine matched_lengths_tendsto D (fun m => (hD m).1) (fun m => ?_) p.τ_tendsto hL
  have h1 := (hD m).2
  have hρ : 0 < D.ρ₁ m := lt_of_le_of_lt (by positivity) (D.hρ₁ m)
  rw [div_eq_iff hρ.ne'] at h1
  rw [eq_div_iff hr.ne', h1]; ring

theorem tendsto_neckEta (hD : MatchedRadii D) (hL : Tendsto D.Lcap atTop atTop) :
    Tendsto (neckEta D) atTop (𝓝 0) := by
  obtain ⟨hℓ, hT⟩ := matched_lengths D hD hL
  have h1 : Tendsto (fun m => Real.exp (-neckLength D m)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hℓ)
  have h2 : Tendsto (fun m => Real.exp (-(2 * cutLength D m))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hT.const_mul_atTop two_pos))
  have := ((h1.const_mul 2).add (h2.const_mul 4)).const_mul 8
  simpa [neckEta, neckEpsPerp] using this

theorem tendsto_neckA (hD : MatchedRadii D) (hL : Tendsto D.Lcap atTop atTop) :
    Tendsto (neckA D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((matched_lengths D hD hL).1.const_mul_atTop two_pos)

set_option maxHeartbeats 4000000 in
theorem neck_hup₁ {m : ℕ} (hℓ : 1 ≤ neckLength D m) (hT : 1 ≤ cutLength D m) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ, neckDefect₁ D m lam φ ≤
      neckEta D m * ⟪(D.C₁ m).R lam φ, φ⟫_ℝ +
        neckA D m * (⟪gvec constVec4, φ⟫_ℝ ^ 2 + ⟪hvec constVec4, φ⟫_ℝ ^ 2) +
        neckB D m lam * ‖φ‖ ^ 2 := by
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam) φ
  have h := defect_upper p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ D.hr₂ (D.Lcap m)
    (D.hr₁ m) hT (p.τ m) hℓ hlam φ
  have h2 : 0 ≤ π / 2 * Real.sqrt (4 * lam) * ‖φ‖ ^ 2 := by positivity
  unfold neckDefect₁ neckEta neckA neckB
  nlinarith

set_option maxHeartbeats 4000000 in
theorem neck_hup₀ {m : ℕ} (hℓ : 1 ≤ neckLength D m) (hT : 1 ≤ cutLength D m) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ, neckDefect₀ D m lam φ ≤
      neckEta D m * ⟪(D.C₀ m).R lam φ, φ⟫_ℝ +
        neckA D m * (⟪gvec constVec4, φ⟫_ℝ ^ 2 + ⟪hvec constVec4, φ⟫_ℝ ^ 2) +
        neckB D m lam * ‖φ‖ ^ 2 := by
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam) φ
  have h := defect_upper p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ D.hr₂ (D.Lcap m)
    (D.hr₁ m) hT (p.τ m) hℓ hlam φ
  have h2 : 0 ≤ π / 2 * Real.sqrt (4 * lam) * ‖φ‖ ^ 2 := by positivity
  unfold neckDefect₀ neckEta neckA neckB
  nlinarith

set_option maxHeartbeats 4000000 in
theorem neck_hlo₁ {m : ℕ} (hℓ : 1 ≤ neckLength D m) (hT : 1 ≤ cutLength D m) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ,
      -(neckEta D m * ⟪(D.C₁ m).R lam φ, φ⟫_ℝ) - neckB D m lam * ‖φ‖ ^ 2 ≤
        neckDefect₁ D m lam φ := by
  filter_upwards [self_mem_nhdsWithin, eventually_capDtN_zero_le (capRadius_pos (D.Lcap m))
    (by linarith : (0 : ℝ) < cutLength D m)] with lam (hlam : 0 < lam) hβ φ
  have h := defect_lower p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ D.hr₂ (D.Lcap m)
    (D.hr₁ m) hT (p.τ m) hℓ hlam φ
  have h2 : π / 2 * capDtN (collarKappa 0 lam) (cutLength D m)
      (scRobin (capRadius_pos (D.Lcap m)) lam 0) * ‖φ‖ ^ 2 ≤
      π / 2 * Real.sqrt (4 * lam) * ‖φ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ.2 (by positivity)) (sq_nonneg _)
  have h3 : 0 ≤ 2 * π * lam * neckLength D m * ‖φ‖ ^ 2 := by
    have := Real.pi_pos; have : (0 : ℝ) ≤ neckLength D m := by linarith
    positivity
  unfold neckDefect₁ neckEta neckB
  nlinarith

set_option maxHeartbeats 4000000 in
theorem neck_hlo₀ {m : ℕ} (hℓ : 1 ≤ neckLength D m) (hT : 1 ≤ cutLength D m) :
    ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ,
      -(neckEta D m * ⟪(D.C₀ m).R lam φ, φ⟫_ℝ) - neckB D m lam * ‖φ‖ ^ 2 ≤
        neckDefect₀ D m lam φ := by
  filter_upwards [self_mem_nhdsWithin, eventually_capDtN_zero_le (capRadius_pos (D.Lcap m))
    (by linarith : (0 : ℝ) < cutLength D m)] with lam (hlam : 0 < lam) hβ φ
  have h := defect_lower p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ D.hr₂ (D.Lcap m)
    (D.hr₁ m) hT (p.τ m) hℓ hlam φ
  have h2 : π / 2 * capDtN (collarKappa 0 lam) (cutLength D m)
      (scRobin (capRadius_pos (D.Lcap m)) lam 0) * ‖φ‖ ^ 2 ≤
      π / 2 * Real.sqrt (4 * lam) * ‖φ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ.2 (by positivity)) (sq_nonneg _)
  have h3 : 0 ≤ 2 * π * lam * neckLength D m * ‖φ‖ ^ 2 := by
    have := Real.pi_pos; have : (0 : ℝ) ≤ neckLength D m := by linarith
    positivity
  unfold neckDefect₀ neckEta neckB
  nlinarith

theorem neckLength_pos (m : ℕ) : 0 < neckLength D m := by
  have hρ : 0 < D.ρ₁ m := lt_of_le_of_lt (by positivity) (D.hρ₁ m)
  exact Real.log_pos ((one_lt_div hρ).2 (D.hρ₁₂ m))

theorem neckA_nonneg (m : ℕ) : 0 ≤ neckA D m :=
  div_nonneg Real.pi_pos.le (by linarith [neckLength_pos D m])

theorem neckEta_nonneg (m : ℕ) : 0 ≤ neckEta D m :=
  mul_nonneg (by norm_num) (neckEpsPerp_nonneg _ _)

/-- `tendsto_log_sub_log_of_rel` with the relative bound only for `m ≥ N`. -/
theorem tendsto_log_sub_log_of_rel_ev {x y ε : ℕ → ℝ} (hx : ∀ m, 0 < x m) (hy : ∀ m, 0 < y m)
    (hε : Tendsto ε atTop (𝓝 0)) (N : ℕ) (h : ∀ m, N ≤ m → |x m - y m| ≤ ε m * y m) :
    Tendsto (fun m => Real.log (x m) - Real.log (y m)) atTop (𝓝 0) := by
  refine tendsto_log_sub_log_of_rel hx hy
    (ε := fun m => if N ≤ m then ε m else |x m - y m| / y m)
    (hε.congr' ?_) fun m => ?_
  · filter_upwards [eventually_ge_atTop N] with m hm
    simp [hm]
  · by_cases hm : N ≤ m
    · simp only [if_pos hm]; exact h m hm
    · simp only [if_neg hm]; rw [div_mul_cancel₀ _ (hy m).ne']

set_option maxHeartbeats 4000000 in
/-- **R3e, the 4-mode neck residual at matched radii**: for every `D : ScalarCutData p` with
matched radii (`ρ₂ m = r₀`, `|τ_m|/ρ₁ m = r₀`) and `Lcap m → ∞`, on connected surfaces, the
λ→0⁺ constant-block Gram determinants of the fibre and of the capped base have
`log Δ_f(0⁺) − log Δ_c(0⁺) → 0` for both members. -/
theorem scalarConstNeckResidual_matched (hD : MatchedRadii D)
    (hL : Tendsto D.Lcap atTop atTop) [ConnectedSpace X₁] [ConnectedSpace X₀] :
    ScalarConstNeckResidual D := by
  obtain ⟨hℓ, hT⟩ := matched_lengths D hD hL
  have hη := tendsto_neckEta D hD hL
  have hev : ∀ᶠ m in atTop, 1 ≤ neckLength D m ∧ 1 ≤ cutLength D m ∧ neckEta D m < 1 :=
    (hℓ.eventually_ge_atTop 1).and ((hT.eventually_ge_atTop 1).and
      (hη.eventually (gt_mem_nhds one_pos)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hθ₁ := member_hθ p.B₁ p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
    D.hr₂ D.Lcap D.hr₁ p.τ D.ρ₁ D.ρ₂ D.hρ₁ D.hρ₁₂ D.hρ₂ (fun m => (hD m).1) (fun m => (hD m).2)
    (fun m => (scalarConstZeroModes4 D).Y₁' m) (T_Y₁' D) hT (tendsto_neckA D hD hL)
    (neckA_nonneg D)
  have hθ₀ := member_hθ p.B₀ p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
    D.hr₂ D.Lcap D.hr₁ p.τ D.ρ₁ D.ρ₂ D.hρ₁ D.hρ₁₂ D.hρ₂ (fun m => (hD m).1) (fun m => (hD m).2)
    (fun m => (scalarConstZeroModes4 D).Y₀' m) (T_Y₀' D) hT (tendsto_neckA D hD hL)
    (neckA_nonneg D)
  refine ⟨?_, ?_⟩
  · refine tendsto_log_sub_log_of_rel_ev (fun m => ((scalarConstZeroModes4 D).Y₁ m).Δ0_pos
      orthonormal_constVec4) (fun m => ((scalarConstZeroModes4 D).Y₁' m).Δ0_pos
      orthonormal_constVec4) (tendsto_neckEps (θ := fun m =>
        neckTheta ((scalarConstZeroModes4 D).Y₁' m) (neckEta D m) (neckA D m))
        hη (by simpa [neckTheta] using hη.add hθ₁)) N fun m hm => ?_
    obtain ⟨h1, h2, h3⟩ := hN m hm
    exact abs_Δ0_sub_le_of_cmp _ _ orthonormal_constVec4 (T_Y₁ D m) (T_Y₁' D m)
      (neckEta_nonneg D m) h3 (neckA_nonneg D m)
      (neckFormCmp₁ D hD m (neckB D m) (tendsto_neckB D m) (neck_hup₁ D h1 h2) (neck_hlo₁ D h1 h2))
  · refine tendsto_log_sub_log_of_rel_ev (fun m => ((scalarConstZeroModes4 D).Y₀ m).Δ0_pos
      orthonormal_constVec4) (fun m => ((scalarConstZeroModes4 D).Y₀' m).Δ0_pos
      orthonormal_constVec4) (tendsto_neckEps (θ := fun m =>
        neckTheta ((scalarConstZeroModes4 D).Y₀' m) (neckEta D m) (neckA D m))
        hη (by simpa [neckTheta] using hη.add hθ₀)) N fun m hm => ?_
    obtain ⟨h1, h2, h3⟩ := hN m hm
    exact abs_Δ0_sub_le_of_cmp _ _ orthonormal_constVec4 (T_Y₀ D m) (T_Y₀' D m)
      (neckEta_nonneg D m) h3 (neckA_nonneg D m)
      (neckFormCmp₀ D hD m (neckB D m) (tendsto_neckB D m) (neck_hup₀ D h1 h2) (neck_hlo₀ D h1 h2))

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarNeckDefect
