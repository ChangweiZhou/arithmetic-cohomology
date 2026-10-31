module

public import RequestProject.Theta.Surface.DolbeaultChartAlgebra
public import RequestProject.Archimedean.ComplexFibreArakelovGenusTheta
public import RequestProject.Archimedean.ComplexFibreGlobalTransitions
public import RequestProject.Archimedean.ComplexFibreSmoothScalarFormalAdjoint

/-!
# D1–D3 on `X_σ`: the `(0,1)`-part of a real form on the partition atlas

`S = complexFibrePartitionHolAtlas C σ hSmooth P` is the finite frame-partition atlas of `X_σ`
(the atlas of `complexFibreAnalyticGenus_eq_theta_genus`). For a `C^∞` real form
`α : SmoothRealForm S`, `coherentOfReal α` is the coherent smooth `(0,1)`-form `α^{0,1}` of the
`X_σ` Dolbeault theory: in the global chart at `p` it is the pull-back of `α` from any partition
frame containing the point, projected to its `dz̄`-part (`antiCoef`). Independence of the frame
is the cocycle law of `α` plus the chain rule (`pullCov_indep`).

* `coherentOfReal_coefficient`: its coefficient in a partition frame chart is `antiCoef ∘ α`.
-/

@[expose] public noncomputable section

open Set Complex Filter
open scoped Topology ContDiff
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

namespace ArithCoh.Theta

/-! ### A generic chain rule for chart transitions -/

theorem transition_trans_eventuallyEq {X : Type*} [TopologicalSpace X]
    (e₁ e₂ e₃ : OpenPartialHomeomorph X ℂ) {z : ℂ} (hz : z ∈ (e₁.symm.trans e₂).source) :
    (e₁.symm.trans e₃ : ℂ → ℂ) =ᶠ[𝓝 z] (e₂.symm.trans e₃) ∘ (e₁.symm.trans e₂) := by
  filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds hz] with w hw
  change e₃ (e₁.symm w) = e₃ (e₂.symm (e₂ (e₁.symm w)))
  have h2 : e₁.symm w ∈ e₂.source := hw.2
  rw [e₂.left_inv h2]

theorem transition_trans_apply {X : Type*} [TopologicalSpace X]
    (e₁ e₂ e₃ : OpenPartialHomeomorph X ℂ) {z : ℂ} (hz : z ∈ (e₁.symm.trans e₂).source) :
    (e₂.symm.trans e₃) ((e₁.symm.trans e₂) z) = (e₁.symm.trans e₃) z :=
  (transition_trans_eventuallyEq e₁ e₂ e₃ hz).self_of_nhds.symm

theorem transition_trans_deriv {X : Type*} [TopologicalSpace X]
    (e₁ e₂ e₃ : OpenPartialHomeomorph X ℂ) {z : ℂ} (hz : z ∈ (e₁.symm.trans e₂).source)
    (h₁₂ : DifferentiableAt ℂ (e₁.symm.trans e₂) z)
    (h₂₃ : DifferentiableAt ℂ (e₂.symm.trans e₃) ((e₁.symm.trans e₂) z)) :
    deriv (e₁.symm.trans e₃) z =
      deriv (e₂.symm.trans e₃) ((e₁.symm.trans e₂) z) * deriv (e₁.symm.trans e₂) z := by
  rw [(transition_trans_eventuallyEq e₁ e₂ e₃ hz).deriv_eq]
  exact deriv_comp z h₂₃ h₁₂

theorem smul_one_comp_smul_one (a b : ℂ) :
    (a • (1 : ℂ →L[ℝ] ℂ)).comp (b • (1 : ℂ →L[ℝ] ℂ)) = (a * b) • (1 : ℂ →L[ℝ] ℂ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul]
  ring

theorem fderiv_eq_deriv_smul_one {T : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ T z) :
    fderiv ℝ T z = deriv T z • (1 : ℂ →L[ℝ] ℂ) := by
  rw [(h.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [mul_comm]

/-- `b ↦ form01 b` as an `ℝ`-linear map. -/
def form01CLM : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℂ) dbarz

theorem form01CLM_apply (b : ℂ) : form01CLM b = form01 b := rfl

/-! ### The X_σ setting -/

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "ψ" => complexFibreGlobalChartAt C σ hSmooth
local notation "Φ" => complexFibreLineFrameChart C σ hSmooth O

local instance dolbeaultXSigmaPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "SX" => complexFibrePartitionHolAtlas C σ hSmooth P

/-- Global-chart-to-frame transitions are holomorphic on their source. -/
theorem globalFrame_transition_analyticAt (p : ComplexRationalPoint C σ)
    (k : ComplexFibreLineFrameChartIndex C σ O) {z : ℂ}
    (hz : z ∈ ((ψ p).symm.trans (Φ k)).source) :
    AnalyticAt ℂ ((ψ p).symm.trans (Φ k)) z :=
  complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth p k.center z
    ⟨hz.1, ((complexFibreLineFrameChart_source C σ hSmooth O k).le hz.2).1⟩

theorem frameFrame_transition_analyticAt (k l : ComplexFibreLineFrameChartIndex C σ O) {z : ℂ}
    (hz : z ∈ ((Φ k).symm.trans (Φ l)).source) :
    AnalyticAt ℂ ((Φ k).symm.trans (Φ l)) z :=
  complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth k.center l.center z
    ⟨hz.1.1, ((complexFibreLineFrameChart_source C σ hSmooth O l).le hz.2).1⟩

theorem globalGlobal_transition_analyticAt (p q : ComplexRationalPoint C σ) {z : ℂ}
    (hz : z ∈ ((ψ p).symm.trans (ψ q)).source) :
    AnalyticAt ℂ ((ψ p).symm.trans (ψ q)) z :=
  complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth p q z hz

variable {C σ hSmooth P}

/-- The pull-back of `α` from the partition frame `i` to the global chart at `p`. -/
def pullCov (α : SmoothRealForm SX) (p : ComplexRationalPoint C σ) (i : P.frames) (z : ℂ) :
    ℂ →L[ℝ] ℝ :=
  (α.coeff i (((ψ p).symm.trans (Φ i.val)) z)).comp
    (deriv ((ψ p).symm.trans (Φ i.val)) z • (1 : ℂ →L[ℝ] ℂ))

/-- The pull-back does not depend on the partition frame. -/
theorem pullCov_indep (α : SmoothRealForm SX) (p : ComplexRationalPoint C σ) {i i' : P.frames}
    {z : ℂ} (hi : z ∈ ((ψ p).symm.trans (Φ i.val)).source)
    (hi' : z ∈ ((ψ p).symm.trans (Φ i'.val)).source) :
    pullCov α p i z = pullCov α p i' z := by
  set w := ((ψ p).symm.trans (Φ i.val)) z with hwdef
  have hx : (Φ i.val).symm w = (ψ p).symm z := (Φ i.val).left_inv hi.2
  have hw : w ∈ ((Φ i.val).symm.trans (Φ i'.val)).source := by
    refine ⟨(Φ i.val).map_source hi.2, ?_⟩
    show (Φ i.val).symm w ∈ (Φ i'.val).source
    rw [hx]
    exact hi'.2
  have hco := α.cocycle i i' w hw
  change α.coeff i w = (α.coeff i' (((Φ i.val).symm.trans (Φ i'.val)) w)).comp
    (deriv ((Φ i.val).symm.trans (Φ i'.val)) w • (1 : ℂ →L[ℝ] ℂ)) at hco
  have hchain := transition_trans_deriv (ψ p) (Φ i.val) (Φ i'.val) hi
    (globalFrame_transition_analyticAt C σ hSmooth p i.val hi).differentiableAt
    (frameFrame_transition_analyticAt C σ hSmooth i.val i'.val hw).differentiableAt
  have hpt := transition_trans_apply (ψ p) (Φ i.val) (Φ i'.val) hi
  unfold pullCov
  rw [← hwdef, hco, ContinuousLinearMap.comp_assoc, smul_one_comp_smul_one, hpt, hchain]

variable (C σ hSmooth P) in
/-- The frame chosen at a point. -/
abbrev frameAt (x : ComplexRationalPoint C σ) : P.frames := complexFibrePartitionFrameAt C σ hSmooth P x

theorem mem_frameAt_source (p : ComplexRationalPoint C σ) {z : ℂ} (hz : z ∈ (ψ p).target) :
    z ∈ ((ψ p).symm.trans (Φ (frameAt C σ hSmooth P ((ψ p).symm z)).val)).source :=
  ⟨hz, mem_complexFibrePartitionFrameAt C σ hSmooth P _⟩

/-- The `(0,1)`-value of `α` in the global chart at `p`. -/
def realForm01 (α : SmoothRealForm SX) (p : ComplexRationalPoint C σ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  form01 (antiCoef (pullCov α p (frameAt C σ hSmooth P ((ψ p).symm z)) z))

theorem realForm01_eq (α : SmoothRealForm SX) (p : ComplexRationalPoint C σ) {i : P.frames}
    {z : ℂ} (hz : z ∈ ((ψ p).symm.trans (Φ i.val)).source) :
    realForm01 α p z = form01 (antiCoef (pullCov α p i z)) := by
  rw [realForm01, pullCov_indep α p (mem_frameAt_source p hz.1) hz]

theorem pullCov_form01_contDiffOn (α : SmoothRealForm SX) (p : ComplexRationalPoint C σ)
    (i : P.frames) :
    ContDiffOn ℝ ∞ (fun z => form01 (antiCoef (pullCov α p i z)))
      ((ψ p).symm.trans (Φ i.val)).source := by
  set U := ((ψ p).symm.trans (Φ i.val)).source
  set T : ℂ → ℂ := ⇑((ψ p).symm.trans (Φ i.val))
  have hT : ContDiffOn ℝ ∞ T U := fun z hz =>
    ((globalFrame_transition_analyticAt C σ hSmooth p i.val hz).contDiffAt.restrict_scalars
      ℝ).contDiffWithinAt
  have hT' : ContDiffOn ℝ ∞ (deriv T) U := fun z hz =>
    ((globalFrame_transition_analyticAt C σ hSmooth p i.val hz).deriv.contDiffAt.restrict_scalars
      ℝ).contDiffWithinAt
  have hα : ContDiffOn ℝ ∞ (fun z => α.coeff i (T z)) U :=
    (α.smooth i).comp hT fun z hz => (Φ i.val).map_source hz.2
  have hsm : ContDiffOn ℝ ∞ (fun z => deriv T z • (1 : ℂ →L[ℝ] ℂ)) U :=
    hT'.smul contDiffOn_const
  have hpull : ContDiffOn ℝ ∞ (fun z => pullCov α p i z) U := hα.clm_comp hsm
  exact form01CLM.contDiff.comp_contDiffOn (antiCoefCLM.contDiff.comp_contDiffOn hpull)

theorem realForm01_contDiffOn (α : SmoothRealForm SX) (p : ComplexRationalPoint C σ) :
    ContDiffOn ℝ ∞ (realForm01 α p) (ψ p).target := by
  refine contDiffOn_of_locally_contDiffOn fun z hz => ?_
  refine ⟨_, ((ψ p).symm.trans (Φ (frameAt C σ hSmooth P ((ψ p).symm z)).val)).open_source,
    mem_frameAt_source p hz, ?_⟩
  exact ((pullCov_form01_contDiffOn α p _).mono inter_subset_right).congr
    fun w hw => realForm01_eq α p hw.2

theorem realForm01_transition (α : SmoothRealForm SX) (p q : ComplexRationalPoint C σ) {z : ℂ}
    (hz : z ∈ ((ψ p).symm.trans (ψ q)).source) :
    realForm01 α p z = (realForm01 α q (((ψ p).symm.trans (ψ q)) z)).comp
      (fderiv ℝ ((ψ p).symm.trans (ψ q)) z) := by
  set x := (ψ p).symm z
  set i := frameAt C σ hSmooth P x
  have hmem : x ∈ (Φ i.val).source := mem_complexFibrePartitionFrameAt C σ hSmooth P x
  have hzi : z ∈ ((ψ p).symm.trans (Φ i.val)).source := ⟨hz.1, hmem⟩
  set y := ((ψ p).symm.trans (ψ q)) z
  have hy : (ψ q).symm y = x := (ψ q).left_inv hz.2
  have hyi : y ∈ ((ψ q).symm.trans (Φ i.val)).source := by
    refine ⟨(ψ q).map_source hz.2, ?_⟩
    show (ψ q).symm y ∈ (Φ i.val).source
    rw [hy]
    exact hmem
  have hpq := (globalGlobal_transition_analyticAt C σ hSmooth p q hz).differentiableAt
  rw [realForm01_eq α p hzi, realForm01_eq α q hyi, fderiv_eq_deriv_smul_one hpq,
    form01_comp_smul, ← antiCoef_comp_smul]
  congr 2
  have hchain := transition_trans_deriv (ψ p) (ψ q) (Φ i.val) hz hpq
    (globalFrame_transition_analyticAt C σ hSmooth q i.val hyi).differentiableAt
  have hpt := transition_trans_apply (ψ p) (ψ q) (Φ i.val) hz
  unfold pullCov
  rw [ContinuousLinearMap.comp_assoc, smul_one_comp_smul_one, hpt, hchain]

/-- **The `(0,1)`-part of a real form, as a coherent smooth `(0,1)`-form on `X_σ`.** -/
def coherentOfReal (α : SmoothRealForm SX) : complexFibreCoherentSmooth01Submodule C σ hSmooth :=
  ⟨fun p z => realForm01 α p z.val,
    ⟨fun p => ⟨realForm01 α p, realForm01_contDiffOn α p, fun _ => rfl⟩,
      fun _ _ _ _ => form01_mul _ _ _,
      fun p q _ hz => realForm01_transition α p q hz⟩⟩

/-- Its coefficient in a partition frame chart is the `(0,1)`-coefficient of `α`. -/
theorem coherentOfReal_coefficient (α : SmoothRealForm SX) (i : P.frames) {w : ℂ}
    (hw : w ∈ (Φ i.val).target) :
    complexFibreOriginalScalarFormCoefficient C σ hSmooth (coherentOfReal α) i.val w =
      antiCoef (α.coeff i w) := by
  rw [complexFibreOriginalScalarFormCoefficient, dif_pos hw]
  change realForm01 α i.val.center w 1 = _
  have hwi : w ∈ ((ψ i.val.center).symm.trans (Φ i.val)).source :=
    ⟨hw.1, (Φ i.val).map_target hw⟩
  rw [realForm01_eq α _ hwi, form01_one]
  congr 1
  have hTw : ((ψ i.val.center).symm.trans (Φ i.val)) w = w := (ψ i.val.center).right_inv hw.1
  have hdT : deriv ((ψ i.val.center).symm.trans (Φ i.val)) w = 1 :=
    complexFibreFrameTransition_deriv_self C σ hSmooth O i.val hw
  unfold pullCov
  rw [hTw, hdT, one_smul]
  rfl

end ArithCoh.Theta
