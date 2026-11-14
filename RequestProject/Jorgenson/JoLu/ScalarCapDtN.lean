module

public import RequestProject.Jorgenson.JoLu.ScalarCapDtNChart
public import RequestProject.Jorgenson.JoLu.ScalarCapMode

/-!
# The scalar cap-pair DtN identification, part 3: `ScalarCapPairDtNIdentity`

* `abs_scDiskEntry_scCutDtN_le`: the twist-`0` cap disk entries are bounded for every cut length
  `T > 0` (`b ≥ 0`, `μ > 0`);
* `scCutDtN_scRobin_eq`: for `T = capCutLength L r₀`, `scCutDtN T μ (scRobin …) = scBeta …`
  (`scCut_dtN_eq`, `capCutLength_eq_sub`): the cut-circle DtN of the decaying scalar mode solutions;
* `retrace_graph_R_eq`: the identification criterion for a retraced graph-closure model;
* `sc_model_R_eq`: the DtN of the retraced scalar local cap pair, for any retracing `M` whose
  trace coordinates are the twist-`0` coordinates `√(traceWeight n) · ĝₙ(r₀)`;
* **`scalarCapPairDtNIdentity`**: `ScalarCapPairDtNIdentity` (for every `μ > 0`,
  `(scalarCapPair …).R μ = scInnerDtN (capCutLength L r₀) μ (scRobin …) (scRobin …)`), with the
  trace coordinates of `scalarCapRatio` (`ratioMap twist0 ← twist½`) computed by
  `scalarCapRatio_coord`.
-/

@[expose] public noncomputable section

open scoped Real ContDiff Topology InnerProductSpace Manifold
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean (localDbar dbarCoefficient)

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCapDtN

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CapModeExist
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedInputs
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.CapRobinDeriv ArithCoh.Jorgenson.JoLu.ScalarCapMode
open ArithCoh.Jorgenson.JoLu.ScalarCut

/-! ### Bounded entries -/

/-- **The twist-`0` cap disk entries are bounded** for every cut length `T > 0`. -/
theorem abs_scDiskEntry_scCutDtN_le {μ T : ℝ} (hμ : 0 < μ) (hT : 0 < T) {b : ℤ → ℝ}
    (hb : ∀ n, 0 ≤ b n) : ∃ K, ∀ n, |scDiskEntry (scCutDtN T μ b) n| ≤ K := by
  set q₀ := Real.exp (-2 * Real.sqrt (4 * μ) * T)
  have hs4 : 0 < Real.sqrt (4 * μ) := Real.sqrt_pos.2 (by linarith)
  have hq₀ : q₀ < 1 := by
    simp only [q₀]; rw [Real.exp_lt_one_iff]; nlinarith
  have hq₀0 : 0 < 1 - q₀ := by linarith
  refine ⟨1 / 4 * (2 * (1 + Real.sqrt (4 * μ)) / (1 - q₀) + 1), fun n => ?_⟩
  set ν : ℝ := (n : ℝ)
  set κ := collarKappa ν μ
  have hκ : 0 < κ := collarKappa_pos ν hμ
  have hκs : Real.sqrt (4 * μ) ≤ κ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ν])
  have hκu : κ ≤ |ν| + Real.sqrt (4 * μ) := collarKappa_le_abs_add ν hμ.le
  set rr := capReflection κ T (b n)
  have hr : |rr| ≤ q₀ := (abs_capReflection_le hκ (hb n)).trans
    (Real.exp_le_exp.mpr (by nlinarith))
  have h1r : 1 - q₀ ≤ 1 + rr := by linarith [neg_abs_le rr]
  have hβb : |scCutDtN T μ b n| ≤ 2 * κ / (1 - q₀) := by
    have h2 : |1 - rr| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [abs_le.1 (hr.trans hq₀.le)]
    have h3 : |1 - rr| * (1 - q₀) ≤ 2 * (1 + rr) :=
      mul_le_mul h2 h1r (by linarith) (by norm_num)
    have e : scCutDtN T μ b n = κ * (1 - rr) / (1 + rr) := rfl
    rw [e, abs_div, abs_mul, abs_of_pos hκ, abs_of_pos (by linarith : 0 < 1 + rr),
      div_le_div_iff₀ (by linarith) hq₀0]
    nlinarith [abs_nonneg (1 - rr)]
  have hw1 : 1 ≤ traceWeight ν := le_max_left _ _
  have hwν : |ν| ≤ traceWeight ν := le_max_right _ _
  have hw := traceWeight_pos ν
  rw [scDiskEntry, abs_div, abs_mul, abs_of_pos hw, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    div_le_iff₀ hw]
  have hsub : |scCutDtN T μ b n - ν| ≤ 2 * κ / (1 - q₀) + |ν| :=
    (abs_sub _ _).trans (by linarith)
  have hk2 : 2 * κ / (1 - q₀) ≤ 2 * (1 + Real.sqrt (4 * μ)) / (1 - q₀) * traceWeight ν := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq₀0]
    nlinarith
  nlinarith

/-! ### The cut-circle DtN of the scalar mode solutions -/

theorem capCutLength_pos {L r₀ : ℝ} (hr : Real.sqrt 2 * capRadius L < r₀) :
    0 < capCutLength L r₀ := by
  rw [capCutLength_eq_sub L (cap_pos_r₀ hr)]
  have := Real.log_lt_log (sqrt_two_mul_capRadius_pos L) hr
  linarith

/-- For `T = capCutLength L r₀` the cut-circle DtN of the scalar Robin data is `scBeta`. -/
theorem scCutDtN_scRobin_eq {L μ r₀ : ℝ} (hμ : 0 < μ) (hr : Real.sqrt 2 * capRadius L < r₀) :
    scCutDtN (capCutLength L r₀) μ (scRobin (capRadius_pos L) μ) =
      scBeta L μ hμ.le (Real.log r₀) := by
  funext n
  have hS : capS₀ (capRadius L) ≤ Real.log r₀ :=
    Real.log_le_log (sqrt_two_mul_capRadius_pos L) hr.le
  rw [scBeta, scCut_dtN_eq (capRadius_pos L) hμ hS n, capCutLength_eq_sub L (cap_pos_r₀ hr)]
  rfl

/-! ### The mode-block operator of a diagonal block -/

theorem inner_diag_modeBlockOp (d₁ d₂ : ℤ → ℝ) (φ : TwoCircleTraceSpace) :
    ⟪((2 * π) • modeBlockOp (diagBlock d₁ d₂)) φ, φ⟫_ℝ = 2 * π *
      (⟪Realify.map (lpMul d₁) φ.fst, φ.fst⟫_ℝ + ⟪Realify.map (lpMul d₂) φ.snd, φ.snd⟫_ℝ) := by
  rw [ContinuousLinearMap.smul_apply, real_inner_smul_left, WithLp.prod_inner_apply]
  rw [← modeBlockOp_diag_fst, ← modeBlockOp_diag_snd]
  rfl

theorem diag_modeBlockOp_symm {d₁ d₂ : ℤ → ℝ} {K₁ K₂ : ℝ} (hK₁ : ∀ n, |d₁ n| ≤ K₁)
    (hK₂ : ∀ n, |d₂ n| ≤ K₂) (φ ψ : TwoCircleTraceSpace) :
    ⟪((2 * π) • modeBlockOp (diagBlock d₁ d₂)) φ, ψ⟫_ℝ =
      ⟪((2 * π) • modeBlockOp (diagBlock d₁ d₂)) ψ, φ⟫_ℝ := by
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    real_inner_smul_left, real_inner_smul_left, WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  congr 1
  have e1 := modeBlockOp_diag_fst d₁ d₂ φ
  have e2 := modeBlockOp_diag_snd d₁ d₂ φ
  have e3 := modeBlockOp_diag_fst d₁ d₂ ψ
  have e4 := modeBlockOp_diag_snd d₁ d₂ ψ
  change ⟪(modeBlockOp _ φ).fst, ψ.fst⟫_ℝ + ⟪(modeBlockOp _ φ).snd, ψ.snd⟫_ℝ =
    ⟪(modeBlockOp _ ψ).fst, φ.fst⟫_ℝ + ⟪(modeBlockOp _ ψ).snd, φ.snd⟫_ℝ
  rw [e1, e2, e3, e4, inner_map_lpMul_comm hK₁, inner_map_lpMul_comm hK₂]

/-! ### The identification criterion for a retraced graph-closure model -/

section Retrace

variable {M' B : Type*} [AddCommGroup M'] [Module ℝ M']
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  (qP mP : PosForm M') (γ : M' →ₗ[ℝ] B)

/-- **Identification of the DtN family of a retraced graph-closure model.** -/
theorem retrace_graph_R_eq (Mr : B →L[ℝ] B) (hinj : Function.Injective Mr)
    (hsurj : Function.Surjective Mr) (hs : Function.Surjective (gγ qP mP γ)) {μ : ℝ}
    (hμ : 0 < μ) {N : B →L[ℝ] B} (hN : ∀ φ ψ, ⟪N φ, ψ⟫_ℝ = ⟪N ψ, φ⟫_ℝ)
    (hle : ∀ x, ⟪N (Mr (γ x)), Mr (γ x)⟫_ℝ ≤ qP.b x x + μ * mP.b x x) {D : Set B}
    (hD : Dense D)
    (hatt : ∀ φ ∈ D, ∀ ε > 0, ∃ x, Mr (γ x) = φ ∧
      qP.b x x + μ * mP.b x x ≤ ⟪N φ, φ⟫_ℝ + ε) :
    (retraceForm Mr hinj hsurj (graphKerForm qP mP γ hs)).R μ = N := by
  rw [KerClosedForm.R_of_pos _ hμ]
  have ha : ∀ w, ((retraceForm Mr hinj hsurj (graphKerForm qP mP γ hs)).toKerFormData μ hμ).a w w =
      gQ qP mP γ w w + μ * gM qP mP γ w w := fun w =>
    (retraceForm Mr hinj hsurj (graphKerForm qP mP γ hs)).qt_apply μ w w
  have hγ : ∀ w, ((retraceForm Mr hinj hsurj (graphKerForm qP mP γ hs)).toKerFormData μ hμ).γ w =
      Mr (gγ qP mP γ w) := fun _ => rfl
  refine dtn_eq_of_dense_dirichlet_eps _ hN (fun w => ?_) hD fun φ hφ ε hε => ?_
  · rw [hγ, ha]
    have hcl : IsClosed {w : GV qP mP γ |
        ⟪N (Mr (gγ qP mP γ w)), Mr (gγ qP mP γ w)⟫_ℝ ≤
          gQ qP mP γ w w + μ * gM qP mP γ w w} := by
      refine isClosed_le ?_ ?_
      · exact (N.continuous.comp (Mr.continuous.comp (gγ qP mP γ).continuous)).inner
          (Mr.continuous.comp (gγ qP mP γ).continuous)
      · exact ((gQ qP mP γ).continuous.clm_apply continuous_id).add
          (continuous_const.mul ((gM qP mP γ).continuous.clm_apply continuous_id))
    refine (gΦV_denseRange qP mP γ).induction_on w hcl fun x => ?_
    rw [gQ_ΦV, gM_ΦV, gγ_ΦV]
    exact hle x
  · obtain ⟨x, hx, hxe⟩ := hatt φ hφ ε hε
    refine ⟨gΦV qP mP γ x, by rw [hγ, gγ_ΦV, hx], ?_⟩
    rw [ha, gQ_ΦV, gM_ΦV]
    exact hxe

end Retrace

/-! ### The retraced scalar local cap pair -/

section Model

variable {L r₀ : ℝ} (hr : Real.sqrt 2 * capRadius L < r₀)

/-- The twist-`0` trace hypothesis on a retracing `Mr` of the cap-pair trace. -/
def TwistZeroCoords (Mr : TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace) : Prop :=
  ∀ x : capPre, ∀ n,
    (Realify.down (Mr (capγ (cap_pos_r₀ hr) (cap_pos_r₀ hr) x)).fst : lp (fun _ : ℤ => ℂ) 2) n =
        scCoord r₀ x.1.1 n ∧
      (Realify.down (Mr (capγ (cap_pos_r₀ hr) (cap_pos_r₀ hr) x)).snd : lp (fun _ : ℤ => ℂ) 2) n =
        scCoord r₀ x.1.2 n

set_option maxHeartbeats 1000000 in
/-- **The DtN of the retraced scalar local cap pair**, for a retracing with the twist-`0` trace
coordinates. -/
theorem sc_model_R_eq {μ : ℝ} (hμ : 0 < μ) (Mr : TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace)
    (hinj : Function.Injective Mr) (hsurj : Function.Surjective Mr)
    (hM : TwistZeroCoords hr Mr)
    (hs : Function.Surjective (gγ (capQ r₀ r₀ continuous_scalarWq scalarWq_nonneg)
      (capM r₀ r₀ (continuous_capProfile' L) (ScalarCut.capProfile'_nonneg L))
      (capγ (cap_pos_r₀ hr) (cap_pos_r₀ hr)))) :
    (retraceForm Mr hinj hsurj
      (graphKerForm (capQ r₀ r₀ continuous_scalarWq scalarWq_nonneg)
        (capM r₀ r₀ (continuous_capProfile' L) (ScalarCut.capProfile'_nonneg L))
        (capγ (cap_pos_r₀ hr) (cap_pos_r₀ hr)) hs)).R μ =
      scInnerDtN (capCutLength L r₀) μ (scRobin (capRadius_pos L) μ)
        (scRobin (capRadius_pos L) μ) := by
  have hr0 : 0 < r₀ := cap_pos_r₀ hr
  set β := scBeta L μ hμ.le (Real.log r₀)
  have hβ := scCutDtN_scRobin_eq hμ hr
  have hNe : scInnerDtN (capCutLength L r₀) μ (scRobin (capRadius_pos L) μ)
      (scRobin (capRadius_pos L) μ) =
      (2 * π) • modeBlockOp (diagBlock (scDiskEntry β) (scDiskEntry β)) := by
    rw [scInnerDtN, hβ]
  obtain ⟨K, hK⟩ := abs_scDiskEntry_scCutDtN_le hμ (capCutLength_pos hr)
    (scRobin_nonneg (capRadius_pos L) μ)
  rw [hβ] at hK
  rw [hNe]
  refine retrace_graph_R_eq _ _ _ Mr hinj hsurj hs hμ (diag_modeBlockOp_symm hK hK)
    (fun x => ?_) dense_finTrace ?_
  · -- the lower bound
    rw [inner_diag_modeBlockOp, capQ_b, capM_b]
    have e1 := hasSum_inner_map_lpMul hK (Mr (capγ hr0 hr0 x)).fst
    have e2 := hasSum_inner_map_lpMul hK (Mr (capγ hr0 hr0 x)).snd
    have e1' : HasSum (fun n => scDiskEntry β n * ‖scCoord r₀ x.1.1 n‖ ^ 2)
        ⟪Realify.map (lpMul (scDiskEntry β)) (Mr (capγ hr0 hr0 x)).fst,
          (Mr (capγ hr0 hr0 x)).fst⟫_ℝ := by
      convert e1 using 3 with n
      rw [(hM x n).1]
    have e2' : HasSum (fun n => scDiskEntry β n * ‖scCoord r₀ x.1.2 n‖ ^ 2)
        ⟪Realify.map (lpMul (scDiskEntry β)) (Mr (capγ hr0 hr0 x)).snd,
          (Mr (capγ hr0 hr0 x)).snd⟫_ℝ := by
      convert e2 using 3 with n
      rw [(hM x n).2]
    have l1 := sc_chart_lower (L := L) hμ.le hr0
      ((capPre_fst x).of_le (by exact_mod_cast le_top)) e1'
    have l2 := sc_chart_lower (L := L) hμ.le hr0
      ((capPre_snd x).of_le (by exact_mod_cast le_top)) e2'
    have w1 := sc_wPair_add_eq_integral (L := L) (μ := μ)
      ((capPre_fst x).of_le (by exact_mod_cast le_top)) r₀
    have w2 := sc_wPair_add_eq_integral (L := L) (μ := μ)
      ((capPre_snd x).of_le (by exact_mod_cast le_top)) r₀
    unfold capQb capMb
    rw [mul_add]
    linarith
  · -- attainment
    rintro φ ⟨F, hF⟩ ε hε
    obtain ⟨g₁, hg₁, ht₁, he₁⟩ := sc_chart_upper (L := L) hμ.le hr0 F
      (fun n => (Realify.down φ.fst : lp (fun _ : ℤ => ℂ) 2) n) (fun n hn => (hF n hn).1)
      (half_pos hε)
    obtain ⟨g₂, hg₂, ht₂, he₂⟩ := sc_chart_upper (L := L) hμ.le hr0 F
      (fun n => (Realify.down φ.snd : lp (fun _ : ℤ => ℂ) 2) n) (fun n hn => (hF n hn).2)
      (half_pos hε)
    set x : capPre := ⟨(g₁, g₂), hg₁, hg₂⟩
    refine ⟨x, ?_, ?_⟩
    · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change (Mr (capγ hr0 hr0 x)).fst = φ.fst
        have : (Realify.down (Mr (capγ hr0 hr0 x)).fst : lp (fun _ : ℤ => ℂ) 2) =
            Realify.down φ.fst := lp.ext (funext fun n => ((hM x n).1).trans (ht₁ n))
        exact this
      · change (Mr (capγ hr0 hr0 x)).snd = φ.snd
        have : (Realify.down (Mr (capγ hr0 hr0 x)).snd : lp (fun _ : ℤ => ℂ) 2) =
            Realify.down φ.snd := lp.ext (funext fun n => ((hM x n).2).trans (ht₂ n))
        exact this
    · have w1 := sc_wPair_add_eq_integral (L := L) (μ := μ)
        (hg₁.of_le (by exact_mod_cast le_top)) r₀
      have w2 := sc_wPair_add_eq_integral (L := L) (μ := μ)
        (hg₂.of_le (by exact_mod_cast le_top)) r₀
      have s1 := hasSum_inner_map_lpMul hK φ.fst
      have s2 := hasSum_inner_map_lpMul hK φ.snd
      have f1 : ⟪Realify.map (lpMul (scDiskEntry β)) φ.fst, φ.fst⟫_ℝ =
          ∑ n ∈ F, scDiskEntry β n * ‖(Realify.down φ.fst : lp (fun _ : ℤ => ℂ) 2) n‖ ^ 2 :=
        s1.unique (hasSum_sum_of_ne_finset_zero fun n hn => by rw [(hF n hn).1]; simp)
      have f2 : ⟪Realify.map (lpMul (scDiskEntry β)) φ.snd, φ.snd⟫_ℝ =
          ∑ n ∈ F, scDiskEntry β n * ‖(Realify.down φ.snd : lp (fun _ : ℤ => ℂ) 2) n‖ ^ 2 :=
        s2.unique (hasSum_sum_of_ne_finset_zero fun n hn => by rw [(hF n hn).2]; simp)
      rw [inner_diag_modeBlockOp, f1, f2, capQ_b, capM_b]
      unfold capQb capMb
      simp only [x]
      linarith

end Model

/-! ### The scalar cap pair -/

section Cap

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.JoLu.ScalarForms

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (L : ℝ) {r₀ : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀) (hr₂ : r₀ < 1 / 4)

theorem ratioCircle_down {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    {𝔛 : LineAtlas 𝔐} (c c' : NeckCircle 𝔛) (x : lp (fun _ : ℤ => ℂ) 2) (n : ℤ) :
    (Realify.down (ratioCircle c c' (Realify.up x)) : lp (fun _ : ℤ => ℂ) 2) n =
      (circleRatio c c' n : ℂ) * x n := by
  change lpMul (circleRatio c c') x n = _
  rw [lpMul_apply (abs_circleRatio_le c c')]

/-- The rescaled twist-`½` trace coordinate is the twist-`0` coordinate. -/
theorem circleRatio_capCoord (c c' : NeckCircle (CitedInputs.baseLineAtlas S hcharts A))
    (hτ : c.τ = 0) (hτ' : c'.τ = 1 / 2) (hr' : c'.r₀ = r₀) (g : ℂ → ℂ) (n : ℤ) :
    (circleRatio c c' n : ℂ) * capCoord r₀ g n = scCoord r₀ g n := by
  have hf' : c'.factor n = capFactor r₀ n := by
    rw [NeckCircle.factor, capFactor, hτ', hr']
  have hf : c.factor n = Real.sqrt (traceWeight (n : ℝ)) := by
    rw [NeckCircle.factor, hτ, add_zero, Real.rpow_zero, mul_one]
  have hpos := c'.factor_pos n
  rw [circleRatio, capCoord, scCoord, ← hf', hf]
  have : (c'.factor n : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast
  field_simp

theorem scalarCapRatio_coords :
    TwistZeroCoords hr₁ (scalarCapRatio B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) := by
  intro x n
  constructor
  · change (Realify.down (ratioCircle _ _ (Realify.up (capTrace (cap_pos_r₀ hr₁) x.1.1
      (capPre_fst x)))) : lp (fun _ : ℤ => ℂ) 2) n = _
    rw [ratioCircle_down, capTrace_apply]
    exact circleRatio_capCoord S hcharts A (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).c₁
      (matchedScalarCutHalf B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).c₁ rfl rfl rfl _ n
  · change (Realify.down (ratioCircle _ _ (Realify.up (capTrace (cap_pos_r₀ hr₁) x.1.2
      (capPre_snd x)))) : lp (fun _ : ℤ => ℂ) 2) n = _
    rw [ratioCircle_down, capTrace_apply]
    exact circleRatio_capCoord S hcharts A (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).c₂
      (matchedScalarCutHalf B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂).c₂ rfl rfl rfl _ n

set_option maxHeartbeats 2000000 in
/-- **The scalar cap-pair DtN identification** `ScalarCapPairDtNIdentity`: for every `μ > 0`,
`(scalarCapPair …).R μ = scInnerDtN (capCutLength L r₀) μ (scRobin …) (scRobin …)`. -/
theorem scalarCapPairDtNIdentity :
    ScalarCapPairDtNIdentity B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ := by
  intro μ hμ
  exact sc_model_R_eq hr₁ hμ _ _ _ (scalarCapRatio_coords B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) _

end Cap

end ArithCoh.Jorgenson.JoLu.ScalarCapDtN
