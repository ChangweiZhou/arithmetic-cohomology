module

public import RequestProject.Jorgenson.JoLu.ScalarHS
public import RequestProject.Jorgenson.Gluing.CappedDensitySplit

/-!
# R3c, capped side: the scalar capped splitting by trace rescaling

The capped splitting machinery (`CapCut`, `capCutSplitting`, `capLocalDense`, `capOutsideDense`,
`capCutKerIso`) is generic in the surface, the partition and the cap weights, but normalizes the
traces of the cut circles with twist `½` (`CapCut.τ₁ = ½`, `capFactor`). The twist of a
`NeckCircle` only enters the **normalization** `factor n = √(max 1 |n+τ|) r₀^τ` of the trace
coordinates. Two circles with the same chart and radius but different twists therefore have
traces related by a bounded invertible diagonal operator. So:

* `circleRatio c c'`, `ratioCircle`, `ratioMap T T'`: the diagonal rescaling between the traces of
  two cuts with the same circles; `tcTrace_eq_ratioMap`, `ratioMap_bijective`;
* `retraceForm G M`: a `Ker`-piece with trace `M ∘ γ` (`M` bijective); `retraceSplitting`,
  `KerIso.retrace`, `KerIso.retraceRight`;
* the scalar instance: the twist-`½` copy `matchedScalarCutHalf` of the scalar capped cut, its
  `CapCut` `scalarCapCut` with weights `wq = 1`, `wm = capProfile' δ`, and
  **`scalarCapSplitting`**: `KerClosedSplitting (scalarCappedForm …) scalarCapOutside
  scalarCapPair`, with no hypotheses; **`scalarCapPairIso`**: `ICap` (`KerIso.refl`: the cap
  pair is a local model depending on `L`, `r₀` only).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.CappedHS ArithCoh.Jorgenson.Gluing.CappedSplit
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCut

/-! ### Rescaling of circle traces -/

section Ratio

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-- The ratio of the trace normalizations of two circles. -/
def circleRatio (c c' : NeckCircle 𝔛) (n : ℤ) : ℝ := c.factor n / c'.factor n

theorem traceWeight_le_two (n : ℤ) {τ τ' : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (h0' : 0 ≤ τ')
    (h1' : τ' ≤ 1) : traceWeight (n + τ) ≤ 2 * traceWeight (n + τ') := by
  unfold traceWeight
  have k : |(n : ℝ) + τ| ≤ |(n : ℝ) + τ'| + 1 := by
    have : |(n : ℝ) + τ| ≤ |(n : ℝ) + τ'| + |τ - τ'| := by
      calc |(n : ℝ) + τ| = |((n : ℝ) + τ') + (τ - τ')| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have : |τ - τ'| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hm : 1 ≤ max 1 |(n : ℝ) + τ'| := le_max_left _ _
  have hm' : |(n : ℝ) + τ'| ≤ max 1 |(n : ℝ) + τ'| := le_max_right _ _
  apply max_le <;> linarith

theorem abs_circleRatio_le (c c' : NeckCircle 𝔛) (n : ℤ) :
    |circleRatio c c' n| ≤ Real.sqrt 2 * (c.r₀ ^ c.τ / c'.r₀ ^ c'.τ) := by
  have hw := traceWeight_pos ((n : ℝ) + c.τ)
  have hw' := traceWeight_pos ((n : ℝ) + c'.τ)
  have hr := Real.rpow_pos_of_pos c.r₀_pos c.τ
  have hr' := Real.rpow_pos_of_pos c'.r₀_pos c'.τ
  rw [circleRatio, abs_of_pos (div_pos (c.factor_pos n) (c'.factor_pos n)), NeckCircle.factor,
    NeckCircle.factor]
  have hs : Real.sqrt (traceWeight (n + c.τ)) ≤ Real.sqrt 2 * Real.sqrt (traceWeight (n + c'.τ)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (traceWeight_le_two n c.τ_nonneg c.τ_le c'.τ_nonneg c'.τ_le)
  have hsq' := Real.sqrt_pos.mpr hw'
  rw [div_le_iff₀ (mul_pos hsq' hr')]
  calc Real.sqrt (traceWeight (n + c.τ)) * c.r₀ ^ c.τ
      ≤ Real.sqrt 2 * Real.sqrt (traceWeight (n + c'.τ)) * c.r₀ ^ c.τ :=
        mul_le_mul_of_nonneg_right hs hr.le
    _ = _ := by field_simp

theorem circleRatio_mul (c c' : NeckCircle 𝔛) (n : ℤ) :
    circleRatio c c' n * circleRatio c' c n = 1 := by
  have := c.factor_pos n
  have := c'.factor_pos n
  rw [circleRatio, circleRatio]
  field_simp

/-- The realified diagonal rescaling of one circle trace. -/
def ratioCircle (c c' : NeckCircle 𝔛) : CircleTraceSpace →L[ℝ] CircleTraceSpace :=
  Realify.map (lpMul (circleRatio c c'))

theorem ratioCircle_comp (c c' : NeckCircle 𝔛) (x : CircleTraceSpace) :
    ratioCircle c c' (ratioCircle c' c x) = x := by
  change Realify.up (lpMul (circleRatio c c') (Realify.down (Realify.up
    (lpMul (circleRatio c' c) (Realify.down x))))) = x
  rw [Realify.down_up]
  change (lpMul (circleRatio c c') (lpMul (circleRatio c' c) (Realify.down x)) : L2Z) = x
  ext n
  rw [lpMul_apply (abs_circleRatio_le c c'), lpMul_apply (abs_circleRatio_le c' c), ← mul_assoc,
    ← Complex.ofReal_mul, circleRatio_mul, Complex.ofReal_one, one_mul]
  rfl

variable (Pt : ComplexFibreFiniteFramePartition 𝔛) (Ar : ComplexFibreSmoothAreaDensity 𝔛)
  (Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- **Traces of two circles with the same chart and radius differ by the rescaling.** -/
theorem neckTraceReal_eq_ratio (c c' : NeckCircle 𝔛) (hj : c.j = c'.j) (hr : c.r₀ = c'.r₀)
    (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm)) :
    neckTraceReal c Pt Ar Hm u = ratioCircle c c' (neckTraceReal c' Pt Ar Hm u) := by
  refine (gReal_denseRange Pt).induction_on u
    (isClosed_eq (neckTraceReal _ _ _ _).continuous
      ((ratioCircle c c').continuous.comp (neckTraceReal _ _ _ _).continuous)) fun f => ?_
  rw [gReal_apply, neckTraceReal_ofSmooth, neckTraceReal_ofSmooth]
  change Realify.up (traceSmooth c Pt Ar Hm f) =
    Realify.up (lpMul (circleRatio c c') (Realify.down (Realify.up (traceSmooth c' Pt Ar Hm f))))
  rw [Realify.down_up]
  congr 1
  ext n
  rw [lpMul_apply (abs_circleRatio_le c c'), traceSmooth_apply, traceSmooth_apply, traceCoord,
    traceCoord, hj, hr, circleRatio, ← mul_assoc, ← Complex.ofReal_mul,
    div_mul_cancel₀ _ (c'.factor_pos n).ne']

/-- **The rescaling of two-circle traces.** -/
def pairMap (M₁ M₂ : CircleTraceSpace →L[ℝ] CircleTraceSpace) :
    TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).symm :
      CircleTraceSpace × CircleTraceSpace →L[ℝ] TwoCircleTraceSpace).comp
    ((M₁.prodMap M₂).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace :
        TwoCircleTraceSpace →L[ℝ] CircleTraceSpace × CircleTraceSpace))

theorem pairMap_fst (M₁ M₂ : CircleTraceSpace →L[ℝ] CircleTraceSpace) (φ : TwoCircleTraceSpace) :
    (pairMap M₁ M₂ φ).fst = M₁ φ.fst := rfl

theorem pairMap_snd (M₁ M₂ : CircleTraceSpace →L[ℝ] CircleTraceSpace) (φ : TwoCircleTraceSpace) :
    (pairMap M₁ M₂ φ).snd = M₂ φ.snd := rfl

theorem pairMap_comp {M₁ M₂ N₁ N₂ : CircleTraceSpace →L[ℝ] CircleTraceSpace}
    (h₁ : ∀ x, M₁ (N₁ x) = x) (h₂ : ∀ x, M₂ (N₂ x) = x) (φ : TwoCircleTraceSpace) :
    pairMap M₁ M₂ (pairMap N₁ N₂ φ) = φ := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (pairMap M₁ M₂ (pairMap N₁ N₂ φ)).fst = φ.fst
    rw [pairMap_fst, pairMap_fst, h₁]
  · change (pairMap M₁ M₂ (pairMap N₁ N₂ φ)).snd = φ.snd
    rw [pairMap_snd, pairMap_snd, h₂]

/-- The rescaling between the traces of two two-chart cuts. -/
def ratioMap (T T' : TwoChartCut 𝔛) : TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace :=
  pairMap (ratioCircle T.c₁ T'.c₁) (ratioCircle T.c₂ T'.c₂)

theorem ratioMap_comp (T T' : TwoChartCut 𝔛) (φ : TwoCircleTraceSpace) :
    ratioMap T T' (ratioMap T' T φ) = φ :=
  pairMap_comp (ratioCircle_comp _ _) (ratioCircle_comp _ _) φ

theorem ratioMap_injective (T T' : TwoChartCut 𝔛) : Function.Injective (ratioMap T T') :=
  fun x y h => by rw [← ratioMap_comp T' T x, ← ratioMap_comp T' T y, h]

theorem ratioMap_surjective (T T' : TwoChartCut 𝔛) : Function.Surjective (ratioMap T T') :=
  fun φ => ⟨ratioMap T' T φ, ratioMap_comp T T' φ⟩

/-- **The two-chart traces of two cuts with the same circles differ by `ratioMap`.** -/
theorem tcTrace_eq_ratioMap (T T' : TwoChartCut 𝔛) (hj₁ : T.c₁.j = T'.c₁.j)
    (hj₂ : T.c₂.j = T'.c₂.j) (hr₁ : T.c₁.r₀ = T'.c₁.r₀) (hr₂ : T.c₂.r₀ = T'.c₂.r₀)
    (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm)) :
    tcTrace Pt Ar Hm T u = ratioMap T T' (tcTrace Pt Ar Hm T' u) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (tcTrace Pt Ar Hm T u).fst = (ratioMap T T' (tcTrace Pt Ar Hm T' u)).fst
    rw [tcTrace_fst, ratioMap, pairMap_fst, tcTrace_fst,
      neckTraceReal_eq_ratio Pt Ar Hm _ _ hj₁ hr₁]
  · change (tcTrace Pt Ar Hm T u).snd = (ratioMap T T' (tcTrace Pt Ar Hm T' u)).snd
    rw [tcTrace_snd, ratioMap, pairMap_snd, tcTrace_snd,
      neckTraceReal_eq_ratio Pt Ar Hm _ _ hj₂ hr₂]

/-- The form of an AtlasPort closed form does not depend on the trace. -/
theorem atlas_ofClosedForm_q {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [CompleteSpace B] (γ γ' : Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm) →L[ℝ] B)
    (hγ : Function.Surjective γ) (hγ' : Function.Surjective γ') :
    (KerClosedForm.ofClosedForm (atlasClosedForm 𝔛 Pt Ar Hm γ hγ)).q =
      (KerClosedForm.ofClosedForm (atlasClosedForm 𝔛 Pt Ar Hm γ' hγ')).q := rfl

/-- The mass of an AtlasPort closed form does not depend on the trace. -/
theorem atlas_ofClosedForm_m {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [CompleteSpace B] (γ γ' : Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm) →L[ℝ] B)
    (hγ : Function.Surjective γ) (hγ' : Function.Surjective γ') :
    (KerClosedForm.ofClosedForm (atlasClosedForm 𝔛 Pt Ar Hm γ hγ)).m =
      (KerClosedForm.ofClosedForm (atlasClosedForm 𝔛 Pt Ar Hm γ' hγ')).m := rfl

end Ratio

/-! ### Retracing `Ker`-pieces and splittings -/

section Retrace

variable {V B Vo Va : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
  (M : B →L[ℝ] B) (hinj : Function.Injective M) (hsurj : Function.Surjective M)

/-- **A `Ker`-piece with trace `M ∘ γ`.** -/
def retraceForm (G : KerClosedForm V B) : KerClosedForm V B where
  q := G.q
  q_symm := G.q_symm
  m := G.m
  m_symm := G.m_symm
  m_nonneg := G.m_nonneg
  γ := M.comp G.γ
  surj := hsurj.comp G.surj
  q_nonneg₀ u hu := G.q_nonneg₀ u (hinj (by rw [map_zero]; exact hu))
  closed₀ := by
    obtain ⟨c, hc, h⟩ := G.closed₀
    exact ⟨c, hc, fun u hu => h u (hinj (by rw [map_zero]; exact hu))⟩

theorem retraceForm_γ_eq_zero {G : KerClosedForm V B} {u : V} :
    (retraceForm M hinj hsurj G).γ u = 0 ↔ G.γ u = 0 :=
  ⟨fun h => hinj (by rw [map_zero]; exact h), fun h => by
    change M (G.γ u) = 0; rw [h, map_zero]⟩

/-- **Retracing a splitting**: if `F'` has the form and mass of `F` and trace `M ∘ γ_F`, a splitting
of `F` gives a splitting of `F'` into the retraced pieces. -/
def retraceSplitting {F F' : KerClosedForm V B} {Fo : KerClosedForm Vo B}
    {Fa : KerClosedForm Va B} (X : KerClosedSplitting F Fo Fa) (hq : F'.q = F.q)
    (hm : F'.m = F.m) (hγ : ∀ u, F'.γ u = M (F.γ u)) :
    KerClosedSplitting F' (retraceForm M hinj hsurj Fo) (retraceForm M hinj hsurj Fa) where
  ρo := X.ρo
  ρa := X.ρa
  γo u := by change M (Fo.γ (X.ρo u)) = _; rw [X.γo, hγ]
  γa u := by change M (Fa.γ (X.ρa u)) = _; rw [X.γa, hγ]
  q_split u v := by rw [hq]; exact X.q_split u v
  m_split u v := by rw [hm]; exact X.m_split u v
  glue_out w hw := X.glue_out w ((retraceForm_γ_eq_zero M hinj hsurj).1 hw)
  glue_ann w hw := X.glue_ann w ((retraceForm_γ_eq_zero M hinj hsurj).1 hw)

variable {V' B' : Type*}
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup B'] [InnerProductSpace ℝ B'] [CompleteSpace B']

/-- A `KerIso` into a retraced piece. -/
def KerIso.retraceRight {G : KerClosedForm V' B'} {G' : KerClosedForm V B} (I : KerIso G G') :
    KerIso G (retraceForm M hinj hsurj G') where
  T := I.T
  γ_T u hu := (retraceForm_γ_eq_zero M hinj hsurj).2 (I.γ_T u hu)
  surj w hw := I.surj w ((retraceForm_γ_eq_zero M hinj hsurj).1 hw)
  q_T := I.q_T
  m_T := I.m_T

end Retrace

/-! ### The scalar capped base -/

section Scalar

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.JoLu.ScalarForms

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) (L : ℝ)

theorem matchedScalarArea_first_inner {z : ℂ} (h₂ : ‖z‖ ≤ 1 / 4) :
    (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ z = capProfile' (capRadius L) z := by
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right]; linarith
  change Real.exp (1 * (matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).chart e₁ z) *
    A.weight ⟨S.chart e₁, hcharts e₁⟩ z = _
  rw [matchedCappedBaseWeightScalar_chart_first, one_mul,
    exp_matchedCapChartFn_mul _ (capRadius_pos L) hz
      (baseMetric_marked_pos A (hcharts e₁) (marked_first_disk B S e₁ he₁) z hz),
    DirichletCancel.matchedCappedDensity_inner _ _ h₂]

theorem matchedScalarArea_second_inner {z : ℂ} (h₂ : ‖z‖ ≤ 1 / 4) :
    (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ z = capProfile' (capRadius L) z := by
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right]; linarith
  change Real.exp (1 * (matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).chart e₂ z) *
    A.weight ⟨S.chart e₂, hcharts e₂⟩ z = _
  rw [matchedCappedBaseWeightScalar_chart_second, one_mul,
    exp_matchedCapChartFn_mul _ (capRadius_pos L) hz
      (baseMetric_marked_pos A (hcharts e₂) (marked_second_disk B S e₂ he₂) z hz),
    DirichletCancel.matchedCappedDensity_inner _ _ h₂]

variable {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀) (h₂ : r₀ < 1 / 4)

/-- **The twist-`½` copy of the scalar capped cut** (same circles, trace normalization `½`). -/
def matchedScalarCutHalf : TwoChartCut (CitedInputs.baseLineAtlas S hcharts A) where
  c₁ := { (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂).c₁ with
    τ := 1 / 2
    τ_nonneg := by norm_num
    τ_le := by norm_num }
  c₂ := { (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂).c₂ with
    τ := 1 / 2
    τ_nonneg := by norm_num
    τ_le := by norm_num }
  disj := marked_disjoint B S e₁ e₂ he₁ he₂

/-- The scalar cap weights: `wq = 1` (unit line metric), `wm = capProfile' δ` (area). -/
def scalarWq : ℂ → ℝ := fun _ => 1

theorem continuous_scalarWq : Continuous scalarWq := continuous_const

theorem scalarWq_nonneg (z : ℂ) : 0 ≤ scalarWq z := zero_le_one

theorem capProfile'_nonneg (z : ℂ) : 0 ≤ capProfile' (capRadius L) z :=
  (capProfile'_pos (capRadius_pos L) z).le

/-- **The `CapCut` structure of the scalar matched capped base** (twist-`½` normalization). -/
def scalarCapCut :
    CapCut (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L)
      (CitedInputs.baseUnitMetric S hcharts A) scalarWq (capProfile' (capRadius L)) r₀ r₀ where
  T := matchedScalarCutHalf B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂
  r₀₁ := rfl
  r₀₂ := rfl
  τ₁ := rfl
  τ₂ := rfl
  lt₁ := h₂
  lt₂ := h₂
  disk₁ := marked_first_disk B S e₁ he₁
  disk₂ := marked_second_disk B S e₂ he₂
  wq₁ _ _ := rfl
  wq₂ _ _ := rfl
  wm₁ z hz := by
    change (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L).weight e₁ z * 1 = _
    rw [matchedScalarArea_first_inner B S hcharts A e₁ e₂ he₁ he₂ L hz.le, mul_one]
  wm₂ z hz := by
    change (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L).weight e₂ z * 1 = _
    rw [matchedScalarArea_second_inner B S hcharts A e₁ e₂ he₁ he₂ L hz.le, mul_one]

theorem cap_pos_r₀ {L r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀) : 0 < r₀ :=
  (sqrt_two_capRadius_pos L).trans h₁

variable (Pt : ComplexFibreFiniteFramePartition (CitedInputs.baseLineAtlas S hcharts A))

/-- The trace rescaling from the twist-`½` normalization to twist `0`. -/
abbrev scalarCapRatio :=
  ratioMap (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂)
    (matchedScalarCutHalf B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂)

/-- **The scalar cap pair** (a local model: depends on `L`, `r₀` only). -/
abbrev scalarCapPair :=
  retraceForm (scalarCapRatio B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂)
    (ratioMap_injective _ _) (ratioMap_surjective _ _)
    (capCutKerForm (scalarCapCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂) Pt continuous_scalarWq
      scalarWq_nonneg (continuous_capProfile' L) (capProfile'_nonneg L) (cap_pos_r₀ h₁)
      (cap_pos_r₀ h₁))

/-- The outside piece of the twist-`½` capped cut. -/
abbrev scalarCapOutsideHalf :=
  capCutOutside (scalarCapCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂) Pt continuous_scalarWq
    scalarWq_nonneg (continuous_capProfile' L) (capProfile'_nonneg L) (cap_pos_r₀ h₁) (cap_pos_r₀ h₁)

/-- **`X°_cap`**: the outside piece of the scalar capped base. -/
abbrev scalarCapOutside :=
  retraceForm (scalarCapRatio B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂)
    (ratioMap_injective _ _) (ratioMap_surjective _ _)
    (scalarCapOutsideHalf B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂ Pt)

set_option maxHeartbeats 4000000 in
/-- The splitting of the twist-`½` capped form (no hypotheses). -/
def scalarCapSplittingHalf :
    KerClosedSplitting (KerClosedForm.ofClosedForm (twoChartClosedForm Pt
        (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L) (CitedInputs.baseUnitMetric S hcharts A)
        (matchedScalarCutHalf B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂)))
      (scalarCapOutsideHalf B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂ Pt)
      (capCutKerForm (scalarCapCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂) Pt continuous_scalarWq
        scalarWq_nonneg (continuous_capProfile' L) (capProfile'_nonneg L) (cap_pos_r₀ h₁)
        (cap_pos_r₀ h₁)) :=
  capCutSplitting (scalarCapCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂) Pt continuous_scalarWq
    scalarWq_nonneg (continuous_capProfile' L) (capProfile'_nonneg L) (cap_pos_r₀ h₁)
    (cap_pos_r₀ h₁)
    (modelDense_of_local (scalarCapCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂) Pt
      continuous_scalarWq scalarWq_nonneg (continuous_capProfile' L) (capProfile'_nonneg L)
      (cap_pos_r₀ h₁) (cap_pos_r₀ h₁)
      (capLocalDense (cap_pos_r₀ h₁) (cap_pos_r₀ h₁) continuous_scalarWq scalarWq_nonneg
        (continuous_capProfile' L) (capProfile'_nonneg L) (by linarith) (by linarith)))
    (capOutsideDense (scalarCapCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂) Pt continuous_scalarWq
      scalarWq_nonneg (continuous_capProfile' L) (capProfile'_nonneg L) (cap_pos_r₀ h₁)
      (cap_pos_r₀ h₁))

/-- **The splitting of the scalar capped form** into `X°_cap` and the cap pair, with no
hypotheses. -/
def scalarCapSplitting :
    KerClosedSplitting
      (KerClosedForm.ofClosedForm (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂))
      (scalarCapOutside B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂
        (CitedInputs.basePartition S hcharts A))
      (scalarCapPair B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂ (CitedInputs.basePartition S hcharts A)) :=
  retraceSplitting _ _ _
    (scalarCapSplittingHalf B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂
      (CitedInputs.basePartition S hcharts A)) (atlas_ofClosedForm_q _ _ _ _ _ _ _) (atlas_ofClosedForm_m _ _ _ _ _ _ _)
    (fun u => tcTrace_eq_ratioMap (CitedInputs.basePartition S hcharts A) _ _
      (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂)
      (matchedScalarCutHalf B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂) rfl rfl rfl rfl u)

end Scalar

section Two

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.JoLu.ScalarForms

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  (B₁ : BaseCharts X₁) (S₁ : FiniteHolAtlas X₁)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first) (he₂₁ : S₁.chart e₂₁ = B₁.second)
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  (B₀ : BaseCharts X₀) (S₀ : FiniteHolAtlas X₀)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀)))
  (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first) (he₂₀ : S₀.chart e₂₀ = B₀.second)
  (L : ℝ) {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀) (h₂ : r₀ < 1 / 4)

/-- **`ICap`: the scalar cap pairs of any two bases** (same `L`, `r₀`) are isometric: they are the
same local model. -/
def scalarCapPairIso :
    KerIso (scalarCapPair B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ L h₁ h₂
        (CitedInputs.basePartition S₁ hcharts₁ A₁))
      (scalarCapPair B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ L h₁ h₂
        (CitedInputs.basePartition S₀ hcharts₀ A₀)) :=
  KerIso.refl _

end Two

end ArithCoh.Jorgenson.JoLu.ScalarCut
