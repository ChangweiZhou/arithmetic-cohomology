import FaltingsRRM5ceGreenSupport
import FaltingsRRHorizontalTraceFrameCartierFactorInstance

/-! # M5ce-close, Green dictionary, step (N): the negative horizontal factor at a support point

`y = x_j` a point of `p_σ` (`p` horizontal), `(a, r, t)` the stored Green frame/pole datum
`RR.horizontalGreenData` at `j`, `W = D(a)`.

* `m5ce_supportGreen_factor` (analytic): near `y`, `G(y, q) = |t(q)| · c(q)` with `c` continuous
  at `y` and `c(y) = RR.horizontalGreenCoefficient j` (the pole coefficient of the datum).
  From `complexFibreCartierGreen_section_eventuallyEq`; its kernel hypothesis is recovered from the
  stored `ker.ideal (D a) = (t)` because the principal chart inverse at `0` is the lift of `y`
  whatever the stored anchor `r` is.
* `m5ceDatumNorm`: the Green norm `‖coord_q(pv_q s)‖ / coef_q` of the point values of a section
  `s` of an `𝒪_X`-module on `U` (`0` off `U`).
* **`m5ce_negativeNorm_continuousAt_support`**: for every section `s` of `I_p` near the centre of
  `y`, the Green norm of its point values is continuous at `y`; with the away case,
  **`m5ce_negativeNorm_continuousAt`** (every prime, every point).
* (RY) `m5ceFibreNorm` (Green norm of a section of a module on `X_σ`) and
  **`m5ce_fibreNorm_continuousAt_of_frame`**: one section nonvanishing at `y` with Green norm
  continuous at `y` makes the Green norm of every section continuous at `y`;
  `m5ceDatumNorm_eq_fibreNorm`, the predicate `M5ceGreenContinuousAt M d y` and
  `m5ce_greenContinuousAt_of_frame`.

Private names of other modules are used only through the macros below.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Faltings
open ArithCoh.Archimedean.AffineSchemePoint ArithCoh.Faltings.RootCoordinateRefinement
open scoped Classical BigOperators Topology

local macro "snLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "snNodup%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)

namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Continuity transported along an open embedding. -/
theorem m5ce_continuousAt_of_isOpenEmbedding {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {j : α → β} (hj : Topology.IsOpenEmbedding j)
    (g : β → γ) (a : α) (h : ContinuousAt (g ∘ j) a) : ContinuousAt g (j a) := by
  unfold ContinuousAt at *
  rw [← hj.map_nhds_eq, tendsto_map'_iff]
  exact h

theorem m5ce_eventually_of_isOpenEmbedding {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {j : α → β} (hj : Topology.IsOpenEmbedding j) (a : α)
    {Q : β → Prop} (h : ∀ᶠ r in 𝓝 a, Q (j r)) : ∀ᶠ q in 𝓝 (j a), Q q := by
  rw [← hj.map_nhds_eq]
  exact h

section Analytic
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance m5ceSNTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance m5ceSNSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥)

set_option maxHeartbeats 1000000 in
/-- Generic form of `m5ce_supportGreen_factor` (all data as variables). -/
theorem m5ce_supportGreen_factor_generic (y : ComplexRationalPoint C σ)
    (a : ComplexFibreChartSectionRing C σ hSmooth y)
    (r : ComplexFibreAffinePoint C σ ((complexFibre C σ).basicOpen a))
    (t : ComplexFibreOpenSectionRing C σ ((complexFibre C σ).basicOpen a))
    (hker0 : y.val.ker.ideal ⟨(complexFibre C σ).basicOpen a,
      (complexFibreChosenChart C σ hSmooth y).isAffineOpen.basicOpen a⟩ = Ideal.span {t})
    (hyW : Set.range y.val ⊆ ((complexFibre C σ).basicOpen a : Set (complexFibre C σ))) :
    ∃ c : ComplexRationalPoint C σ → ℝ, ContinuousAt c y ∧
      c y = complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected y
        ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r t 0 ∧
      ∀ᶠ q in 𝓝 y, complexFibreMultiplicativeGreen C σ hSmooth P A hConnected y q =
        ‖RR.m5cePointEval ((complexFibre C σ).basicOpen a) t q‖ * c q := by
  have hWaff : IsAffineOpen ((complexFibre C σ).basicOpen a) :=
    (complexFibreChosenChart C σ hSmooth y).isAffineOpen.basicOpen a
  have hyW' : y.val default ∈ (complexFibre C σ).basicOpen a := hyW ⟨default, rfl⟩
  obtain ⟨r0, hjr0⟩ : ∃ r0 : ComplexFibreAffinePoint C σ ((complexFibre C σ).basicOpen a),
      ComplexFibreAffinePoint.toComplexRationalPoint C σ _ r0 = y :=
    ⟨_, complexRationalPointLift_inclusion C σ _ y hyW'⟩
  have hr0c : mapOfLE (complexFibreMap C σ) ((complexFibre C σ).basicOpen_le a) r0 =
      (complexFibreChosenChart C σ hSmooth y).center := by
    apply ComplexFibreAffinePoint.toComplexRationalPoint_injective C σ
      (complexFibreChosenChart C σ hSmooth y).affineOpen
    rw [ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE, hjr0,
      (complexFibreChosenChart C σ hSmooth y).anchor]
  have hs : r0 ∈ (complexFibrePrincipalChart C σ hSmooth y ((complexFibre C σ).basicOpen a)
      ((complexFibre C σ).basicOpen_le a) a rfl r).source := by
    change r0 ∈ Set.univ ∧ mapOfLE (complexFibreMap C σ) ((complexFibre C σ).basicOpen_le a) r0 ∈
      (complexFibreChosenChart C σ hSmooth y).chart.source
    exact ⟨Set.mem_univ _, hr0c ▸ (complexFibreChosenChart C σ hSmooth y).mem_source⟩
  have hz : (complexFibrePrincipalChart C σ hSmooth y ((complexFibre C σ).basicOpen a)
      ((complexFibre C σ).basicOpen_le a) a rfl r) r0 = 0 := by
    change (complexFibreChosenChart C σ hSmooth y).chart
      (mapOfLE (complexFibreMap C σ) ((complexFibre C σ).basicOpen_le a) r0) = 0
    rw [hr0c]
    exact (complexFibreChosenChart C σ hSmooth y).map_center
  generalize hψ : complexFibrePrincipalChart C σ hSmooth y ((complexFibre C σ).basicOpen a)
      ((complexFibre C σ).basicOpen_le a) a rfl r = ψ at hs hz
  have hinv : ψ.symm 0 = r0 := by
    rw [← hz]
    exact ψ.left_inv hs
  have hξ : complexFibreCutoffLogChartPole C σ hSmooth y ∈
      (complexFibrePrincipalChart C σ hSmooth y ((complexFibre C σ).basicOpen a)
        ((complexFibre C σ).basicOpen_le a) a rfl r).target := by
    rw [complexFibreCartierGreen_chartPole_eq_zero, hψ, ← hz]
    exact ψ.map_source hs
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : IsClosedImmersion (y.val ≫ complexFibreMap C σ) := by
    rw [y.property]
    infer_instance
  letI : IsClosedImmersion y.val := IsClosedImmersion.of_comp y.val (complexFibreMap C σ)
  let U : (complexFibre C σ).affineOpens := ⟨(complexFibre C σ).basicOpen a, hWaff⟩
  have hfac : r0.val ≫ ((complexFibre C σ).basicOpen a).ι = y.val := congrArg Subtype.val hjr0
  have hactual := affinePointEvaluation_ker_eq_sectionIdeal (complexFibreMap C σ) y.val U r0 hfac
  have hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth y ((complexFibre C σ).basicOpen a)
        ((complexFibre C σ).basicOpen_le a) a rfl r
        (complexFibreCutoffLogChartPole C σ hSmooth y)).toRingHom = Ideal.span {t} := by
    rw [complexFibreCartierGreen_chartPole_eq_zero]
    change RingHom.ker (AffineSchemePoint.toAffineComplexPoint
      (complexFibreMap C σ) U.2
        ((complexFibrePrincipalChart C σ hSmooth y ((complexFibre C σ).basicOpen a)
        ((complexFibre C σ).basicOpen_le a) a rfl r).symm 0)).toAlgHom.toRingHom = Ideal.span {t}
    rw [hψ, hinv]
    exact hactual.trans hker0
  have hev := complexFibreCartierGreen_section_eventuallyEq C σ hSmooth P A hConnected y
    ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r t hξ hker
  obtain ⟨S, hSo, hξS, -, hSc, -, -, -⟩ :=
    complexFibreCartierGreen_positive_smooth_near_pole C σ hSmooth P A hConnected y
      ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r t hξ hker
  rw [complexFibreCartierGreen_chartPole_eq_zero] at hev hξS
  generalize complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected y
    ((complexFibre C σ).basicOpen a) ((complexFibre C σ).basicOpen_le a) a rfl r t = coef at hev hSc ⊢
  let lift : ComplexRationalPoint C σ → ComplexFibreAffinePoint C σ ((complexFibre C σ).basicOpen a) :=
    fun q => if h : q.val default ∈ (complexFibre C σ).basicOpen a then
      complexRationalPointLift C σ _ q h else r0
  have hlift : ∀ r' : ComplexFibreAffinePoint C σ ((complexFibre C σ).basicOpen a),
      lift (ComplexFibreAffinePoint.toComplexRationalPoint C σ _ r') = r' := by
    intro r'
    have hm : (ComplexFibreAffinePoint.toComplexRationalPoint C σ _ r').val default ∈
        (complexFibre C σ).basicOpen a :=
      (ComplexFibreAffinePoint.mem_range_toComplexRationalPoint_iff C σ _ _).mp ⟨r', rfl⟩
    simp only [lift, dif_pos hm]
    exact complexRationalPointLift_eq C σ _ _ hm r' rfl
  have hj := ComplexFibreAffinePoint.isOpenEmbedding_toComplexRationalPoint C σ _ hWaff
  have hcont : ContinuousAt ψ r0 := ψ.continuousAt hs
  have hcomp : ((fun q => coef (ψ (lift q))) ∘
      ComplexFibreAffinePoint.toComplexRationalPoint C σ _) = fun r' => coef (ψ r') := by
    funext r'
    simp only [Function.comp_apply, hlift]
  have hc0 : ContinuousAt coef (ψ r0) := by
    rw [hz]
    exact (hSc.continuousOn).continuousAt (hSo.mem_nhds hξS)
  refine ⟨fun q => coef (ψ (lift q)), ?_, ?_, ?_⟩
  · have key : ContinuousAt (fun q => coef (ψ (lift q)))
        (ComplexFibreAffinePoint.toComplexRationalPoint C σ _ r0) := by
      refine m5ce_continuousAt_of_isOpenEmbedding hj _ r0 ?_
      exact hcomp ▸ hc0.comp hcont
    rwa [hjr0] at key
  · change coef (ψ (lift y)) = _
    have h2 := hlift r0
    rw [hjr0] at h2
    rw [h2, hz]
  · have key : ∀ᶠ q in 𝓝 (ComplexFibreAffinePoint.toComplexRationalPoint C σ _ r0),
        complexFibreMultiplicativeGreen C σ hSmooth P A hConnected y q =
          ‖RR.m5cePointEval ((complexFibre C σ).basicOpen a) t q‖ * coef (ψ (lift q)) := by
      refine m5ce_eventually_of_isOpenEmbedding hj r0 ?_
      rw [ContinuousAt, hz] at hcont
      filter_upwards [ψ.open_source.mem_nhds hs, hcont.eventually hev] with r' hr's hr'e
      rw [hlift]
      have hm : (ComplexFibreAffinePoint.toComplexRationalPoint C σ _ r').val default ∈
          (complexFibre C σ).basicOpen a :=
        (ComplexFibreAffinePoint.mem_range_toComplexRationalPoint_iff C σ _ _).mp ⟨r', rfl⟩
      rw [RR.m5cePointEval_eq_sectionEvaluation _ t _ hm,
        complexRationalPointLift_eq C σ _ _ hm r' rfl]
      have h1 := hr'e
      simp only [complexFibreCartierGreenInPrincipalChart,
        complexFibrePrincipalChartEvaluationAlgHom_apply, hψ] at h1
      rw [ψ.left_inv hr's] at h1
      exact h1
    rwa [hjr0] at key

set_option maxHeartbeats 1000000 in
/-- **The Green function at a support point factors through the stored equation**:
`G(y, q) = |t(q)| · c(q)` near `y`, `c` continuous at `y` with value the pole coefficient. -/
theorem m5ce_supportGreen_factor (j : RR.HorizontalSupportIndex C hregular hdim σ p hp) :
    ∃ c : ComplexRationalPoint C σ → ℝ,
      ContinuousAt c (RR.horizontalOrderedPoint C hregular hdim σ p hp j) ∧
      c (RR.horizontalOrderedPoint C hregular hdim σ p hp j) =
        RR.horizontalGreenCoefficient C hregular hdim σ hSmooth P A hConnected p hp j ∧
      ∀ᶠ q in 𝓝 (RR.horizontalOrderedPoint C hregular hdim σ p hp j),
        complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
            (RR.horizontalOrderedPoint C hregular hdim σ p hp j) q =
          ‖RR.m5cePointEval ((complexFibre C σ).basicOpen
              (RR.horizontalGreenData C hregular hdim σ hSmooth P A hConnected p hp j).1)
            (RR.horizontalGreenData C hregular hdim σ hSmooth P A hConnected p hp j).2.2.1 q‖ *
            c q :=
  m5ce_supportGreen_factor_generic C σ hSmooth P A hConnected _
    (RR.horizontalGreenData C hregular hdim σ hSmooth P A hConnected p hp j).1
    (RR.horizontalGreenData C hregular hdim σ hSmooth P A hConnected p hp j).2.1
    (RR.horizontalGreenData C hregular hdim σ hSmooth P A hConnected p hp j).2.2.1
    (RR.horizontalGreenData C hregular hdim σ hSmooth P A hConnected p hp j).2.2.2.2.1
    (RR.horizontalGreenData C hregular hdim σ hSmooth P A hConnected p hp j).2.2.2.2.2.1

end Analytic

/-! ### Generic pieces -/

section Generic
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance m5ceSNTopologyG : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Chart-holomorphic functions are continuous. -/
theorem m5ce_chartAnalyticAt_continuousAt {y : ComplexRationalPoint C σ}
    {F : ComplexRationalPoint C σ → ℂ} (hF : RR.M5ceChartAnalyticAt C σ hSmooth y F) :
    ContinuousAt F y := by
  obtain ⟨g, hg, hFg⟩ := hF
  have hys : y ∈ (arakelovGreenPoleChart C σ hSmooth y).source :=
    complexFibreLineFrameChart_mem_source C σ hSmooth _ _
  have h := hg.continuousAt.comp ((arakelovGreenPoleChart C σ hSmooth y).continuousAt hys)
  refine h.congr ?_
  filter_upwards [hFg] with q hq
  exact hq.symm

include hSmooth in
/-- Point evaluations of regular functions are continuous at points of their domain. -/
theorem m5ce_pointEval_continuousAt (V : (complexFibre C σ).Opens) (T : Γ(complexFibre C σ, V))
    (y : ComplexRationalPoint C σ) (hy : y.val default ∈ V) :
    ContinuousAt (RR.m5cePointEval V T) y :=
  m5ce_chartAnalyticAt_continuousAt C σ hSmooth (RR.m5ce_chartAnalyticAt_pointEval V T y hy)

/-- A point centred in `U` lies over `ι⁻¹ U`. -/
theorem m5ce_range_of_center (U : C.X.Opens) (q : ComplexRationalPoint C σ)
    (h : RR.arakelovComplexPointCenter C σ q ∈ U) :
    Set.range q.val ⊆ ((complexFibreι C σ ⁻¹ᵁ U : (complexFibre C σ).Opens) :
      Set (complexFibre C σ)) := by
  rintro _ ⟨u, rfl⟩
  rw [Subsingleton.elim u default]
  exact (RR.arakelovCenter_mem_iff C σ q _).mpr h

/-- Restriction does not change point evaluations. -/
theorem m5ce_pointEval_res {V V' : (complexFibre C σ).Opens} (hVV : V' ≤ V)
    (T : Γ(complexFibre C σ, V)) (q : ComplexRationalPoint C σ) (hq : q.val default ∈ V') :
    RR.m5cePointEval V' ((complexFibre C σ).presheaf.map (homOfLE hVV).op T) q =
      RR.m5cePointEval V T q := by
  have hr' : Set.range q.val ⊆ (V' : Set (complexFibre C σ)) := by
    rintro _ ⟨u, rfl⟩; rw [Subsingleton.elim u default]; exact hq
  rw [RR.m5cePointEval_of_mem V' _ q hq hr', RR.m5cePointEval_of_mem V T q (hVV hq)
    (hr'.trans hVV)]
  exact TraceFrameCartierFrame.ptEval_res q.val hVV (hr'.trans hVV) hr' T

theorem m5ce_pointEval_mul (V : (complexFibre C σ).Opens) (T T' : Γ(complexFibre C σ, V))
    (q : ComplexRationalPoint C σ) :
    RR.m5cePointEval V (T * T') q = RR.m5cePointEval V T q * RR.m5cePointEval V T' q := by
  unfold RR.m5cePointEval
  split_ifs
  · exact map_mul _ _ _
  · rw [zero_mul]

end Generic

/-- Generic closing step: `N = L·T/(G·Pr)` off `y`, `G = T·c` near `y`, `N(y) = L/(c·Pr)` at `y`. -/
theorem m5ce_norm_continuousAt_of_factor {X : Type*} [TopologicalSpace X] (y : X)
    (N L T G c Pr : X → ℝ) (hNy : N y = L y / (c y * Pr y))
    (hoff : ∀ᶠ q in 𝓝 y, q ≠ y → N q = L q * T q / (G q * Pr q))
    (hG : ∀ᶠ q in 𝓝 y, G q = T q * c q) (hGpos : ∀ q, q ≠ y → 0 < G q)
    (hL : ContinuousAt L y) (hc : ContinuousAt c y) (hPr : ContinuousAt Pr y)
    (hc0 : c y ≠ 0) (hPr0 : Pr y ≠ 0) : ContinuousAt N y := by
  have hF : ContinuousAt (fun q => L q / (c q * Pr q)) y :=
    hL.div (hc.mul hPr) (mul_ne_zero hc0 hPr0)
  refine hF.congr ?_
  filter_upwards [hoff, hG] with q hq hGq
  by_cases hqy : q = y
  · subst hqy; exact hNy.symm
  · rw [hq hqy, hGq]
    have hT : T q ≠ 0 := by
      intro h0
      have := hGpos q hqy
      rw [hGq, h0, zero_mul] at this
      exact lt_irrefl _ this
    rw [mul_assoc, mul_comm (L q) (T q), mul_div_mul_left _ _ hT]


/-! ### (RY) the ratio lemma on `X_σ` -/

section Ratio
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance m5ceSNTopologyR : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (F : (complexFibre C σ).Modules)
  (coord : ∀ q : ComplexRationalPoint C σ, GeometricComplexPointFibre F q.val ≃ₗ[ℂ] ℂ)
  (coef : ComplexRationalPoint C σ → ℝ)

theorem m5ce_range_of_mem (V : (complexFibre C σ).Opens) (q : ComplexRationalPoint C σ)
    (h : q.val default ∈ V) : Set.range q.val ⊆ (V : Set (complexFibre C σ)) := by
  rintro _ ⟨u, rfl⟩
  rw [Subsingleton.elim u default]
  exact h

/-- The Green norm of the point values of a section `S ∈ Γ(F, V)` on `X_σ` (`0` off `V`). -/
def m5ceFibreNorm (V : (complexFibre C σ).Opens) (S : Γ(F, V)) (q : ComplexRationalPoint C σ) : ℝ :=
  if h : q.val default ∈ V then
    ‖coord q (geometricComplexPointSection F q.val V (m5ce_range_of_mem C σ V q h) S)‖ / coef q
  else 0

include hSmooth in
/-- **(RY) Ratio lemma.** If one section `S₀` with `S₀(y) ≠ 0` has a Green norm continuous at
`y`, so has every section near `y`. -/
theorem m5ce_fibreNorm_continuousAt_of_frame (hF : LocallyRankOne F)
    (y : ComplexRationalPoint C σ) (V₀ : (complexFibre C σ).Opens) (S₀ : Γ(F, V₀))
    (hy₀ : y.val default ∈ V₀)
    (hS₀ : geometricComplexPointSection F y.val V₀ (m5ce_range_of_mem C σ V₀ y hy₀) S₀ ≠ 0)
    (hc₀ : ContinuousAt (m5ceFibreNorm C σ F coord coef V₀ S₀) y)
    (V : (complexFibre C σ).Opens) (S : Γ(F, V)) (hy : y.val default ∈ V) :
    ContinuousAt (m5ceFibreNorm C σ F coord coef V S) y := by
  obtain ⟨V₁, hyV₁, ⟨B⟩⟩ := ArithCoh.SerreLambda.localFrames_of_locallyRankOne F hF (y.val default)
  let W := V₀ ⊓ V ⊓ V₁
  have hW0 : W ≤ V₀ := inf_le_left.trans inf_le_left
  have hWV : W ≤ V := inf_le_left.trans inf_le_right
  have hW1 : W ≤ V₁ := inf_le_right
  have hyW : y.val default ∈ W := ⟨⟨hy₀, hy⟩, hyV₁⟩
  let g : Γ(complexFibre C σ, W) := B.e W hW1 (F.presheaf.map (homOfLE hWV).op S)
  let g₀ : Γ(complexFibre C σ, W) := B.e W hW1 (F.presheaf.map (homOfLE hW0).op S₀)
  -- coordinates read in the frame `B`
  have hread : ∀ q : ComplexRationalPoint C σ, ∀ hq : q.val default ∈ W,
      actualPointCoordinates F q.val V₁ (m5cePointLift q.val V₁
          ((m5ce_range_of_mem C σ W q hq).trans hW1))
          (m5cePointLift_fac q.val V₁ ((m5ce_range_of_mem C σ W q hq).trans hW1)) B
          (geometricComplexPointSection F q.val V
            ((m5ce_range_of_mem C σ W q hq).trans hWV) S) = RR.m5cePointEval W g q ∧
      actualPointCoordinates F q.val V₁ (m5cePointLift q.val V₁
          ((m5ce_range_of_mem C σ W q hq).trans hW1))
          (m5cePointLift_fac q.val V₁ ((m5ce_range_of_mem C σ W q hq).trans hW1)) B
          (geometricComplexPointSection F q.val V₀
            ((m5ce_range_of_mem C σ W q hq).trans hW0) S₀) = RR.m5cePointEval W g₀ q := by
    intro q hq
    rw [RR.m5cePointEval_of_mem W g q hq (m5ce_range_of_mem C σ W q hq),
      RR.m5cePointEval_of_mem W g₀ q hq (m5ce_range_of_mem C σ W q hq)]
    exact ⟨arakelovPointCoordinates_section F q.val V₁ V W hW1 hWV _ _
        (m5ce_range_of_mem C σ W q hq) B S,
      arakelovPointCoordinates_section F q.val V₁ V₀ W hW1 hW0 _ _
        (m5ce_range_of_mem C σ W q hq) B S₀⟩
  have hg₀y : RR.m5cePointEval W g₀ y ≠ 0 := by
    rw [← (hread y hyW).2]
    exact (LinearEquiv.map_ne_zero_iff _).mpr hS₀
  have hWo : IsOpen {q : ComplexRationalPoint C σ | q.val default ∈ W} :=
    complexRationalPoint_isOpen_preimage_open C σ W
  have hgc := m5ce_pointEval_continuousAt C σ hSmooth W g y hyW
  have hg₀c := m5ce_pointEval_continuousAt C σ hSmooth W g₀ y hyW
  have hH : ContinuousAt (fun q => m5ceFibreNorm C σ F coord coef V₀ S₀ q *
      (‖RR.m5cePointEval W g q‖ / ‖RR.m5cePointEval W g₀ q‖)) y :=
    hc₀.mul (hgc.norm.div hg₀c.norm (norm_ne_zero_iff.mpr hg₀y))
  refine hH.congr ?_
  filter_upwards [hWo.mem_nhds hyW, hg₀c.eventually_ne hg₀y] with q hq hq0
  obtain ⟨h1, h2⟩ := hread q hq
  unfold m5ceFibreNorm
  rw [dif_pos (hW0 hq), dif_pos (hWV hq)]
  have hr := RR.m5ce_coord_ratio (coord q) _ (geometricComplexPointSection F q.val V
    ((m5ce_range_of_mem C σ W q hq).trans hWV) S) _ (h2.trans_ne hq0)
  rw [h1, h2] at hr
  rw [hr, norm_mul, norm_div]
  ring

end Ratio

/-! ### The Green norm of point values of a section -/

section DatumNorm
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- **The Green norm of the point values of `s ∈ Γ(M, U)`** for a family of point data
(`0` at points not centred in `U`). -/
def m5ceDatumNorm (M : C.X.Modules) (d : ∀ q : ComplexRationalPoint C σ, RR.PointGreenDatum C σ M q)
    (U : C.X.Opens) (s : Γ(M, U)) (q : ComplexRationalPoint C σ) : ℝ :=
  if h : RR.arakelovComplexPointCenter C σ q ∈ U then
    ‖RR.PointGreenDatum.coordinate C σ (d q)
        (m5cePv (complexFibreι C σ) q.val M U (m5ce_range_of_center C σ U q h) s)‖ /
      RR.PointGreenDatum.coefficient C σ (d q)
  else 0

theorem m5ceDatumNorm_of_mem (M : C.X.Modules)
    (d : ∀ q : ComplexRationalPoint C σ, RR.PointGreenDatum C σ M q)
    (U : C.X.Opens) (s : Γ(M, U)) (q : ComplexRationalPoint C σ)
    (h : RR.arakelovComplexPointCenter C σ q ∈ U)
    (hU : Set.range q.val ⊆ ((complexFibreι C σ ⁻¹ᵁ U : (complexFibre C σ).Opens) :
      Set (complexFibre C σ))) :
    m5ceDatumNorm C σ M d U s q =
      ‖RR.PointGreenDatum.coordinate C σ (d q) (m5cePv (complexFibreι C σ) q.val M U hU s)‖ /
        RR.PointGreenDatum.coefficient C σ (d q) := by
  unfold m5ceDatumNorm
  rw [dif_pos h]

/-- The X-level Green norm is the fibre Green norm of the pulled-back section. -/
theorem m5ceDatumNorm_eq_fibreNorm (M : C.X.Modules)
    (d : ∀ q : ComplexRationalPoint C σ, RR.PointGreenDatum C σ M q)
    (U : C.X.Opens) (s : Γ(M, U)) :
    m5ceDatumNorm C σ M d U s = m5ceFibreNorm C σ ((Scheme.Modules.pullback (complexFibreι C σ)).obj M)
      (fun q => RR.PointGreenDatum.coordinate C σ (d q))
      (fun q => RR.PointGreenDatum.coefficient C σ (d q)) (complexFibreι C σ ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C σ)).unit.app M).app U s) := by
  funext q
  unfold m5ceDatumNorm m5ceFibreNorm
  by_cases h : RR.arakelovComplexPointCenter C σ q ∈ U
  · rw [dif_pos h, dif_pos ((RR.arakelovCenter_mem_iff C σ q U).mpr h)]
  · rw [dif_neg h, dif_neg (fun h' => h ((RR.arakelovCenter_mem_iff C σ q U).mp h'))]

/-- **Continuity of the Green metric of `M` at `y`**: the Green norm of every section of
`ι^* M` near `y` is continuous at `y`. -/
def M5ceGreenContinuousAt (M : C.X.Modules)
    (d : ∀ q : ComplexRationalPoint C σ, RR.PointGreenDatum C σ M q)
    (y : ComplexRationalPoint C σ) : Prop :=
  letI := complexRationalPointTopology C σ
  ∀ (V : (complexFibre C σ).Opens)
    (S : Γ((Scheme.Modules.pullback (complexFibreι C σ)).obj M, V)), y.val default ∈ V →
    ContinuousAt (m5ceFibreNorm C σ ((Scheme.Modules.pullback (complexFibreι C σ)).obj M)
      (fun q => RR.PointGreenDatum.coordinate C σ (d q))
      (fun q => RR.PointGreenDatum.coefficient C σ (d q)) V S) y

/-- **One frame suffices** (from (RY)): a section `s` of `M` near the centre of `y`, with
`pv_y s ≠ 0` and Green norm continuous at `y`, gives `M5ceGreenContinuousAt M d y`. -/
theorem m5ce_greenContinuousAt_of_frame (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (M : C.X.Modules) (hM : LocallyRankOne M)
    (d : ∀ q : ComplexRationalPoint C σ, RR.PointGreenDatum C σ M q)
    (y : ComplexRationalPoint C σ) (U : C.X.Opens)
    (hyU : RR.arakelovComplexPointCenter C σ y ∈ U) (s : Γ(M, U))
    (hs : m5cePv (complexFibreι C σ) y.val M U (m5ce_range_of_center C σ U y hyU) s ≠ 0)
    (hc : letI := complexRationalPointTopology C σ
      ContinuousAt (m5ceDatumNorm C σ M d U s) y) :
    M5ceGreenContinuousAt C σ M d y := by
  letI := complexRationalPointTopology C σ
  intro V S hy
  rw [m5ceDatumNorm_eq_fibreNorm] at hc
  exact m5ce_fibreNorm_continuousAt_of_frame C σ hSmooth _ _ _
    (pullback_locallyRankOne (complexFibreι C σ) M hM) y _ _
    ((RR.arakelovCenter_mem_iff C σ y U).mpr hyU) hs hc V S hy

end DatumNorm

/-! ### The negative horizontal datum at a support point -/

section Support
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance m5ceSNTopologyS :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (p : RR.Prime C.toProjectiveFlatRelativeCurve) (hp : (C.f p.1).asIdeal = ⊥)

theorem m5ce_datumCoefficient_cast {σ : K →+* ℂ} {M : C.X.Modules}
    {a b : ComplexRationalPoint C₀ σ} (h : a = b) (d : RR.PointGreenDatum C₀ σ M a) :
    RR.PointGreenDatum.coefficient C₀ σ (h ▸ d : RR.PointGreenDatum C₀ σ M b) =
      RR.PointGreenDatum.coefficient C₀ σ d := by
  subst h
  rfl

/-- The negative coefficient at a support point. -/
theorem m5ce_negativeCoefficient_at_support
    (j : RR.HorizontalSupportIndex C₀ hregular hdim w.embedding p hp) :
    RR.PointGreenDatum.coefficient C₀ w.embedding
        (RR.primeNegativePointGreenDatum C₀ hregular hdim w.embedding hSmooth P A hConnected p
          (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j)) =
      RR.horizontalGreenCoefficient C₀ hregular hdim w.embedding hSmooth P A hConnected p hp j *
        RR.horizontalOtherGreenProduct C₀ hregular hdim w.embedding hSmooth P A hConnected p hp j := by
  have hex : ∃ k : RR.HorizontalSupportIndex C₀ hregular hdim w.embedding p hp,
      RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp k =
        RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j := ⟨j, rfl⟩
  letI := RR.horizontalCartier_isIntegral C₀ hregular hdim p hp
  have hj : Classical.choose hex = j :=
    ((snNodup%) C₀ (RR.horizontalCartier C₀ hregular hdim p hp) w.embedding).get_inj_iff.mp
      (Classical.choose_spec hex)
  dsimp only [RR.PointGreenDatum.coefficient, RR.primeNegativePointGreenDatum]
  rw [RR.primeNegativePointGreenDatum_eq_1, dif_pos hp, RR.horizontalNegativePointGreenDatum_eq_1,
    dif_pos hex]
  dsimp only
  refine (m5ce_datumCoefficient_cast C (Classical.choose_spec hex) _).trans ?_
  rw [hj]
  rfl

/-- Near `y = x_j`, `∏_k G(x_k, ·) = G(y, ·) · ∏_k (x_k = y ? 1 : G(x_k, ·))`. -/
theorem m5ce_allGreen_split (j : RR.HorizontalSupportIndex C₀ hregular hdim w.embedding p hp)
    (q : ComplexRationalPoint C₀ w.embedding) :
    (∏ k, complexFibreMultiplicativeGreen C₀ w.embedding hSmooth P A hConnected
        (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp k) q) =
      complexFibreMultiplicativeGreen C₀ w.embedding hSmooth P A hConnected
          (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j) q *
        ∏ k, (if RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp k =
            RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j then 1
          else complexFibreMultiplicativeGreen C₀ w.embedding hSmooth P A hConnected
            (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp k) q) := by
  have hinj : ∀ k, RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp k =
      RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j ↔ k = j := fun k =>
    letI := RR.horizontalCartier_isIntegral C₀ hregular hdim p hp
    ((snNodup%) C₀ (RR.horizontalCartier C₀ hregular hdim p hp) w.embedding).get_inj_iff
  have h1 : ∀ k, complexFibreMultiplicativeGreen C₀ w.embedding hSmooth P A hConnected
      (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp k) q =
      (if k = j then complexFibreMultiplicativeGreen C₀ w.embedding hSmooth P A hConnected
          (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j) q else 1) *
        (if RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp k =
            RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j then 1
          else complexFibreMultiplicativeGreen C₀ w.embedding hSmooth P A hConnected
            (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp k) q) := by
    intro k
    by_cases hk : k = j
    · subst hk; simp
    · rw [if_neg hk, if_neg (fun h => hk ((hinj k).mp h)), one_mul]
  rw [Finset.prod_congr rfl fun k _ => h1 k, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

set_option maxHeartbeats 2000000 in
/-- **(N) The negative factor at a support point**: for every section `s` of `I_p` near the
centre of `y = x_j`, the Green norm of its point values is continuous at `y`. -/
theorem m5ce_negativeNorm_continuousAt_support
    (j : RR.HorizontalSupportIndex C₀ hregular hdim w.embedding p hp)
    (U : C.X.Opens)
    (hyU : RR.arakelovComplexPointCenter C₀ w.embedding
      (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j) ∈ U)
    (s : Γ(RR.primeNegative C₀ p, U)) :
    ContinuousAt (m5ceDatumNorm C₀ w.embedding (RR.primeNegative C₀ p)
      (fun q => RR.primeNegativePointGreenDatum C₀ hregular hdim w.embedding hSmooth P A
        hConnected p q) U s) (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j) := by
  letI : Algebra K ℂ := w.embedding.toAlgebra
  have hx := m5ce_range_of_center C₀ w.embedding U _ hyU
  have hV : Set.range ((RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j).val ≫
      complexFibreι C₀ w.embedding) ⊆ (U : Set C.X) := by
    rintro _ ⟨u, rfl⟩
    exact hx ⟨u, rfl⟩
  obtain ⟨Uc, hUc, e, W, hAway, hWG, hqW, hsel⟩ := actualRRCanonicalSelected_exists_chart
    C hregular hdim hSmooth w P A hConnected p hp j
  obtain ⟨W₁, h₁G, h₁V, -, hq₁, l, h1, h2⟩ := actualRRCartierFactor_frameRatio_atChart
    C hregular hdim hSmooth w P A hConnected p hp Uc hUc e j W hAway hWG hqW U s hV hx ⊤
    (fun _ _ => trivial)
  have hneg := actualRRNegativeCoordinate_at_support C hregular hdim hSmooth w P A hConnected p hp j
    (m5cePv (complexFibreι C₀ w.embedding) _ (RR.primeNegative C₀ p) U hx s)
  rw [hsel] at hneg
  have hy₁ : (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j).val default ∈ W₁ :=
    hq₁ ⟨default, rfl⟩
  have hcy : RR.PointGreenDatum.coordinate C₀ w.embedding
      (RR.primeNegativePointGreenDatum C₀ hregular hdim w.embedding hSmooth P A hConnected p
        (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j))
      (m5cePv (complexFibreι C₀ w.embedding) _ (RR.primeNegative C₀ p) U hx s) =
        RR.m5cePointEval W₁ l (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j) := by
    rw [RR.m5cePointEval_of_mem W₁ l _ hy₁ hq₁]
    exact hneg.trans h2
  -- the other Green factors
  let Pr : ComplexRationalPoint C₀ w.embedding → ℝ := fun q =>
    ∏ k, (if RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp k =
        RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j then 1
      else complexFibreMultiplicativeGreen C₀ w.embedding hSmooth P A hConnected
        (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp k) q)
  have hPrc : ContinuousAt Pr (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j) := by
    refine tendsto_finset_prod _ fun k _ => ?_
    by_cases hk : RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp k =
        RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j
    · simp only [hk, if_true]
      exact tendsto_const_nhds
    · simp only [hk, if_false]
      exact (complexFibreMultiplicativeGreen_continuous C₀ w.embedding hSmooth P A hConnected
        _).continuousAt
  have hPr0 : Pr (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j) ≠ 0 := by
    refine (Finset.prod_pos fun k _ => ?_).ne'
    by_cases hk : RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp k =
        RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j
    · simp only [hk, if_true]; exact one_pos
    · simp only [hk, if_false]
      exact complexFibreMultiplicativeGreen_pos C₀ w.embedding hSmooth P A hConnected _ _
        (fun h => hk h.symm)
  -- the Green factor at `y`
  obtain ⟨c, hcc, hcy0, hGev⟩ := m5ce_supportGreen_factor C₀ hregular hdim w.embedding hSmooth P A
    hConnected p hp j
  have hc0 : c (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j) ≠ 0 := by
    rw [hcy0]
    exact (RR.horizontalGreenData C₀ hregular hdim w.embedding hSmooth P A hConnected p hp j
      ).2.2.2.2.2.2.ne'
  -- isolation of `y` among the points of `p_σ`
  haveI : T2Space (ComplexRationalPoint C₀ w.embedding) :=
    complexRationalPoint_t2Space C₀ w.embedding
  let Z : Finset (ComplexRationalPoint C₀ w.embedding) :=
    (Finset.univ.image (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp)).erase
      (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j)
  have hZ : IsOpen ((Z : Set (ComplexRationalPoint C₀ w.embedding))ᶜ) :=
    Z.finite_toSet.isClosed.isOpen_compl
  have hyZ : RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j ∈
      ((Z : Set (ComplexRationalPoint C₀ w.embedding))ᶜ) := fun h =>
    (Finset.mem_erase.mp (Finset.mem_coe.mp h)).1 rfl
  have hUo : IsOpen {q : ComplexRationalPoint C₀ w.embedding |
      q.val default ∈ complexFibreι C₀ w.embedding ⁻¹ᵁ U} :=
    complexRationalPoint_isOpen_preimage_open C₀ w.embedding _
  have hW₁o : IsOpen {q : ComplexRationalPoint C₀ w.embedding | q.val default ∈ W₁} :=
    complexRationalPoint_isOpen_preimage_open C₀ w.embedding _
  refine m5ce_norm_continuousAt_of_factor _ _
    (fun q => ‖RR.m5cePointEval W₁ l q‖)
    (fun q => ‖RR.m5cePointEval ((complexFibre C₀ w.embedding).basicOpen
      (RR.horizontalGreenData C₀ hregular hdim w.embedding hSmooth P A hConnected p hp j).1)
      (RR.horizontalGreenData C₀ hregular hdim w.embedding hSmooth P A hConnected p hp j).2.2.1 q‖)
    (fun q => complexFibreMultiplicativeGreen C₀ w.embedding hSmooth P A hConnected
      (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j) q)
    c Pr ?_ ?_ hGev ?_ (m5ce_pointEval_continuousAt C₀ w.embedding hSmooth W₁ l _ hy₁).norm hcc hPrc
    hc0 hPr0
  · rw [m5ceDatumNorm_of_mem C₀ w.embedding _ _ U s _ hyU hx, hcy,
      m5ce_negativeCoefficient_at_support C hregular hdim hSmooth w P A hConnected p hp j, hcy0]
    rfl
  · filter_upwards [hZ.mem_nhds hyZ, hUo.mem_nhds ((RR.arakelovCenter_mem_iff C₀ w.embedding _ U).mpr
      hyU), hW₁o.mem_nhds hy₁] with q hqZ hqU hqW₁ hqy
    have hqU' := (RR.arakelovCenter_mem_iff C₀ w.embedding q U).mp hqU
    have hU := m5ce_range_of_center C₀ w.embedding U q hqU'
    have hr₁ : Set.range q.val ⊆ (W₁ : Set (complexFibre C₀ w.embedding)) := by
      rintro _ ⟨u, rfl⟩; rw [Subsingleton.elim u default]; exact hqW₁
    have haway : m5ceAway C₀ hregular hdim w.embedding p q := by
      intro hp' k hk
      apply hqZ
      refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ?_)
      refine ⟨fun h => hqy h, ?_⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
    rw [m5ceDatumNorm_of_mem C₀ w.embedding _ _ U s q hqU' hU,
      m5ce_negativeCoordinate_pointSection C₀ hregular hdim w.embedding hSmooth P A hConnected p q U
        hU haway s,
      m5ce_negativeCoef_away C₀ hregular hdim w.embedding hSmooth P A hConnected p q haway]
    unfold m5ceNegCoef
    rw [dif_pos hp, m5ce_allGreen_split C hregular hdim hSmooth w P A hConnected p hp j q,
      ← RR.m5cePointEval_of_mem _ _ q ((RR.arakelovCenter_mem_iff C₀ w.embedding q U).mpr hqU') hU,
      ← m5ce_pointEval_res C₀ w.embedding h₁V _ q hqW₁]
    erw [h1]
    rw [m5ce_pointEval_mul, m5ce_pointEval_res C₀ w.embedding h₁G _ q hqW₁, norm_mul]
  · intro q hqy
    exact complexFibreMultiplicativeGreen_pos C₀ w.embedding hSmooth P A hConnected _ _ hqy

/-- **The negative factor away from `p_σ`** (horizontal or vertical `p`). -/
theorem m5ce_negativeNorm_continuousAt_away (p : RR.Prime C.toProjectiveFlatRelativeCurve)
    (y : ComplexRationalPoint C₀ w.embedding)
    (hy : m5ceAway C₀ hregular hdim w.embedding p y)
    (U : C.X.Opens) (hyU : RR.arakelovComplexPointCenter C₀ w.embedding y ∈ U)
    (s : Γ(RR.primeNegative C₀ p, U)) :
    ContinuousAt (m5ceDatumNorm C₀ w.embedding (RR.primeNegative C₀ p)
      (fun q => RR.primeNegativePointGreenDatum C₀ hregular hdim w.embedding hSmooth P A
        hConnected p q) U s) y := by
  haveI : T2Space (ComplexRationalPoint C₀ w.embedding) :=
    complexRationalPoint_t2Space C₀ w.embedding
  -- nearby points are away
  have hev : ∀ᶠ q in 𝓝 y, m5ceAway C₀ hregular hdim w.embedding p q := by
    by_cases hp : (C.f p.1).asIdeal = ⊥
    · let Z : Finset (ComplexRationalPoint C₀ w.embedding) :=
        Finset.univ.image (RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp)
      have hyZ : y ∈ ((Z : Set (ComplexRationalPoint C₀ w.embedding))ᶜ) := fun h => by
        obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
        exact hy hp k hk
      filter_upwards [Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hyZ] with q hq
      intro hp' k hk
      exact hq (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩))
    · exact Eventually.of_forall fun q hp' => absurd hp' hp
  set f := (complexFibreι C₀ w.embedding).app U
    ((immersionIdealInclusion (RR.primeImmersion C₀ p)).app U s) with hf
  have hyV : y.val default ∈ complexFibreι C₀ w.embedding ⁻¹ᵁ U :=
    (RR.arakelovCenter_mem_iff C₀ w.embedding y U).mpr hyU
  have hUo : IsOpen {q : ComplexRationalPoint C₀ w.embedding |
      q.val default ∈ complexFibreι C₀ w.embedding ⁻¹ᵁ U} :=
    complexRationalPoint_isOpen_preimage_open C₀ w.embedding _
  have hcoefc : ContinuousAt (m5ceNegCoef C₀ hregular hdim w.embedding hSmooth P A hConnected p) y ∧
      m5ceNegCoef C₀ hregular hdim w.embedding hSmooth P A hConnected p y ≠ 0 := by
    unfold m5ceNegCoef
    by_cases hp : (C.f p.1).asIdeal = ⊥
    · simp only [dif_pos hp]
      refine ⟨tendsto_finset_prod _ fun k _ => (complexFibreMultiplicativeGreen_continuous C₀
        w.embedding hSmooth P A hConnected _).continuousAt, (Finset.prod_pos fun k _ => ?_).ne'⟩
      exact complexFibreMultiplicativeGreen_pos C₀ w.embedding hSmooth P A hConnected _ _
        (fun h => hy hp k h.symm)
    · simp only [dif_neg hp]
      exact ⟨continuousAt_const, one_ne_zero⟩
  have hF : ContinuousAt (fun q => ‖RR.m5cePointEval (complexFibreι C₀ w.embedding ⁻¹ᵁ U) f q‖ /
      m5ceNegCoef C₀ hregular hdim w.embedding hSmooth P A hConnected p q) y :=
    (m5ce_pointEval_continuousAt C₀ w.embedding hSmooth _ f y hyV).norm.div hcoefc.1 hcoefc.2
  refine hF.congr ?_
  filter_upwards [hev, hUo.mem_nhds hyV] with q hq hqV
  have hqU' := (RR.arakelovCenter_mem_iff C₀ w.embedding q U).mp hqV
  have hU := m5ce_range_of_center C₀ w.embedding U q hqU'
  rw [m5ceDatumNorm_of_mem C₀ w.embedding _ _ U s q hqU' hU,
    m5ce_negativeCoordinate_pointSection C₀ hregular hdim w.embedding hSmooth P A hConnected p q U
      hU hq s,
    m5ce_negativeCoef_away C₀ hregular hdim w.embedding hSmooth P A hConnected p q hq,
    RR.m5cePointEval_of_mem _ _ q hqV hU]

/-- **The Green norm of `I_p` is continuous**: for every prime `p`, every point `y` and every
section `s` of `I_p` near the centre of `y`, the Green norm of its point values is continuous
at `y`. -/
theorem m5ce_negativeNorm_continuousAt (p : RR.Prime C.toProjectiveFlatRelativeCurve)
    (y : ComplexRationalPoint C₀ w.embedding)
    (U : C.X.Opens) (hyU : RR.arakelovComplexPointCenter C₀ w.embedding y ∈ U)
    (s : Γ(RR.primeNegative C₀ p, U)) :
    ContinuousAt (m5ceDatumNorm C₀ w.embedding (RR.primeNegative C₀ p)
      (fun q => RR.primeNegativePointGreenDatum C₀ hregular hdim w.embedding hSmooth P A
        hConnected p q) U s) y := by
  by_cases h : ∃ (hp : (C.f p.1).asIdeal = ⊥) (j : RR.HorizontalSupportIndex C₀ hregular hdim
      w.embedding p hp), RR.horizontalOrderedPoint C₀ hregular hdim w.embedding p hp j = y
  · obtain ⟨hp, j, rfl⟩ := h
    exact m5ce_negativeNorm_continuousAt_support C hregular hdim hSmooth w P A hConnected p hp j
      U hyU s
  · exact m5ce_negativeNorm_continuousAt_away C hregular hdim hSmooth w P A hConnected p y
      (fun hp j hj => h ⟨hp, j, hj⟩) U hyU s

end Support

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.m5ce_negativeNorm_continuousAt
