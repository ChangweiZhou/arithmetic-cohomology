module

public import RequestProject.Jorgenson.Surface.AtlasIndependencePartition

/-!
# Atlas independence, chart layer: sub-atlases and common refinements

For a line atlas `𝔛` and a family `e : κ → 𝔛.ι` of its charts still covering the surface,
`restrictAtlas 𝔛 e hc` is the line atlas on the charts `𝔛.chart ∘ e` with the restricted
cocycle. Then:

* restriction of smooth sections is a linear **equivalence**
  (`restrictSectionEquiv`): its inverse extends a section given on the charts `e k` to every chart
  of `𝔛` through the cocycle, `f_i(z) = g_{i, e k}(z) f_{e k}(T z)` (independent of `k` by the
  cocycle law, smooth since locally a fixed `k` works);
* it preserves both energies for **any** partitions `P` of `𝔛` and `P'` of the sub-atlas, the
  densities being restricted (`restrictEnergySectionEquiv`): a partition of the sub-atlas is a
  weight family on `𝔛`, and `familyIntegral_eq` applies.

**Common refinement theorem** (`spectralInvariants_of_common_atlas`). Two data
`(restrictAtlas 𝔛 e₁, P₁, A₁, H₁)` and `(restrictAtlas 𝔛 e₂, P₂, A₂, H₂)` whose densities are the
restrictions of one pair `(A, H)` on a common line atlas `𝔛` (on the chart targets) have the same
ζ-determinant, `ζ(0)`, volume, zero modes, `log det (4Δ)` and structure constant. This is the
precise meaning of "two atlases/partitions describing the same surface, line and metrics".
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory

open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.AtlasIndependence

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  {κ : Type} (e : κ → 𝔛.ι)
  (hc : ∀ p : 𝔐, ∃ k, p ∈ (complexFibreLineFrameChart 𝔛 (e k)).source)

/-- The sub-atlas on the charts `e k`, with the restricted cocycle. -/
def restrictAtlas : LineAtlas 𝔐 where
  ι := κ
  chart k := 𝔛.chart (e k)
  cover := hc
  transition_analytic k l := 𝔛.transition_analytic (e k) (e l)
  coeff k l := 𝔛.coeff (e k) (e l)
  coeff_zero k l z hz := 𝔛.coeff_zero (e k) (e l) z hz
  coeff_analytic k l := 𝔛.coeff_analytic (e k) (e l)
  coeff_self k z hz := 𝔛.coeff_self (e k) z hz
  coeff_comp k l m z h1 h2 := 𝔛.coeff_comp (e k) (e l) (e m) z h1 h2
  compact := 𝔛.compact
  t2 := 𝔛.t2

/-- Restriction of smooth sections to the sub-atlas. -/
def restrictSection : SmoothSection 𝔛 →ₗ[ℂ] SmoothSection (restrictAtlas 𝔛 e hc) where
  toFun f := ⟨fun k z => f.val (e k) z,
    ⟨fun k => f.property.1 (e k), fun k l z hz => f.property.2 (e k) (e l) z hz⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictSection_val (f : SmoothSection 𝔛) (k : κ) (z) :
    (restrictSection 𝔛 e hc f).val k z = f.val (e k) z := rfl

/-- The value of the extension of a sub-atlas section to a chart of `𝔛`. -/
def extendValue (g : SmoothSection (restrictAtlas 𝔛 e hc)) (i : 𝔛.ι) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target then
    complexFibreLineFrameCoefficient 𝔛 i (e (hc ((complexFibreLineFrameChart 𝔛 i).symm z)).choose) z *
      g.val (hc ((complexFibreLineFrameChart 𝔛 i).symm z)).choose
        ⟨complexFibreLineFrameChart 𝔛 (e (hc ((complexFibreLineFrameChart 𝔛 i).symm z)).choose)
          ((complexFibreLineFrameChart 𝔛 i).symm z),
          (complexFibreLineFrameChart 𝔛 _).map_source
            (hc ((complexFibreLineFrameChart 𝔛 i).symm z)).choose_spec, mem_univ _⟩
  else 0

variable {𝔛 e hc}

/-- The descent law of a sub-atlas section, in chart form. -/
theorem restricted_descent (g : SmoothSection (restrictAtlas 𝔛 e hc)) (k l : κ) {w : ℂ}
    (hw : w ∈ ((complexFibreLineFrameChart 𝔛 (e k)).symm.trans
      (complexFibreLineFrameChart 𝔛 (e l))).source) :
    g.val k ⟨w, hw.1, mem_univ _⟩ = complexFibreLineFrameCoefficient 𝔛 (e k) (e l) w *
      g.val l ⟨((complexFibreLineFrameChart 𝔛 (e k)).symm.trans
        (complexFibreLineFrameChart 𝔛 (e l))) w,
        (complexFibreLineFrameChart 𝔛 (e l)).map_source hw.2, mem_univ _⟩ :=
  g.property.2 k l w ⟨⟨hw.1, mem_univ _⟩, ⟨hw.2, mem_univ _⟩⟩

/-- The extension does not depend on the chart used. -/
theorem extendValue_eq (g : SmoothSection (restrictAtlas 𝔛 e hc)) (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) (k : κ)
    (hk : (complexFibreLineFrameChart 𝔛 i).symm z ∈ (complexFibreLineFrameChart 𝔛 (e k)).source) :
    extendValue 𝔛 e hc g i z = complexFibreLineFrameCoefficient 𝔛 i (e k) z *
      g.val k ⟨complexFibreLineFrameChart 𝔛 (e k) ((complexFibreLineFrameChart 𝔛 i).symm z),
        (complexFibreLineFrameChart 𝔛 (e k)).map_source hk, mem_univ _⟩ := by
  classical
  let φ := complexFibreLineFrameChart 𝔛
  let p := (φ i).symm z
  let k₀ := (hc p).choose
  have hk₀ : p ∈ (φ (e k₀)).source := (hc p).choose_spec
  rw [extendValue, dif_pos hz]
  change complexFibreLineFrameCoefficient 𝔛 i (e k₀) z * g.val k₀ ⟨φ (e k₀) p, _⟩ = _
  have hw : φ (e k₀) p ∈ ((φ (e k₀)).symm.trans (φ (e k))).source := by
    refine ⟨(φ (e k₀)).map_source hk₀, ?_⟩
    change (φ (e k₀)).symm (φ (e k₀) p) ∈ (φ (e k)).source
    rw [(φ (e k₀)).left_inv hk₀]
    exact hk
  have hd := restricted_descent g k₀ k hw
  have hpt : ((φ (e k₀)).symm.trans (φ (e k))) (φ (e k₀) p) = φ (e k) p := by
    change φ (e k) ((φ (e k₀)).symm (φ (e k₀) p)) = φ (e k) p
    rw [(φ (e k₀)).left_inv hk₀]
  have hcoc : complexFibreLineFrameCoefficient 𝔛 i (e k₀) z *
      complexFibreLineFrameCoefficient 𝔛 (e k₀) (e k) (φ (e k₀) p) =
      complexFibreLineFrameCoefficient 𝔛 i (e k) z :=
    𝔛.coeff_comp i (e k₀) (e k) z ⟨hz, hk₀⟩ hk
  rw [hd, ← mul_assoc, hcoc]
  congr 1
  exact congrArg (g.val k) (Subtype.ext hpt)

theorem extendValue_contDiffOn (g : SmoothSection (restrictAtlas 𝔛 e hc)) (i : 𝔛.ι) :
    ContDiffOn ℝ ∞ (extendValue 𝔛 e hc g i) (complexFibreLineFrameChart 𝔛 i).target := by
  apply contDiffOn_of_locally_contDiffOn
  intro z hz
  let φ := complexFibreLineFrameChart 𝔛
  let k₀ := (hc ((φ i).symm z)).choose
  have hk₀ : (φ i).symm z ∈ (φ (e k₀)).source := (hc _).choose_spec
  let T := (φ i).symm.trans (φ (e k₀))
  refine ⟨T.source, T.open_source, ⟨hz, hk₀⟩, ?_⟩
  let R := complexFibreOpenLineZeroRepresentative (restrictAtlas 𝔛 e hc) ⊤ g k₀
  have hR := complexFibreOpenLineZeroRepresentative_spec (restrictAtlas 𝔛 e hc) ⊤ g k₀
  have hcoef : ContDiffOn ℝ ∞ (complexFibreLineFrameCoefficient 𝔛 i (e k₀)) T.source :=
    ((complexFibreLineFrameCoefficient_analyticOnNhd 𝔛 i (e k₀)).contDiffOn_of_completeSpace
      (n := ∞)).restrict_scalars ℝ
  have hT : ContDiffOn ℝ ∞ T T.source :=
    ((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i (e k₀)).contDiffOn_of_completeSpace
      (n := ∞)).restrict_scalars ℝ
  have hRT : ContDiffOn ℝ ∞ (fun w => R (T w)) T.source :=
    hR.1.comp hT (fun w hw => ⟨(φ (e k₀)).map_source hw.2, mem_univ _⟩)
  refine ((hcoef.mul hRT).mono inter_subset_right).congr ?_
  intro w hw
  rw [extendValue_eq g i hw.1 k₀ hw.2.2]
  congr 1
  exact (hR.2 ⟨T w, (φ (e k₀)).map_source hw.2.2, mem_univ _⟩).symm

theorem extendValue_descent (g : SmoothSection (restrictAtlas 𝔛 e hc)) (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    extendValue 𝔛 e hc g i z = complexFibreLineFrameCoefficient 𝔛 i j z *
      extendValue 𝔛 e hc g j (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) := by
  let φ := complexFibreLineFrameChart 𝔛
  let p := (φ i).symm z
  let k := (hc p).choose
  have hk : p ∈ (φ (e k)).source := (hc p).choose_spec
  have hback : (φ j).symm (((φ i).symm.trans (φ j)) z) = p := (φ j).left_inv hz.2
  have hTz : ((φ i).symm.trans (φ j)) z ∈ (φ j).target := (φ j).map_source hz.2
  have hk' : (φ j).symm (((φ i).symm.trans (φ j)) z) ∈ (φ (e k)).source := hback ▸ hk
  have hcoc : complexFibreLineFrameCoefficient 𝔛 i j z *
      complexFibreLineFrameCoefficient 𝔛 j (e k) (((φ i).symm.trans (φ j)) z) =
      complexFibreLineFrameCoefficient 𝔛 i (e k) z :=
    𝔛.coeff_comp i j (e k) z hz hk
  rw [extendValue_eq g i hz.1 k hk, extendValue_eq g j hTz k hk', ← mul_assoc, hcoc]
  congr 1
  refine congrArg (g.val k) (Subtype.ext ?_)
  change φ (e k) p = φ (e k) ((φ j).symm (((φ i).symm.trans (φ j)) z))
  rw [hback]

variable (𝔛 e hc)

/-- The extension of sub-atlas sections to all charts. -/
def extendSection : SmoothSection (restrictAtlas 𝔛 e hc) →ₗ[ℂ] SmoothSection 𝔛 where
  toFun g := ⟨fun i z => extendValue 𝔛 e hc g i z.val,
    ⟨fun i => ⟨extendValue 𝔛 e hc g i, (extendValue_contDiffOn g i).mono (fun z hz => hz.1),
      fun _ => rfl⟩,
    fun i j z hz => extendValue_descent g i j ⟨hz.1.1, hz.2.1⟩⟩⟩
  map_add' g h := by
    apply Subtype.ext
    funext i z
    change extendValue 𝔛 e hc (g + h) i z.val =
      extendValue 𝔛 e hc g i z.val + extendValue 𝔛 e hc h i z.val
    classical
    unfold extendValue
    split_ifs
    · change _ * (g.val _ _ + h.val _ _) = _
      ring
    · simp
  map_smul' a g := by
    apply Subtype.ext
    funext i z
    change extendValue 𝔛 e hc (a • g) i z.val = a * extendValue 𝔛 e hc g i z.val
    classical
    unfold extendValue
    split_ifs
    · change _ * (a * g.val _ _) = _
      ring
    · simp

theorem extendSection_val (g : SmoothSection (restrictAtlas 𝔛 e hc)) (i : 𝔛.ι) (z) :
    (extendSection 𝔛 e hc g).val i z = extendValue 𝔛 e hc g i z.val := rfl

/-- Restriction is a linear equivalence. -/
def restrictSectionEquiv : SmoothSection 𝔛 ≃ₗ[ℂ] SmoothSection (restrictAtlas 𝔛 e hc) :=
  LinearEquiv.ofLinear (restrictSection 𝔛 e hc) (extendSection 𝔛 e hc)
    (by
      apply LinearMap.ext
      intro g
      apply Subtype.ext
      funext k z
      change extendValue 𝔛 e hc g (e k) z.val = g.val k z
      have hz : z.val ∈ (complexFibreLineFrameChart 𝔛 (e k)).target := z.property.1
      rw [extendValue_eq g (e k) hz k ((complexFibreLineFrameChart 𝔛 (e k)).map_target hz),
        complexFibreLineFrameCoefficient_self 𝔛 (e k) z.val hz, one_mul]
      exact congrArg (g.val k) (Subtype.ext ((complexFibreLineFrameChart 𝔛 (e k)).right_inv hz)))
    (by
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext i z
      change extendValue 𝔛 e hc (restrictSection 𝔛 e hc f) i z.val = f.val i z
      have hz : z.val ∈ (complexFibreLineFrameChart 𝔛 i).target := z.property.1
      let k := (hc ((complexFibreLineFrameChart 𝔛 i).symm z.val)).choose
      have hk := (hc ((complexFibreLineFrameChart 𝔛 i).symm z.val)).choose_spec
      rw [extendValue_eq _ i hz k hk]
      exact (f.property.2 i (e k) z.val ⟨⟨hz, mem_univ _⟩, ⟨hk, mem_univ _⟩⟩).symm)

/-! ### Restricted densities and partitions -/

/-- The area density restricted to the sub-atlas. -/
def restrictArea (A : ComplexFibreSmoothAreaDensity 𝔛) :
    ComplexFibreSmoothAreaDensity (restrictAtlas 𝔛 e hc) where
  weight k := A.weight (e k)
  smooth k := A.smooth (e k)
  positive k := A.positive (e k)
  transition k l := A.transition (e k) (e l)

/-- The line metric restricted to the sub-atlas. -/
def restrictMetric (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) :
    ComplexFibreSmoothLineCoefficientMetric (restrictAtlas 𝔛 e hc) where
  weight k := H.weight (e k)
  smooth k := H.smooth (e k)
  positive k := H.positive (e k)
  transition k l := H.transition (e k) (e l)

/-- A partition of the sub-atlas, as a weight family on `𝔛`. -/
def pushFamily (P' : ComplexFibreFiniteFramePartition (restrictAtlas 𝔛 e hc)) :
    ChartWeightFamily 𝔛 where
  K := P'.frames
  chart k := e k.val
  weight := P'.weight
  continuous := partitionWeight_continuous _ P'
  sum_one := P'.sum_one
  support := P'.support

variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (P' : ComplexFibreFiniteFramePartition (restrictAtlas 𝔛 e hc))
  (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem restrict_scalarEnergy (f : SmoothSection 𝔛) :
    complexFibreIntegratedScalarEnergy (restrictAtlas 𝔛 e hc) P' (restrictArea 𝔛 e hc A)
        (restrictMetric 𝔛 e hc H) (restrictSection 𝔛 e hc f) =
      (pushFamily 𝔛 e hc P').familyIntegral (complexFibreLineScalarEnergyDensity 𝔛 A H f) := rfl

/-- The `∂̄`-density of the restricted section is literally the restricted density (the chosen
smooth representatives coincide). -/
theorem restrict_dbarDensity (f : SmoothSection 𝔛) (k : κ) (z : ℂ) :
    complexFibreLineDbarEnergyDensity 𝔛 H f (e k) z =
      complexFibreLineDbarEnergyDensity (restrictAtlas 𝔛 e hc) (restrictMetric 𝔛 e hc H)
        (restrictSection 𝔛 e hc f) k z := rfl

theorem restrict_dbarEnergy (f : SmoothSection 𝔛) :
    complexFibreIntegratedDbarEnergy (restrictAtlas 𝔛 e hc) P' (restrictMetric 𝔛 e hc H)
        (restrictSection 𝔛 e hc f) =
      (pushFamily 𝔛 e hc P').familyIntegral (complexFibreLineDbarEnergyDensity 𝔛 H f) := rfl

/-- **Restriction to a sub-atlas is an energy equivalence**, for any partitions. -/
def restrictEnergySectionEquiv :
    EnergySectionEquiv 𝔛 P A H (restrictAtlas 𝔛 e hc) P' (restrictArea 𝔛 e hc A)
      (restrictMetric 𝔛 e hc H) where
  toEquiv := restrictSectionEquiv 𝔛 e hc
  scalarEnergy f := by
    change complexFibreIntegratedScalarEnergy (restrictAtlas 𝔛 e hc) P' (restrictArea 𝔛 e hc A)
        (restrictMetric 𝔛 e hc H) (restrictSection 𝔛 e hc f) = _
    rw [restrict_scalarEnergy, scalarEnergy_eq_familyIntegral,
      (ChartWeightFamily.ofPartition 𝔛 P).familyIntegral_eq (pushFamily 𝔛 e hc P')
        (scalarDensityLaw 𝔛 A H f)]
  dbarEnergy f := by
    change complexFibreIntegratedDbarEnergy (restrictAtlas 𝔛 e hc) P'
        (restrictMetric 𝔛 e hc H) (restrictSection 𝔛 e hc f) = _
    rw [restrict_dbarEnergy, dbarEnergy_eq_familyIntegral,
      (ChartWeightFamily.ofPartition 𝔛 P).familyIntegral_eq (pushFamily 𝔛 e hc P')
        (dbarDensityLaw 𝔛 H f)]

/-! ### Common refinement -/

variable {𝔛}

/-- Two sub-atlas data whose densities are the restrictions (on chart targets) of one pair of
densities on a common line atlas: the precise "same surface, same line, same metrics". -/
structure CommonAtlasData {κ₁ κ₂ : Type} (e₁ : κ₁ → 𝔛.ι) (e₂ : κ₂ → 𝔛.ι)
    (hc₁ : ∀ p : 𝔐, ∃ k, p ∈ (complexFibreLineFrameChart 𝔛 (e₁ k)).source)
    (hc₂ : ∀ p : 𝔐, ∃ k, p ∈ (complexFibreLineFrameChart 𝔛 (e₂ k)).source)
    (A₁ : ComplexFibreSmoothAreaDensity (restrictAtlas 𝔛 e₁ hc₁))
    (H₁ : ComplexFibreSmoothLineCoefficientMetric (restrictAtlas 𝔛 e₁ hc₁))
    (A₂ : ComplexFibreSmoothAreaDensity (restrictAtlas 𝔛 e₂ hc₂))
    (H₂ : ComplexFibreSmoothLineCoefficientMetric (restrictAtlas 𝔛 e₂ hc₂)) where
  partition : ComplexFibreFiniteFramePartition 𝔛
  area : ComplexFibreSmoothAreaDensity 𝔛
  metric : ComplexFibreSmoothLineCoefficientMetric 𝔛
  area₁ : AreaAgree _ (restrictArea 𝔛 e₁ hc₁ area) A₁
  metric₁ : MetricAgree _ (restrictMetric 𝔛 e₁ hc₁ metric) H₁
  area₂ : AreaAgree _ (restrictArea 𝔛 e₂ hc₂ area) A₂
  metric₂ : MetricAgree _ (restrictMetric 𝔛 e₂ hc₂ metric) H₂

section Common

variable {κ₁ κ₂ : Type} {e₁ : κ₁ → 𝔛.ι} {e₂ : κ₂ → 𝔛.ι}
  {hc₁ : ∀ p : 𝔐, ∃ k, p ∈ (complexFibreLineFrameChart 𝔛 (e₁ k)).source}
  {hc₂ : ∀ p : 𝔐, ∃ k, p ∈ (complexFibreLineFrameChart 𝔛 (e₂ k)).source}
  (P₁ : ComplexFibreFiniteFramePartition (restrictAtlas 𝔛 e₁ hc₁))
  {A₁ : ComplexFibreSmoothAreaDensity (restrictAtlas 𝔛 e₁ hc₁)}
  {H₁ : ComplexFibreSmoothLineCoefficientMetric (restrictAtlas 𝔛 e₁ hc₁)}
  (P₂ : ComplexFibreFiniteFramePartition (restrictAtlas 𝔛 e₂ hc₂))
  {A₂ : ComplexFibreSmoothAreaDensity (restrictAtlas 𝔛 e₂ hc₂)}
  {H₂ : ComplexFibreSmoothLineCoefficientMetric (restrictAtlas 𝔛 e₂ hc₂)}
  (C : CommonAtlasData e₁ e₂ hc₁ hc₂ A₁ H₁ A₂ H₂)

/-- The energy equivalence between the two sub-atlas data (through the common atlas). -/
def CommonAtlasData.energyEquiv :
    EnergySectionEquiv (restrictAtlas 𝔛 e₁ hc₁) P₁ A₁ H₁ (restrictAtlas 𝔛 e₂ hc₂) P₂ A₂ H₂ :=
  (((partitionEnergySectionEquiv P₁ P₁ C.area₁ C.metric₁).symm.trans
    (restrictEnergySectionEquiv 𝔛 e₁ hc₁ C.partition P₁ C.area C.metric).symm).trans
    (restrictEnergySectionEquiv 𝔛 e₂ hc₂ C.partition P₂ C.area C.metric)).trans
    (partitionEnergySectionEquiv P₂ P₂ C.area₂ C.metric₂)

include C in
/-- **Atlas and partition independence of all AtlasPort spectral invariants.** -/
theorem spectralInvariants_of_common_atlas :
    complexFibreIntegratedZetaDeterminant (restrictAtlas 𝔛 e₁ hc₁) P₁ A₁ H₁ =
        complexFibreIntegratedZetaDeterminant (restrictAtlas 𝔛 e₂ hc₂) P₂ A₂ H₂ ∧
      Lemma62Surface.zetaZero (restrictAtlas 𝔛 e₁ hc₁) P₁ A₁ H₁ =
        Lemma62Surface.zetaZero (restrictAtlas 𝔛 e₂ hc₂) P₂ A₂ H₂ ∧
      Lemma62Surface.vol (restrictAtlas 𝔛 e₁ hc₁) P₁ A₁ =
        Lemma62Surface.vol (restrictAtlas 𝔛 e₂ hc₂) P₂ A₂ ∧
      Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue (restrictAtlas 𝔛 e₁ hc₁)
            P₁ A₁ H₁)) =
        Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue (restrictAtlas 𝔛 e₂ hc₂)
            P₂ A₂ H₂)) ∧
      PaperJ.paperLogDet (restrictAtlas 𝔛 e₁ hc₁) P₁ A₁ H₁ =
        PaperJ.paperLogDet (restrictAtlas 𝔛 e₂ hc₂) P₂ A₂ H₂ ∧
      PaperJ.paperStructureConst (restrictAtlas 𝔛 e₁ hc₁) P₁ A₁ H₁ =
        PaperJ.paperStructureConst (restrictAtlas 𝔛 e₂ hc₂) P₂ A₂ H₂ :=
  spectralInvariants_of_sectionEquiv (C.energyEquiv P₁ P₂)

end Common

end ArithCoh.Archimedean.AtlasPort.AtlasIndependence
