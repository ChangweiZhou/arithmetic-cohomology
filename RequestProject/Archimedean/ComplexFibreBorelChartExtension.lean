module

public import RequestProject.Archimedean.ComplexFibreGlobalAreaMeasure
public import RequestProject.Archimedean.ComplexFibreChartComplexJacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Borel L1 chart extension for the original global geometric area

The original global area is a finite sum of actual inverse-chart pushforwards.
A compactly supported Borel L1 function in one original chart is extended by
zero on original geometric points. Integrability follows by the actual
Jacobian integrability equivalence on every overlap, not by assuming continuity
of the function or applying a continuous-test integration theorem.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance borelChartExtensionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance borelChartExtensionPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance borelChartExtensionPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- Literal chart extension, zero off the chosen original chart source. -/
def complexFibreBorelChartExtension
    (j : ComplexFibreLineFrameChartIndex C σ L) (g : ℂ → ℂ) :
    ComplexRationalPoint C σ → ℂ :=
  (complexFibreLineFrameChart C σ hSmooth L j).source.indicator
    (fun p => g (complexFibreLineFrameChart C σ hSmooth L j p))

theorem complexFibreBorelChartExtension_apply
    (j : ComplexFibreLineFrameChartIndex C σ L) (g : ℂ → ℂ)
    {p : ComplexRationalPoint C σ}
    (hp : p ∈ (complexFibreLineFrameChart C σ hSmooth L j).source) :
    complexFibreBorelChartExtension C σ hSmooth L j g p =
      g (complexFibreLineFrameChart C σ hSmooth L j p) :=
  Set.indicator_of_mem hp _

theorem complexFibreBorelChartExtension_eq_zero
    (j : ComplexFibreLineFrameChartIndex C σ L) (g : ℂ → ℂ)
    {p : ComplexRationalPoint C σ}
    (hp : p ∉ (complexFibreLineFrameChart C σ hSmooth L j).source) :
    complexFibreBorelChartExtension C σ hSmooth L j g p = 0 :=
  Set.indicator_of_notMem hp _

/-- Only the actual chart on its open source is used for Borel measurability. -/
theorem complexFibreBorelChartExtension_measurable
    (j : ComplexFibreLineFrameChartIndex C σ L) (g : ℂ → ℂ) (hg : Measurable g) :
    Measurable (complexFibreBorelChartExtension C σ hSmooth L j g) := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L j
  let q : ComplexRationalPoint C σ → ℂ := φ.source.piecewise φ (fun _ => 0)
  have hq : Measurable q :=
    φ.continuousOn.measurable_piecewise continuousOn_const φ.open_source.measurableSet
  have heq : complexFibreBorelChartExtension C σ hSmooth L j g =
      φ.source.indicator (g ∘ q) := by
    funext p
    change φ.source.indicator (fun x => g (φ x)) p = φ.source.indicator (g ∘ q) p
    by_cases hp : p ∈ φ.source
    · simp only [Set.indicator_of_mem hp, Function.comp_apply, q,
        Set.piecewise_eq_of_mem _ _ _ hp]
    · simp only [Set.indicator_of_notMem hp]
  rw [heq]
  exact (hg.comp hq).indicator φ.open_source.measurableSet

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)

/-- The receiving coefficient is integrable even for a singular L1 input:
only its multiplier, not the input, is continuous on the compact support. -/
theorem complexFibreBorelChartExtension_receiving_integrable
    (j : ComplexFibreLineFrameChartIndex C σ L) (g : ℂ → ℂ)
    (hg : Integrable g volume) (S : Set ℂ) (hS : IsCompact S)
    (hSj : S ⊆ (complexFibreLineFrameChart C σ hSmooth L j).target)
    (hgzero : ∀ z, z ∉ S → g z = 0) (i : P.frames) :
    Integrable (fun z : ℂ =>
      (P.weight i ((complexFibreLineFrameChart C σ hSmooth L j).symm z) : ℂ) *
        (A.weight j z : ℂ) * g z) volume := by
  let φ := complexFibreLineFrameChart C σ hSmooth L j
  have hw : ContinuousOn (fun z =>
      (P.weight i (φ.symm z) : ℂ) * (A.weight j z : ℂ)) S :=
    (Complex.ofRealCLM.continuous.comp_continuousOn
      ((P.smooth i j).continuousOn.mono hSj)).mul
      (Complex.ofRealCLM.continuous.comp_continuousOn
        ((A.smooth j).continuousOn.mono hSj))
  have hi := IntegrableOn.continuousOn_mul hw hg.integrableOn hS
  exact hi.integrable_of_forall_notMem_eq_zero (fun z hz => by rw [hgzero z hz, mul_zero])

/-- Every actual partition chart has an integrable weighted pullback. The
proof uses the original overlap Jacobian, in the direction from the known
receiving-chart L1 integrand to the source chart. -/
theorem complexFibreBorelChartExtension_supported_integrable
    (j : ComplexFibreLineFrameChartIndex C σ L) (g : ℂ → ℂ)
    (hg : Integrable g volume) (S : Set ℂ) (hS : IsCompact S)
    (hSj : S ⊆ (complexFibreLineFrameChart C σ hSmooth L j).target)
    (hgzero : ∀ z, z ∉ S → g z = 0) (i : P.frames) :
    Integrable (fun z : ℂ =>
      (complexFibreSupportedAreaDensity C σ hSmooth L P A i z : ℂ) *
        complexFibreBorelChartExtension C σ hSmooth L j g
          ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z)) volume := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let T := (φ i.val).symm.trans (φ j)
  let G : ℂ → ℂ := fun z => (P.weight i ((φ j).symm z) : ℂ) * (A.weight j z : ℂ) * g z
  let H : ℂ → ℂ := fun z => (complexFibreSupportedAreaDensity C σ hSmooth L P A i z : ℂ) *
    complexFibreBorelChartExtension C σ hSmooth L j g ((φ i.val).symm z)
  have hG : Integrable G volume :=
    complexFibreBorelChartExtension_receiving_integrable C σ hSmooth L P A j g hg S hS hSj hgzero i
  have hpoint (z : ℂ) (hz : z ∈ T.source) :
      H z = (Complex.normSq (deriv T z) : ℂ) * G (T z) := by
    have hsource : (φ i.val).symm z ∈ (φ j).source := hz.2
    have hinv : (φ j).symm (T z) = (φ i.val).symm z := (φ j).left_inv hsource
    dsimp only [H, G]
    rw [complexFibreSupportedAreaDensity, Complex.ofReal_mul,
      complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz.1,
      complexFibreBorelChartExtension_apply C σ hSmooth L j g
        (p := (φ i.val).symm z) hsource,
      A.transition i.val j z hz, Complex.ofReal_mul, hinv]
    change _ * (_ * _) * g (T z) = _
    ring
  have hzero (z : ℂ) (hz : z ∉ T.source) : H z = 0 := by
    by_cases hi : z ∈ (φ i.val).target
    · have hj : (φ i.val).symm z ∉ (φ j).source := fun hj => hz ⟨hi, hj⟩
      dsimp only [H]
      rw [complexFibreBorelChartExtension_eq_zero C σ hSmooth L j g hj, mul_zero]
    · dsimp only [H]
      rw [complexFibreSupportedAreaDensity_eq_zero C σ hSmooth L P A i hi,
        Complex.ofReal_zero, zero_mul]
  have hiff := complexFibreFrameTransition_complex_integrable_image_iff
    C σ hSmooth L i.val j T.source T.open_source.measurableSet (Subset.rfl) G
  change IntegrableOn G (T '' T.source) ↔ _ at hiff
  rw [T.image_source_eq_target] at hiff
  have hsrc := hiff.mp hG.integrableOn
  have hH : IntegrableOn H T.source := hsrc.congr
    (ae_restrict_of_forall_mem T.open_source.measurableSet (fun z hz => (hpoint z hz).symm))
  exact hH.integrable_of_forall_notMem_eq_zero hzero

/-- Borel compact-chart L1 extension is integrable for the actual original
area, without continuity at a pole or an assumed global L1 condition. -/
theorem complexFibreBorelChartExtension_integrable
    (j : ComplexFibreLineFrameChartIndex C σ L) (g : ℂ → ℂ)
    (hgm : Measurable g) (hg : Integrable g volume) (S : Set ℂ) (hS : IsCompact S)
    (hSj : S ⊆ (complexFibreLineFrameChart C σ hSmooth L j).target)
    (hgzero : ∀ z, z ∉ S → g z = 0) :
    Integrable (complexFibreBorelChartExtension C σ hSmooth L j g)
      (complexFibreGlobalAreaMeasure C σ hSmooth L P A) := by
  classical
  let F := complexFibreBorelChartExtension C σ hSmooth L j g
  have hF : Measurable F := complexFibreBorelChartExtension_measurable C σ hSmooth L j g hgm
  rw [complexFibreGlobalAreaMeasure, integrable_finset_sum_measure]
  intro i _
  apply (integrable_map_measure hF.aestronglyMeasurable
    (complexFibreChartAreaInverse_aemeasurable C σ hSmooth L P A i)).mpr
  rw [complexFibreChartAreaMeasure, integrable_withDensity_iff_integrable_smul'
    (complexFibreSupportedAreaDensity_continuous C σ hSmooth L P A i).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal
    (complexFibreSupportedAreaDensity_nonneg C σ hSmooth L P A i _)]
  simpa only [Complex.real_smul, Function.comp_apply] using
    (complexFibreBorelChartExtension_supported_integrable C σ hSmooth L P A
      j g hg S hS hSj hgzero i).integrableOn

end ArithCoh.Archimedean
