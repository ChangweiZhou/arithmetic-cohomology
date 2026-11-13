import RequestProject.Archimedean.ThetaFamily.OriginalDivisorPhysicalTransitionAnalytic

/-!
# Analytic realization of the original diagonal-minus-fixed family

One constructed diagonal frame and one radius determine the actual physical
product cover. Both sheaves consist independently of fibre-valued sections
with analytic original frame coefficients. The comparison, its local scalar
trivializations and its parameter restriction square are constructed from
the proved transition of these same original frames.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite Set Metric TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology
namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
open TwoFrameFibreSectionSheaf ScalarAnalyticFibreSections

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local instance realizationPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local notation "T" => tensorScheme C σ hSmooth p
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)
local notation "d" => complexFibreChosenChart C σ hSmooth p

/-- The actual common Cartier frame and physical radius used by the realization. -/
structure OriginalDivisorFrameChoice where
  b : Γ(T, ⊤)
  v : Γ(T, (T).basicOpen b)
  τ : Γ((I).toModules, (T).basicOpen v)
  frame : Scheme.Modules.IsFrameOn τ ((T).basicOpen v)
  equation : (I).toModulesι.app ((T).basicOpen v) τ =
    coordinateFrameSection C σ hSmooth p b v
  r : ℝ
  positive : 0 < r
  target : ball (0 : ℂ) r ⊆ (d).chart.target
  membership : ∀ w ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r,
    productPoint C σ hSmooth p w default ∈ (T).basicOpen v

/-- All frame and domain data are constructed from the actual diagonal ideal. -/
def originalDivisorFrameChoice : OriginalDivisorFrameChoice C σ hSmooth p :=
  Classical.choice (by
    obtain ⟨b, v, _, τ, hτ, hι, r, hr, hdom, hmem⟩ :=
      tensorDiagonal_exists_moduleFrame C σ hSmooth p
    have hsub : ball (0 : ℂ) r ⊆ (d).chart.target := by
      intro z hz
      exact (hdom (show (z, (0 : ℂ)) ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r from
        ⟨hz, mem_ball_self hr⟩)).1.1
    exact ⟨⟨b, v, τ, hτ, hι, r, hr, hsub, hmem⟩⟩)

local notation "R" => originalDivisorFrameChoice C σ hSmooth p
local notation "B" => originalDivisorPhysicalBase C σ (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p))
local notation "F" => originalDivisorPhysicalFamilyFibres C σ hSmooth p (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p))
local notation "G" => originalDivisorPhysicalPointFibres C σ hSmooth p (OriginalDivisorFrameChoice.r (originalDivisorFrameChoice C σ hSmooth p))
local notation "MI" => ModelWithCorners.prod (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ))
local instance realizationProductCharts : ChartedSpace (ModelProd ℂ ℂ) B :=
  originalDivisorPhysicalChartedSpace C σ hSmooth (R).r
local notation "P" => analyticGerms (M := B) MI

/-- The two actual original fibre families carry their proved common transition. -/
def originalDivisorRealizationData : Data («B» := B) F G :=
  originalDivisorPhysicalTwoFrameData C σ hSmooth p (R).b (R).v (R).τ
    (R).frame (R).equation (R).r (R).positive (R).target (R).membership
local notation "D" => originalDivisorRealizationData C σ hSmooth p

/-- Joint analyticity belongs to the literal transition of the constructed family. -/
theorem originalDivisorRealization_transition_analytic : (P).pred (D).transition :=
  originalDivisorPhysicalTwoFrameData_transition_analytic C σ hSmooth p
    (R).b (R).v (R).τ (R).frame (R).equation (R).r (R).positive (R).target (R).membership

/-- Analytic sections in the genuine fibres of the original global family. -/
def originalDivisorFamilyAnalyticSheaf : TopCat.Sheaf (Type 0) B :=
  sectionSheaf F (D).opens (D).familyCoord P

/-- Independently defined analytic sections in the original point-divisor fibres. -/
def originalPointFamilyAnalyticSheaf : TopCat.Sheaf (Type 0) B :=
  sectionSheaf G (D).opens (D).originalCoord P

/-- The framewise realization is constructed on the actual product base. -/
def originalDivisorAnalyticRealizationIso :
    originalDivisorFamilyAnalyticSheaf C σ hSmooth p ≅
      originalPointFamilyAnalyticSheaf C σ hSmooth p :=
  sectionSheafIso D P

/-- The realization is the identity in the two original scalar coordinates. -/
theorem originalDivisorAnalyticRealization_coordinate (i : Bool)
    (x : (D).opens i) (v : F x.val) :
    (D).originalCoord i x (fibreEquiv D x.val v) = (D).familyCoord i x v :=
  originalCoord_fibreEquiv D i x v

/-- Every actual family frame gives the displayed local analytic trivialization. -/
def originalDivisorFamily_localTrivialization (i : Bool) (V : Opens B)
    (hV : V ≤ (D).opens i) :
    sectionSubmodule F (D).opens (D).familyCoord P (analyticGerms_linear (M := B) MI) V ≃ₗ[ℂ]
      scalarSectionSubmodule (M := B) MI V :=
  familyFrameSectionLinearEquiv (M := B) MI D
    (originalDivisorRealization_transition_analytic C σ hSmooth p) i V hV

/-- The independently defined point-family side is locally free on the same cover. -/
def originalPointFamily_localTrivialization (i : Bool) (V : Opens B)
    (hV : V ≤ (D).opens i) :
    sectionSubmodule G (D).opens (D).originalCoord P (analyticGerms_linear (M := B) MI) V ≃ₗ[ℂ]
      scalarSectionSubmodule (M := B) MI V :=
  originalFrameSectionLinearEquiv (M := B) MI D
    (originalDivisorRealization_transition_analytic C σ hSmooth p) i V hV

/-- The same realization preserves multiplication by every analytic scalar. -/
theorem originalDivisorAnalyticRealization_scalar (V : Opens B)
    (a : scalarSectionSubmodule (M := B) MI V)
    (s : sectionSubmodule F (D).opens (D).familyCoord P (analyticGerms_linear (M := B) MI) V)
    (x : V) :
    fibreEquiv D x.val (a.val x • s.val x) =
      a.val x • fibreEquiv D x.val (s.val x) :=
  (fibreEquiv D x.val).map_smul _ _

/-- The actual bounded parameter slice preserves the constructed realization. -/
theorem originalDivisorAnalyticRealization_parameter_square
    (a : ℂ) (ha : ‖a‖ < (R).r / 4) (V : Opens B)
    (s : Sections F (D).opens (D).familyCoord P V) :
    letI := complexFibreChartedSpace C σ hSmooth
    restrictParameter («B» := B) (Y := TopCat.of (ComplexRationalPoint C σ))
      (originalCurveSlice C σ (R).r a ha)
      (originalCurveSlice_contMDiff C σ hSmooth (R).r a ha).continuous
      G (D).opens (D).originalCoord P
      (analyticGerms (M := ComplexRationalPoint C σ) (𝓘(ℂ, ℂ)))
      (originalCurveSlice_preserves C σ hSmooth (R).r a ha) V
      (sectionEquiv («B» := B) D P V s) =
    sectionEquiv («B» := TopCat.of (ComplexRationalPoint C σ))
      (Data.pullback («B» := B) (Y := TopCat.of (ComplexRationalPoint C σ))
      (originalCurveSlice C σ (R).r a ha)
      (originalCurveSlice_contMDiff C σ hSmooth (R).r a ha).continuous D)
      (analyticGerms (M := ComplexRationalPoint C σ) (𝓘(ℂ, ℂ)))
      (preimageOpen («B» := B) (Y := TopCat.of (ComplexRationalPoint C σ))
        (originalCurveSlice C σ (R).r a ha)
        (originalCurveSlice_contMDiff C σ hSmooth (R).r a ha).continuous V)
      (restrictParameter («B» := B) (Y := TopCat.of (ComplexRationalPoint C σ))
      (originalCurveSlice C σ (R).r a ha)
        (originalCurveSlice_contMDiff C σ hSmooth (R).r a ha).continuous
        F (D).opens (D).familyCoord P
        (analyticGerms (M := ComplexRationalPoint C σ) (𝓘(ℂ, ℂ)))
        (originalCurveSlice_preserves C σ hSmooth (R).r a ha) V s) := by
  letI := complexFibreChartedSpace C σ hSmooth
  exact originalCurveSlice_parameter_square C σ hSmooth (R).r a ha D V s

/-- The restricted target fibre is literally the independently original O(q-p) fibre. -/
theorem originalPointFamily_slice_carrier (a : ℂ) (ha : ‖a‖ < (R).r / 4)
    (x : ComplexRationalPoint C σ) :
    G (originalCurveSlice C σ (R).r a ha x) =
      GeometricComplexPointFibre
        (originalPointDivisorLine C σ p (originalChartPoint C σ hSmooth p a)) x.val := rfl

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
