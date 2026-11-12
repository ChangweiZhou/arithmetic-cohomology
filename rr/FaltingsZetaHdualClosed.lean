import FaltingsZetaR3Model
import FaltingsZetaH1ChartSections
import RequestProject.Deligne.FRR.ZR3ChartInter
import FaltingsR08Corollary

/-! # Row Z15 `hdual`, closed: FRR's `hdual` with no named hypotheses

* `frrZChartModel`: the (R3) chart model `FrrZChartModel … d hxV B` from `frrR3ChartSections` (Deligne handoff,
  session 17), on the charts `V₀ = frrZKChartV0`, `V₁ = frrZKChartV1` with FRR's cover data of `O(D)`.
* **`frrZ_hdual`**: `h¹(D) = h⁰(κ − D)` for every finite divisor `D` (`κ = frrZKappaFRR`), from
  `frrZ_hdual_of_chartSections`.
* **`frrZetaFacts_closed`**: `FaltingsZetaGenericCurveFacts` (the input `hF` of the R08 Corollary chain).
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus ArithCoh.Archimedean.H1BaseChange
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open ArithCoh.Deligne ArithCoh.Deligne.FRR ArithCoh.Deligne.A06 ArithCoh.RelativeCanonical
open scoped Classical TensorProduct

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (hGI : GeometricallyIrreducible (genericFibreMap C))

attribute [local instance] frrZConstAlgebra frrZConstAlgebraK

/-- **The (R3) chart model** of `L_σ = O(D)_σ` on `W₀`, `W₁` (Deligne's `frrR3ChartSections`). -/
def frrZChartModel (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    FrrZChartModel C hregular hdim σ hSmooth hGI d hxV B :=
  letI : Algebra K ℂ := σ.toAlgebra
  frrR3ChartSections (σ := σ)
    (RR.divisorSheaf_locallyRankOne C hregular hdim (includeFinite (RR.Prime C) (InfinitePlace K) d))
    (frrZ_cover_generic hxV) (frrZRepD C hregular hdim d hxV B).choose_spec.1 (frrZ_const_eq_germ C)
    (frrZRepD C hregular hdim d hxV B).choose_spec.2.some (genericPoint C.X)
    (frrZKChartV0_affine C σ hSmooth) (frrZKChartV1_affine C σ hSmooth) (frrR3_chartV01_affine C σ hSmooth)
    (frrZ_hη C hregular hdim σ hSmooth hGI).1 (frrZ_hη C hregular hdim σ hSmooth hGI).2
    (frrZI0_le_I01 C hregular hdim σ hSmooth hGI d hxV B) (frrZI1_le_I01 C hregular hdim σ hSmooth hGI d hxV B)
    (frrR3_W0_eq C σ hSmooth) (frrR3_W1_eq C σ hSmooth)

/-- **FRR's `hdual`, closed** (`κ = frrZKappaFRR`): `h¹(D) = h⁰(κ − D)` for every finite divisor `D`. -/
theorem frrZ_hdual :
    ∀ d, faltingsZetaH1 C hregular hdim d =
      faltingsZetaH0 C hregular hdim (frrZKappaFRR C hregular hdim σ hSmooth hGI - d) :=
  frrZ_hdual_of_chartSections C hregular hdim σ hSmooth hGI
    fun d _ hxV B => frrZChartModel C hregular hdim σ hSmooth hGI d hxV B

include σ hSmooth hGI in
/-- **`FaltingsZetaGenericCurveFacts`, closed** (the `hF` input of `faltingsRRCorollary_of_R08_actual`). -/
theorem frrZetaFacts_closed : FaltingsZetaGenericCurveFacts C hregular hdim :=
  frrZetaFacts_of_dual C hregular hdim σ hSmooth hGI _ (frrZ_hdual C hregular hdim σ hSmooth hGI)

end ArithCoh.Faltings.Zeta

namespace ArithCoh.Faltings.R08
open ArithCoh.SerreLambda ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections ArithCoh.Faltings.Theorem2
open ArithCoh.Faltings.Zeta ArithCoh.Faltings.RRCorollary
open MeasureTheory Set Metric

section ClosedCorollary
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance faltingsR08ClosedTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance faltingsR08ClosedMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C₀ w.embedding) :=
  borel (ComplexRationalPoint C₀ w.embedding)
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding
      (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (omega_rel : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)

local notation "hCon" => fun (w : InfinitePlace K) =>
  complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI
local notation "I'" => actualRRIntersection C₀ hregular hdim hSmooth P A hCon

include omega_rel eOmega in
/-- **The Corollary to Theorem 3, corrected chain, with `hF` (hence `hdual`) discharged**:
`faltingsRRCorollary_of_R08_actual` with `hF := frrZetaFacts_closed` at an arbitrary complex embedding. -/
theorem faltingsRRCorollary_of_R08_actual_closed (D : RR.Divisor C₀)
    (hDdeg : 0 < faltingsZetaDegree C₀ hregular hdim D.1)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w univ = 1)
    (hD : 0 < (I').pair D D)
    (In : FaltingsR08ActualCorollaryInput C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D) :
    FaltingsRRCorollaryConclusion C hregular hSmooth P A D :=
  faltingsRRCorollary_of_R08_actual C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI omega_rel eOmega D
    (frrZetaFacts_closed C₀ hregular hdim (Classical.arbitrary (InfinitePlace K)).embedding hSmooth hGI)
    hDdeg hμ1 hD In

end ClosedCorollary
end ArithCoh.Faltings.R08

#print axioms ArithCoh.Faltings.Zeta.frrZ_hdual
#print axioms ArithCoh.Faltings.Zeta.frrZetaFacts_closed
#print axioms ArithCoh.Faltings.R08.faltingsRRCorollary_of_R08_actual_closed
