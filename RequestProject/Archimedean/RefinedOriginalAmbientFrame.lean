import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore
import RequestProject.Archimedean.ComplexFibreExtendedConormal

/-!
# The original ambient canonical frame on an actual refined complex chart

The refinement retains its actual section-ring map. Its map to the arithmetic
standard projective chart is constructed from the chart's affine spectrum
isomorphism and the restriction of the original composite projective map.
The factorization triangle is proved here, rather than supplied as data.

The resulting frame is the pullback of the original `PNTwist_restrict` frame,
followed by the canonical pullback comparison for the structure-module unit.
In particular, neither an arbitrary line isomorphism nor an ambient
factorization is an input.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)

/-- The actual refined chart maps to the original arithmetic projective
standard open. This map uses the original embedding, before any identification
of a complex projective ambient scheme with a polynomial model. -/
def refinedOriginalAmbientChartMap :
    Spec T ⟶ (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i).toScheme :=
  Spec.map f ≫
    (complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i).isoSpec.inv ≫
      ((complexFibreι C.toProjectiveFlatRelativeCurve σ ≫ C.embedding) ∣_
        ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)

/-- The constructed arithmetic-chart map factors the actual composite of
the refinement, the original complex-fibre projection, and the embedding. -/
@[reassoc] theorem refinedOriginalAmbientChartMap_ι :
    refinedOriginalAmbientChartMap C σ i f ≫
        (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i).ι =
      refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ ≫ C.embedding := by
  simp only [refinedOriginalAmbientChartMap, refinedChartMap,
    IsAffineOpen.fromSpec, Category.assoc, morphismRestrict_ι]
  rfl

/-- The same internally proved triangle in the direction used by pullback
congruence. There is no externally supplied factorization premise. -/
theorem refinedOriginalAmbientChart_triangle :
    refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ ≫ C.embedding =
      refinedOriginalAmbientChartMap C σ i f ≫
        (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i).ι :=
  (refinedOriginalAmbientChartMap_ι C σ i f).symm

variable [IsOpenImmersion (Spec.map f)]

/-- Restricting an actual original ambient pullback to the refined complex
chart is canonically the pullback of its original standard-open restriction.
All three original geometric maps remain explicit in this comparison. -/
def refinedOriginalAmbientRestrictionIso
    (M : (ArithCoh.Projective.space (𝓞 K) C.dimension).Modules) :
    (complexLine C.toProjectiveFlatRelativeCurve σ
      ((Scheme.Modules.pullback C.embedding).obj M)).restrict
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) ≅
      (Scheme.Modules.pullback (refinedOriginalAmbientChartMap C σ i f)).obj
        (M.restrict (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i).ι) :=
  (Scheme.Modules.restrictFunctorIsoPullback
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f)).app
        (complexLine C.toProjectiveFlatRelativeCurve σ
          ((Scheme.Modules.pullback C.embedding).obj M)) ≪≫
    (Scheme.Modules.pullback
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f)).mapIso
        ((Scheme.Modules.pullbackComp
          (complexFibreι C.toProjectiveFlatRelativeCurve σ) C.embedding).app M) ≪≫
    (Scheme.Modules.pullbackComp
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f)
      (complexFibreι C.toProjectiveFlatRelativeCurve σ ≫ C.embedding)).app M ≪≫
    (Scheme.Modules.pullbackCongr
      (refinedOriginalAmbientChart_triangle C σ i f)).app M ≪≫
    (Scheme.Modules.pullbackComp (refinedOriginalAmbientChartMap C σ i f)
      (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i).ι).symm.app M ≪≫
    (Scheme.Modules.pullback (refinedOriginalAmbientChartMap C σ i f)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback
        (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i).ι).symm.app M)

/-- The genuine standard-projective-twist frame of the original arithmetic
ambient canonical line on the actual refined complex chart. The final unit
normalization is the canonical `pullbackUnitIso`. -/
def refinedOriginalAmbientFrame :
    (complexLine C.toProjectiveFlatRelativeCurve σ
      (arithmeticAmbientCanonical C)).restrict
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) ≅
      SheafOfModules.unit (Spec T).ringCatSheaf :=
  refinedOriginalAmbientRestrictionIso C σ i f
      (ArithCoh.Projective.omegaPN (𝓞 K) C.dimension) ≪≫
    (Scheme.Modules.pullback (refinedOriginalAmbientChartMap C σ i f)).mapIso
      (ArithCoh.Projective.PNTwist_restrict (𝓞 K) C.dimension
        (-((C.dimension : ℤ) + 1)) i) ≪≫
    pullbackUnitIso (refinedOriginalAmbientChartMap C σ i f)

end ArithCoh.Archimedean
