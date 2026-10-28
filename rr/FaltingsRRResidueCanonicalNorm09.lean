import FaltingsRRResidueCanonicalNorm08

/-!
# Residue norm on `omegaAdj`: chart-independence, part IX (changing the refinement)

For two principal refinements `(a, r)` and `(a', r')` of the same chart `i`, with the same
regular-immersion chart `k`, and a common affine open `W` in both ranges, the Kähler images
in `Ω[Γ(W)]` of the two explicit frame differentials agree
(`principalKaehlerMap_frameDifferential_indep`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Faltings.ResidueCanonicalNorm

section Generic

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1)) {R : CommRingCat.{0}} [Algebra ℂ R]
  (k : C.regularImmersion.ι)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)

/-- The Kähler projection on the common receiver of a refinement `F`. -/
abbrev commonProjection (F : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ R) :=
  (ModuleCat.extendScalars F.hom).map (ModuleCat.ofHom (X := polynomialAmbientModule
      C.toProjectiveFlatRelativeCurve σ i)
    (Y := ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
      (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))
    (complexFibreCoordinatePolynomialExtension C.toProjectiveFlatRelativeCurve σ i).toKaehler)

include hSmooth in
/-- Two equal refinement maps, with any lifts, give the same Kähler value of the
frame lifts. -/
theorem commonFrameLift_value_eq
    (F F' : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ R) (hFF : F = F')
    [IsOpenImmersion (Spec.map F)] [IsOpenImmersion (Spec.map F')]
    (aR : Spec R ⟶ (conormalCover C k).toScheme) (aR' : Spec R ⟶ (conormalCover C k).toScheme)
    (hR : refinedChartMap C.toProjectiveFlatRelativeCurve σ i F ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = aR ≫ (conormalCover C k).ι)
    (hR' : refinedChartMap C.toProjectiveFlatRelativeCurve σ i F' ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = aR' ≫ (conormalCover C k).ι)
    (qR : Module.Basis (Fin 1) R ((ModuleCat.extendScalars F.hom).obj
      (ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
        (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))))
    (hF : ∀ c : ℂ, F (algebraMap ℂ _ c) = algebraMap ℂ R c)
    (hF' : ∀ c : ℂ, F' (algebraMap ℂ _ c) = algebraMap ℂ R c)
    (y : extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i F)
    (y' : extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i F')
    (hy : IsCommonFrameLift C σ i F k aR hR y) (hy' : IsCommonFrameLift C σ i F' k aR' hR' y') :
    commonKaehlerMap F hF (commonProjection C σ i F y) =
      commonKaehlerMap F' hF' (commonProjection C σ i F' y') := by
  subst hFF
  have ha : aR = aR' := (cancel_mono (conormalCover C k).ι).mp (hR.symm.trans hR')
  subst ha
  exact congrArg (commonKaehlerMap F hF)
    (commonFrameLift_unique C σ i F k aR hR hSmooth qR y y' hy hy')

end Generic

end ArithCoh.Faltings.ResidueCanonicalNorm
