import FaltingsRROriginalQuotientRowMorphism
import FaltingsOriginalCoefficientHomNaturality
import RequestProject.ClosedImmersion.DerivedTransport

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
local macro "originalCoefficientSquare%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCoefficientHomNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.originalCoefficientMap_naturality)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/- CHECKED COMPONENT SOURCE insertion fragment after the original quotient/kernel owners.
This pins the actual direct-fibre row used to transport original Cech lifts.
It supplies no exactness/base-change/connecting compatibility hypothesis. -/

/-- The literal sheaf map underlying the original direct-to-original H map,
before applying the closed-immersion cohomology equivalence. -/
private def arithmeticDirectOriginalCoefficient (L : C.X.Modules) :
    directComplexLine C σ L ⟶
      pushforward (complexFibreDirectIso C σ).hom (complexLine C σ L) :=
  (Scheme.Modules.restrictAdjunction (complexFibreDirectIso C σ).hom).unit.app
      (directComplexLine C σ L) ≫
    (Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom).map
      (((Scheme.Modules.restrictFunctorIsoPullback (complexFibreDirectIso C σ).hom).app
          (directComplexLine C σ L) ≪≫ complexLineDirectBaseChangeIso C σ L).hom)

/-- Naturality of that fixed coefficient map, by the same unit and pullback
component naturality already used in the original H-map endpoint. -/
private theorem arithmeticDirectOriginalCoefficient_naturality
    {L L' : C.X.Modules} (u : L ⟶ L') :
    (Scheme.Modules.pullback (RelativeRectangle.first C.f
        (complexArithmeticBaseMap K σ))).map u ≫
      arithmeticDirectOriginalCoefficient C σ L' =
    arithmeticDirectOriginalCoefficient C σ L ≫
      (Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom).map
        ((Scheme.Modules.pullback (complexFibreι C σ)).map u) := by
  let i := (complexFibreDirectIso C σ).hom
  let F := Scheme.Modules.pullback
    (RelativeRectangle.first C.f (complexArithmeticBaseMap K σ))
  let P := Scheme.Modules.pushforward i
  have hu := (Scheme.Modules.restrictAdjunction i).unit.naturality (F.map u)
  dsimp only [Functor.id_map, Functor.comp_map] at hu
  have hc := originalCoefficientSquare% C σ u
  dsimp only [arithmeticDirectOriginalCoefficient]
  -- Only the displayed object/first-projection aliases in the accepted
  -- unit equation and coefficient square are exposed.
  dsimp only [F, i, P, RelativeRectangle.first, directComplexLine] at hu hc ⊢
  rw [← Category.assoc, hu, Category.assoc, ← Functor.map_comp, hc,
    Functor.map_comp, Category.assoc]



/-- The actual row receiving the original tensorized lifts. The coefficient
maps are fixed by the original pullback unit and κ/id/Q, with no choice of
comparison maps or assumption that κ is an isomorphism. -/
private def arithmeticDirectInsertionRowMorphism
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) :
    (insertionSequence E.ι N).map
        (Scheme.Modules.pullback (RelativeRectangle.first C.f
          (complexArithmeticBaseMap K σ))) ⟶
      (insertionSequence (arithmeticComplexSupportInclusion C σ E)
        (complexLine C σ N)).map
          (Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom) where
  τ₁ := arithmeticDirectOriginalCoefficient C σ (twistDown E.ι N) ≫
    (Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom).map
      (arithmeticOriginalKernelSheafMap C σ E N)
  τ₂ := arithmeticDirectOriginalCoefficient C σ N
  τ₃ := arithmeticDirectOriginalCoefficient C σ (restrictQuot E.ι N) ≫
    (Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom).map
      (arithmeticOriginalQuotientSheafMap C σ E N)
  comm₁₂ := by
    dsimp only [ShortComplex.map_f]
    rw [Category.assoc, ← Functor.map_comp, arithmeticOriginalKernelSheafMap_inclusion]
    exact (arithmeticDirectOriginalCoefficient_naturality C σ
      (insertionSequence E.ι N).f).symm
  comm₂₃ := by
    dsimp only [ShortComplex.map_g, insertionSequence, ShortComplex.kernelSequence]
    have hn := arithmeticDirectOriginalCoefficient_naturality C σ
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)
    dsimp only [Functor.id_obj, Functor.comp_obj, restrictQuot] at hn ⊢
    rw [← arithmeticOriginalQuotientSheafMap_unit C σ E N, Functor.map_comp,
      ← Category.assoc]
    have hpost := congrArg (fun k => k ≫
      (Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom).map
        (arithmeticOriginalQuotientSheafMap C σ E N)) hn.symm
    simpa only [Category.assoc] using hpost

#print axioms arithmeticDirectOriginalCoefficient
#print axioms arithmeticDirectOriginalCoefficient_naturality
#print axioms arithmeticDirectInsertionRowMorphism
end ArithCoh.Faltings.RiemannRochConstruction
