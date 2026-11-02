import FaltingsDirectSingleApply
import FaltingsOriginalCoefficientHomNaturality
import FaltingsRROriginalQuotientRowMorphism

/-! Literal original insertion-arrow application. Reuses the checked original
value readback, restriction/closed-immersion chain, and coefficient square.
This is the direct-to-original part of sf/sh, in every degree. It does not
assume a kappa isomorphism or a connecting-map comparison. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.ClosedImmersion ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange ArithCoh.SheafCoh ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor

local macro "originalDirectH%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.directToOriginalComplexH)
local macro "originalSingleApply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsDirectSingleApply
    `ArithCoh.Faltings.RiemannRochConstruction.originalDirectH_single_apply)
local macro "originalChain%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsDirectOriginalChain
    `ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionClosedChain)
local macro "originalCoefficientSquare%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalCoefficientHomNaturality
    `ArithCoh.Faltings.RiemannRochConstruction.originalCoefficientMap_naturality)

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (E : RelEffCartierDivisor C.f) (N : C.X.Modules)
local notation "L" => twistDown E.ι N
local notation "u" => (insertionSequence E.ι N).f

/-- The accepted chain specialized to the literal two original coefficient
components, not an expanded functor-composition presentation of them. -/
private theorem actualInsertionDirectRaw_naturality (q : ℕ)
    (x : HR (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
      (directComplexLine C σ L) q) :
    H'map ((SheafOfModules.toSheaf _).map
      (((Scheme.Modules.restrictFunctorIsoPullback (complexFibreDirectIso C σ).hom).app
        (directComplexLine C σ N) ≪≫ complexLineDirectBaseChangeIso C σ N).hom)) q ⊤
      (closedImmersion_sheafH_equiv (complexFibreDirectIso C σ).hom
        ((directComplexLine C σ N).restrict (complexFibreDirectIso C σ).hom) q
        (H'map ((SheafOfModules.toSheaf _).map
          ((Scheme.Modules.restrictAdjunction (complexFibreDirectIso C σ).hom).unit.app
            (directComplexLine C σ N))) q ⊤
          (H'map ((SheafOfModules.toSheaf _).map
            ((Scheme.Modules.pullback (RelativeRectangle.first C.f
              (complexArithmeticBaseMap K σ))).map u)) q ⊤ x))) =
    H'map ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.pullback (complexFibreι C σ)).map u)) q ⊤
      (H'map ((SheafOfModules.toSheaf _).map
        (((Scheme.Modules.restrictFunctorIsoPullback (complexFibreDirectIso C σ).hom).app
          (directComplexLine C σ L) ≪≫ complexLineDirectBaseChangeIso C σ L).hom)) q ⊤
        (closedImmersion_sheafH_equiv (complexFibreDirectIso C σ).hom
          ((directComplexLine C σ L).restrict (complexFibreDirectIso C σ).hom) q
          (H'map ((SheafOfModules.toSheaf _).map
            ((Scheme.Modules.restrictAdjunction (complexFibreDirectIso C σ).hom).unit.app
              (directComplexLine C σ L))) q ⊤ x))) := by
  let i := (complexFibreDirectIso C σ).hom
  let F := Scheme.Modules.pullback (pullback.fst C.f (complexArithmeticBaseMap K σ))
  let G := Scheme.Modules.pullback (complexFibreι C σ)
  let a := ((Scheme.Modules.restrictFunctorIsoPullback i).app
    (directComplexLine C σ L) ≪≫ complexLineDirectBaseChangeIso C σ L).hom
  let b := ((Scheme.Modules.restrictFunctorIsoPullback i).app
    (directComplexLine C σ N) ≪≫ complexLineDirectBaseChangeIso C σ N).hom
  have hab := originalCoefficientSquare% C σ u
  dbg_trace "DIRECT COMPOSITION: actual coefficient square"
  letI : Abelian ((complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
    CategoryTheory.sheafIsAbelian
      (J := _root_.Opens.grothendieckTopology (complexFibre C σ)) (D := AddCommGrpCat.{0})
  letI : Abelian ((directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
    CategoryTheory.sheafIsAbelian
      (J := _root_.Opens.grothendieckTopology (directComplexFibre C σ)) (D := AddCommGrpCat.{0})
  let hX : HasExt.{0} ((complexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
    abelianSheaf_hasExt (complexFibre C σ).toTopCat
  let hY : HasExt.{0} ((directComplexFibre C σ).toTopCat.Sheaf AddCommGrpCat.{0}) :=
    abelianSheaf_hasExt (directComplexFibre C σ).toTopCat
  have hc := originalChain% i hX hY (F.map u) a b (G.map u) hab q x
  dbg_trace "DIRECT COMPOSITION: accepted chain applied"
  simpa only [closedImmersion_sheafH_equiv] using hc

/-- The original direct-to-original cohomology maps commute with the original
line morphism. This is just the three accepted exact value/chain equations. -/
private theorem actualInsertionDirectH_naturality (q : ℕ)
    (x : HR (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
      (directComplexLine C σ L) q) :
    originalDirectH% C σ N q
      (H'map ((SheafOfModules.toSheaf _).map
        ((Scheme.Modules.pullback (RelativeRectangle.first C.f
          (complexArithmeticBaseMap K σ))).map u)) q ⊤ x) =
      H'map ((SheafOfModules.toSheaf _).map
        ((Scheme.Modules.pullback (complexFibreι C σ)).map u)) q ⊤
        (originalDirectH% C σ L q x) := by
  have hl := originalSingleApply% C σ N q
    (H'map ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.pullback (RelativeRectangle.first C.f
        (complexArithmeticBaseMap K σ))).map u)) q ⊤ x)
  have hr := congrArg (fun y => H'map ((SheafOfModules.toSheaf _).map
    ((Scheme.Modules.pullback (complexFibreι C σ)).map u)) q ⊤ y)
      (originalSingleApply% C σ L q x)
  exact hl.trans ((actualInsertionDirectRaw_naturality C σ E N q x).trans hr.symm)

#print axioms actualInsertionDirectRaw_naturality
#print axioms actualInsertionDirectH_naturality
end ArithCoh.Faltings.RiemannRochConstruction
