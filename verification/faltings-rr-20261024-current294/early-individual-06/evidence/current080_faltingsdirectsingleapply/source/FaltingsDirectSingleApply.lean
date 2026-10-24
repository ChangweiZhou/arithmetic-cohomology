import FaltingsDirectOriginalChain
import FaltingsDirectFinalValueSpine
import FaltingsRiemannRochBaseChange
import RequestProject.ClosedImmersion.DerivedTransport
import RequestProject.PNCohomology.CohomologyIsoCore

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.ClosedImmersion ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.PNCoh
local macro "originalDirectH" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.directToOriginalComplexH)
local macro "unfoldOriginalDirectH" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.directToOriginalComplexH)
  `(tactic| dsimp only [$n:ident, LinearEquiv.trans_apply])
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

private theorem originalSingleHRIso_apply
    {X : Scheme} {R : Type} [CommRing R] (phi : R →+* Γ(X, ⊤))
    {M M' : X.Modules} (e : M ≅ M') (q : ℕ) (x : HR phi M q) :
    HR_linearEquiv_of_iso phi e q x =
      H'map ((SheafOfModules.toSheaf _).map e.hom) q ⊤ x := rfl

private theorem originalSingleClosedImmersion_apply
    {S T : Scheme} (i : S ⟶ T) [IsClosedImmersion i]
    (M : S.Modules) (q : ℕ)
    (pS : S ⟶ Spec (CommRingCat.of ℂ))
    (pT : T ⟶ Spec (CommRingCat.of ℂ)) (hi : i ≫ pT = pS)
    (x : HR (baseHom pT) (pushforward i M) q) :
    closedImmersion_sheafH_over_linearEquiv i M q pS pT hi x =
      closedImmersion_sheafH_equiv i M q x := by
  subst pS
  rfl

local macro "originalSingleUnitIsIso%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsDirectOriginalChain
    `ArithCoh.Faltings.RiemannRochConstruction.originalRestrictionUnitIsIso)

/-- Only the innermost original restriction-unit value. The ordinary map is
fixed; this statement removes its coercion before entering either outer map. -/
private theorem originalSingleUnit_apply
    (L : C.X.Modules) (q : ℕ)
    (h : IsIso ((Scheme.Modules.restrictAdjunction
      (complexFibreDirectIso C σ).hom).unit.app (directComplexLine C σ L)))
    (x : HR (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
      (directComplexLine C σ L) q) :
    letI := h
    HR_linearEquiv_of_iso
      (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
      (asIso ((Scheme.Modules.restrictAdjunction
        (complexFibreDirectIso C σ).hom).unit.app (directComplexLine C σ L))) q x =
      H'map ((SheafOfModules.toSheaf _).map
        ((Scheme.Modules.restrictAdjunction
          (complexFibreDirectIso C σ).hom).unit.app (directComplexLine C σ L))) q ⊤ x := by
  letI := h
  rfl

/-- ONE original direct-fibre map, read as its three original factors.
No naturality chain or scalar map is replayed. -/
private theorem originalDirectH_single_apply
    (L : C.X.Modules) (q : ℕ)
    (x : HR (baseHom (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)))
      (directComplexLine C σ L) q) :
    originalDirectH C σ L q x =
      H'map ((SheafOfModules.toSheaf _).map
        (((Scheme.Modules.restrictFunctorIsoPullback (complexFibreDirectIso C σ).hom).app
          (directComplexLine C σ L) ≪≫ complexLineDirectBaseChangeIso C σ L).hom)) q ⊤
        (closedImmersion_sheafH_equiv (complexFibreDirectIso C σ).hom
          ((directComplexLine C σ L).restrict (complexFibreDirectIso C σ).hom) q
          (H'map ((SheafOfModules.toSheaf _).map
            ((Scheme.Modules.restrictAdjunction (complexFibreDirectIso C σ).hom).unit.app
              (directComplexLine C σ L))) q ⊤ x)) := by
  dbg_trace "ONE MAP: exact target elaborated"
  unfoldOriginalDirectH
  dbg_trace "ONE MAP: original application unfolded"
  erw [originalSingleClosedImmersion_apply (complexFibreDirectIso C σ).hom
    ((directComplexLine C σ L).restrict (complexFibreDirectIso C σ).hom) q
    (complexFibreMap C σ) (RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ))
    (complexFibreDirectIso_hom_snd C σ)]
  dbg_trace "ONE MAP: exact closed-immersion factor normalized"
  simp only [originalSingleHRIso_apply, asIso_hom]
  dbg_trace "ONE MAP: exact HR factors normalized"
  let h := originalSingleUnitIsIso% (complexFibreDirectIso C σ) (directComplexLine C σ L)
  have hi := originalSingleUnit_apply C σ L q h x
  exact congrArg (fun y =>
    H'map ((SheafOfModules.toSheaf _).map
      (((Scheme.Modules.restrictFunctorIsoPullback (complexFibreDirectIso C σ).hom).app
        (directComplexLine C σ L) ≪≫ complexLineDirectBaseChangeIso C σ L).hom)) q ⊤
      (closedImmersion_sheafH_equiv (complexFibreDirectIso C σ).hom
        ((directComplexLine C σ L).restrict (complexFibreDirectIso C σ).hom) q y)) hi
#print axioms originalDirectH_single_apply
end ArithCoh.Faltings.RiemannRochConstruction
