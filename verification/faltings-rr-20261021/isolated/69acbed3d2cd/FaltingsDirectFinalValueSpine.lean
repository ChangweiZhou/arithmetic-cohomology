import FaltingsDirectEquivLikeAlias
import FaltingsRiemannRochBaseChange
import RequestProject.ClosedImmersion.DerivedTransport
import RequestProject.PNCohomology.CohomologyIsoCore

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.ClosedImmersion ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.PNCoh
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Precisely the three original outer maps at the final naturality endpoint.
Their bodies remain opaque; this is not a new comparison map. -/
private def originalDirectFinalOuter {N N' : C.X.Modules} (u : N ⟶ N') (q : ℕ) :
    HR (baseHom (pullback.snd C.f (complexArithmeticBaseMap K σ)))
      (pushforward (complexFibreDirectIso C σ).hom
        ((directComplexLine C σ N).restrict (complexFibreDirectIso C σ).hom)) q →
      (modAb (complexLine C σ N')).H' q ⊤ := fun y =>
  H'map ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.pullback (complexFibreι C σ)).map u)) q ⊤
    (H'map ((SheafOfModules.toSheaf _).map
      (((Scheme.Modules.restrictFunctorIsoPullback (complexFibreDirectIso C σ).hom).app
          (directComplexLine C σ N) ≪≫ complexLineDirectBaseChangeIso C σ N).hom)) q ⊤
      (closedImmersion_sheafH_equiv (complexFibreDirectIso C σ).hom
        ((directComplexLine C σ N).restrict (complexFibreDirectIso C σ).hom) q y))

/-- Only the final known coercion node transported under those literal outer
maps. No hunit/hci/naturality proof is replayed. -/
private theorem originalDirectFinal_value_spine
    {N N' : C.X.Modules} (u : N ⟶ N') (q : ℕ)
    (h : IsIso ((Scheme.Modules.restrictAdjunction
      (complexFibreDirectIso C σ).hom).unit.app (directComplexLine C σ N)))
    (x : HR (baseHom (pullback.snd C.f (complexArithmeticBaseMap K σ)))
      (directComplexLine C σ N) q) :
    letI := h
    let e := HR_linearEquiv_of_iso
      (baseHom (pullback.snd C.f (complexArithmeticBaseMap K σ)))
      (asIso ((Scheme.Modules.restrictAdjunction
        (complexFibreDirectIso C σ).hom).unit.app (directComplexLine C σ N))) q
    originalDirectFinalOuter C σ u q
      (@DFunLike.coe _ _ _
        (@EquivLike.toFunLike _ _ _
          (DFinsupp.instEquivLikeLinearEquiv (RingHom.id ℂ) _ _)) e x) =
      originalDirectFinalOuter C σ u q
        (H'map ((SheafOfModules.toSheaf _).map
          ((Scheme.Modules.restrictAdjunction
            (complexFibreDirectIso C σ).hom).unit.app (directComplexLine C σ N))) q ⊤ x) := by
  letI := h
  let e := HR_linearEquiv_of_iso
    (baseHom (pullback.snd C.f (complexArithmeticBaseMap K σ)))
    (asIso ((Scheme.Modules.restrictAdjunction
      (complexFibreDirectIso C σ).hom).unit.app (directComplexLine C σ N))) q
  have hc := FaltingsDirectEquivLikeAlias.dfinsupp_apply (RingHom.id ℂ) _ _ e x
  have ht : e.toFun x = H'map ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.restrictAdjunction
        (complexFibreDirectIso C σ).hom).unit.app (directComplexLine C σ N))) q ⊤ x := rfl
  exact congrArg (originalDirectFinalOuter C σ u q) (hc.trans ht)

#print axioms originalDirectFinal_value_spine
#check originalDirectFinal_value_spine
end ArithCoh.Faltings.RiemannRochConstruction
