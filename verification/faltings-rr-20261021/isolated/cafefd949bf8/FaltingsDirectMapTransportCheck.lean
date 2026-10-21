import FaltingsRiemannRochBaseChange
import RequestProject.ClosedImmersion.DerivedTransport
import RequestProject.PNCohomology.CohomologyIsoCore

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open scoped TensorProduct

local macro "originalDirectH" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.directToOriginalComplexH)

local macro "unfoldOriginalDirectH" : tactic => do
  let n := Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.directToOriginalComplexH)
  `(tactic| dsimp only [$n:ident, LinearEquiv.trans_apply])

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

variable {L L' : C.X.Modules} (u : L ⟶ L')

private theorem originalClosedImmersionTransport_apply
    {S T : Scheme} (i : S ⟶ T) [IsClosedImmersion i]
    (M : S.Modules) (q : ℕ)
    (pS : S ⟶ Spec (CommRingCat.of ℂ))
    (pT : T ⟶ Spec (CommRingCat.of ℂ)) (hi : i ≫ pT = pS)
    (x : HR (baseHom pT) (pushforward i M) q) :
    closedImmersion_sheafH_over_linearEquiv i M q pS pT hi x =
      closedImmersion_sheafH_equiv i M q x := by
  subst pS
  rfl

private theorem originalModulePushforwardToAb
    {S T : Scheme} (i : S ⟶ T) {M N : S.Modules} (v : M ⟶ N) :
    (SheafOfModules.toSheaf _).map ((Scheme.Modules.pushforward i).map v) =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base).map
        ((SheafOfModules.toSheaf _).map v) := by
  apply Sheaf.hom_ext
  ext U s
  rfl

private theorem originalModuleCohomologySquare
    {X : Scheme} {A B B' D : X.Modules}
    (a : A ⟶ B) (b : B ⟶ D) (c : A ⟶ B') (d : B' ⟶ D)
    (h : a ≫ b = c ≫ d) (q : ℕ) (x : (modAb A).H' q ⊤) :
    H'map ((SheafOfModules.toSheaf _).map b) q ⊤
        (H'map ((SheafOfModules.toSheaf _).map a) q ⊤ x) =
      H'map ((SheafOfModules.toSheaf _).map d) q ⊤
        (H'map ((SheafOfModules.toSheaf _).map c) q ⊤ x) := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  have hm : F.map a ≫ F.map b = F.map c ≫ F.map d :=
    (F.map_comp a b).symm.trans ((congrArg F.map h).trans (F.map_comp c d))
  exact (H'map_comp (F.map a) (F.map b) q ⊤ x).symm.trans
    ((congrArg (fun v => H'map v q ⊤ x) hm).trans
      (H'map_comp (F.map c) (F.map d) q ⊤ x))

#print axioms originalClosedImmersionTransport_apply
#print axioms originalModuleCohomologySquare
#print axioms originalModulePushforwardToAb
end ArithCoh.Faltings.RiemannRochConstruction
