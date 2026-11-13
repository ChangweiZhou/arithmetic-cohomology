import RequestProject.ClosedImmersion.DerivedTransport
import RequestProject.PNCohomology.CohomologyIsoCore

/-! The original restriction-unit/closed-immersion cohomology chain, with
opaque scheme/module arguments. This separates its elaboration budget from
its later actual-curve specialization. No comparison map is constructed here. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.ClosedImmersion ArithCoh.SheafCoh ArithCoh.PNCoh

namespace ArithCoh.Faltings.RiemannRochConstruction

local instance (Z : Type) [TopologicalSpace Z] :
    HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := Opens.grothendieckTopology Z) (D := AddCommGrpCat.{0})
local instance (Z : Type) [TopologicalSpace Z] :
    HasWeakSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (Z : TopCat.{0}) : Abelian (Z.Sheaf AddCommGrpCat.{0}) :=
  CategoryTheory.sheafIsAbelian (J := Opens.grothendieckTopology Z)
    (D := AddCommGrpCat.{0})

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

private theorem originalRestrictionClosedChain
    {X Y : Scheme} (i : X ⟶ Y) [IsClosedImmersion i] [IsOpenImmersion i]
    (hX : HasExt.{0} (X.toTopCat.Sheaf AddCommGrpCat.{0}))
    (hY : HasExt.{0} (Y.toTopCat.Sheaf AddCommGrpCat.{0}))
    {M M' : Y.Modules} (f : M ⟶ M') {P P' : X.Modules}
    (a : M.restrict i ⟶ P) (b : M'.restrict i ⟶ P') (u : P ⟶ P')
    (hab : (Scheme.Modules.restrictFunctor i).map f ≫ b = a ≫ u)
    (q : ℕ) (x : (modAb M).H' q ⊤) :
    H'map ((SheafOfModules.toSheaf _).map b) q ⊤
      (@closedEmbedding_sheafH'_equiv X.toTopCat Y.toTopCat
        i.base i.isClosedEmbedding hX hY (modAb (M'.restrict i)) q ⊤
        (H'map ((SheafOfModules.toSheaf _).map
          ((Scheme.Modules.restrictAdjunction i).unit.app M')) q ⊤
          (H'map ((SheafOfModules.toSheaf _).map f) q ⊤ x))) =
    H'map ((SheafOfModules.toSheaf _).map u) q ⊤
      (H'map ((SheafOfModules.toSheaf _).map a) q ⊤
        (@closedEmbedding_sheafH'_equiv X.toTopCat Y.toTopCat
          i.base i.isClosedEmbedding hX hY (modAb (M.restrict i)) q ⊤
          (H'map ((SheafOfModules.toSheaf _).map
            ((Scheme.Modules.restrictAdjunction i).unit.app M)) q ⊤ x))) := by
  let v := (Scheme.Modules.restrictFunctor i).map f
  have hu := (Scheme.Modules.restrictAdjunction i).unit.naturality f
  change f ≫ (Scheme.Modules.restrictAdjunction i).unit.app M' =
    (Scheme.Modules.restrictAdjunction i).unit.app M ≫
      (Scheme.Modules.pushforward i).map v at hu
  have hunit := originalModuleCohomologySquare f
    ((Scheme.Modules.restrictAdjunction i).unit.app M')
    ((Scheme.Modules.restrictAdjunction i).unit.app M)
    ((Scheme.Modules.pushforward i).map v) hu q x
  have hci := @closedEmbedding_sheafH'_equiv_naturality
    X.toTopCat Y.toTopCat i.base i.isClosedEmbedding hX hY _ _
    ((SheafOfModules.toSheaf _).map v) q ⊤
    (H'map ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.restrictAdjunction i).unit.app M)) q ⊤ x)
  have hunit' := congrArg (fun y =>
    H'map ((SheafOfModules.toSheaf _).map b) q ⊤
      (@closedEmbedding_sheafH'_equiv X.toTopCat Y.toTopCat
        i.base i.isClosedEmbedding hX hY (modAb (M'.restrict i)) q ⊤ y)) hunit
  have hci' := congrArg (fun y =>
    H'map ((SheafOfModules.toSheaf _).map b) q ⊤ y) hci
  have hlast := originalModuleCohomologySquare v b a u hab q
    (@closedEmbedding_sheafH'_equiv X.toTopCat Y.toTopCat
      i.base i.isClosedEmbedding hX hY (modAb (M.restrict i)) q ⊤
      (H'map ((SheafOfModules.toSheaf _).map
        ((Scheme.Modules.restrictAdjunction i).unit.app M)) q ⊤ x))
  have hm := originalModulePushforwardToAb i v
  have hmap := congrArg (fun w => H'map w q ⊤
    (H'map ((SheafOfModules.toSheaf _).map
      ((Scheme.Modules.restrictAdjunction i).unit.app M)) q ⊤ x)) hm
  have hmap' := congrArg (fun y =>
    H'map ((SheafOfModules.toSheaf _).map b) q ⊤
      (@closedEmbedding_sheafH'_equiv X.toTopCat Y.toTopCat
        i.base i.isClosedEmbedding hX hY (modAb (M'.restrict i)) q ⊤ y)) hmap
  exact hunit'.trans (hmap'.trans (hci'.trans hlast))

private theorem originalRestrictionUnitIsIso
    {X Y : Scheme} (e : X ≅ Y) (M : Y.Modules) :
    IsIso ((Scheme.Modules.restrictAdjunction e.hom).unit.app M) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  have hU : e.hom ''ᵁ (e.hom ⁻¹ᵁ U) = U := by
    apply TopologicalSpace.Opens.ext
    exact Set.image_preimage_eq U e.hom.homeomorph.surjective
  haveI : IsIso (homOfLE (e.hom.image_preimage_le U)) := by
    have heq : homOfLE (e.hom.image_preimage_le U) = eqToHom hU := Subsingleton.elim _ _
    rw [heq]
    infer_instance
  infer_instance

#print axioms originalRestrictionClosedChain
#print axioms originalRestrictionUnitIsIso
end ArithCoh.Faltings.RiemannRochConstruction
