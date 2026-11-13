module

public import RequestProject.ClosedImmersion.OpenRestriction
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! The bounded basis-extension consumer used for the actual top-cycle map.
It extends prescribed natural linear maps on a genuine open basis using the
existing sheaf restriction equivalence, then checks linearity locally. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda

variable {Y : Scheme.{0}} {I : Type} (B : I → Y.Opens)
    (hB : Opens.IsBasis (Set.range B)) {P Q : Y.Modules}

/-- Only original section maps and their restriction equality are supplied. -/
structure ModuleBasisMap where
  app : ∀ i, Γ(P, B i) →ₗ[Γ(Y, B i)] Γ(Q, B i)
  res : ∀ i j (h : B j ≤ B i) (s : Γ(P, B i)),
    Q.presheaf.map (homOfLE h).op (app i s) =
      app j (P.presheaf.map (homOfLE h).op s)

namespace ModuleBasisMap
variable {B}
variable (f : ModuleBasisMap B (P := P) (Q := Q))

/-- The actual underlying additive section maps on the induced basis category. -/
def onBasis :
    (inducedFunctor B).op ⋙ P.presheaf ⟶ (inducedFunctor B).op ⋙ Q.presheaf where
  app V := AddCommGrpCat.ofHom (f.app V.unop).toAddMonoidHom
  naturality {V W} h := by
    ext s
    exact (f.res V.unop W.unop h.unop.hom.le s).symm

/-- Extend with the existing cover-dense sheaf equivalence. -/
def underlying : P.presheaf ⟶ Q.presheaf :=
  TopCat.Sheaf.restrictHomEquivHom P.presheaf
    (show TopCat.Sheaf AddCommGrpCat.{0} Y from ⟨Q.presheaf, Q.isSheaf⟩)
    hB f.onBasis

theorem underlying_app (i : I) :
    (f.underlying hB).app (op (B i)) = AddCommGrpCat.ofHom (f.app i).toAddMonoidHom :=
  TopCat.Sheaf.extend_hom_app P.presheaf
    (show TopCat.Sheaf AddCommGrpCat.{0} Y from ⟨Q.presheaf, Q.isSheaf⟩)
    hB f.onBasis i

include hB

/-- The extended section map has the prescribed restrictions to every basis open. -/
theorem underlying_restrict (W : Y.Opens) (i : I) (hi : B i ≤ W) (s : Γ(P, W)) :
    Q.presheaf.map (homOfLE hi).op ((f.underlying hB).app (op W) s) =
      f.app i (P.presheaf.map (homOfLE hi).op s) := by
  have hn := ConcreteCategory.congr_hom
    ((f.underlying hB).naturality (homOfLE hi).op).symm s
  rw [f.underlying_app hB i] at hn
  exact hn

/-- Basis members contained in W cover W itself. -/
theorem basisCover_le (W : Y.Opens) :
    W ≤ ⨆ i : {i : I // B i ≤ W}, B i.1 := by
  intro y hy
  obtain ⟨V, ⟨i, rfl⟩, hyi, hiW⟩ := (Opens.isBasis_iff_nbhd.mp hB) hy
  exact Opens.mem_iSup.mpr ⟨⟨i, hiW⟩, hyi⟩

/-- O-linearity is checked on the actual basis, using the original scalar restrictions. -/
theorem underlying_smul (W : Y.Opens) (r : Γ(Y, W)) (s : Γ(P, W)) :
    (f.underlying hB).app (op W) (r • s) =
      r • (f.underlying hB).app (op W) s := by
  have hcover : W ≤ ⨆ i : {i : I // B i ≤ W}, B i.1 := basisCover_le (B := B) hB W
  refine TopCat.Sheaf.eq_of_locally_eq' (C := AddCommGrpCat.{0}) (X := Y)
    ⟨Q.presheaf, Q.isSheaf⟩ (fun i : {i : I // B i ≤ W} => B i.1) W
    (fun i => homOfLE i.2) hcover _ _ (fun i => ?_)
  rw [f.underlying_restrict hB W i.1 i.2, Q.map_smul,
    f.underlying_restrict hB W i.1 i.2, P.map_smul, map_smul]

/-- The genuine module-sheaf map extending exactly the supplied basis maps. -/
def hom : P ⟶ Q :=
  ⟨{ app := fun W => ModuleCat.ofHom
       { toFun := (f.underlying hB).app W
         map_add' := ((f.underlying hB).app W).hom.map_add
         map_smul' := f.underlying_smul hB W.unop }
     naturality := fun {V W} h => by
       ext s
       exact ConcreteCategory.congr_hom ((f.underlying hB).naturality h) s }⟩

/-- No coordinate choice changes the prescribed component on a basis member. -/
theorem hom_app (i : I) (s : Γ(P, B i)) :
    (f.hom hB).app (B i) s = f.app i s :=
  ConcreteCategory.congr_hom (f.underlying_app hB i) s

end ModuleBasisMap
end ArithCoh.SerreLambda
