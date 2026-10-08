module

public import RequestProject.SheafCohomology.ContinuousPullbackNaturality
public import RequestProject.SheafCohomology.MayerVietorisNaturality

/-!
# Naturality of actual continuous pullback on sheaf cohomology

A commutative square of genuine sheaf evaluation morphisms induces the
corresponding square on Ext-defined sheaf cohomology in every degree and open.
The proof uses exact inverse image, its adjunction, and Yoneda composition.
No comparison isomorphism or bijectivity hypothesis is involved.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

namespace ArithCoh.SheafCoh

variable {X Y : TopCat.{0}} (f : X ⟶ Y)
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat)]
  [HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)]

/-- The actual cross-site cohomology map is natural for a commutative square
of source and target sheaf morphisms. -/
theorem continuousSheafCohomologyMap_natural
    {F F' : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat}
    {G G' : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    (φ : F ⟶ (continuousSheafPushforward f).obj G)
    (φ' : F' ⟶ (continuousSheafPushforward f).obj G')
    (a : F ⟶ F') (b : G ⟶ G')
    (h : a ≫ φ' = φ ≫ (continuousSheafPushforward f).map b)
    (q : ℕ) (U : Opens Y) (x : F.H' q U) :
    continuousSheafCohomologyMap f F' G' φ' q U (H'map a q U x) =
      H'map b q ((Opens.map f).obj U)
        (continuousSheafCohomologyMap f F G φ q U x) := by
  have hAdj : (continuousSheafPullback f).map a ≫
      ((continuousSheafAdjunction f).homEquiv F' G').symm φ' =
      ((continuousSheafAdjunction f).homEquiv F G).symm φ ≫ b :=
    (continuousSheafAdjunction f).homEquiv_naturality_right_square a φ' φ b h
  change ((Ext.mk₀ (continuousPullbackFreeYonedaIso f U).inv).comp
      ((x.comp (Ext.mk₀ a) (add_zero q)).mapExactFunctor
        (continuousSheafPullback f)) (zero_add q)).comp
        (Ext.mk₀ (((continuousSheafAdjunction f).homEquiv F' G').symm φ'))
          (add_zero q) =
    (((Ext.mk₀ (continuousPullbackFreeYonedaIso f U).inv).comp
      (x.mapExactFunctor (continuousSheafPullback f)) (zero_add q)).comp
        (Ext.mk₀ (((continuousSheafAdjunction f).homEquiv F G).symm φ))
          (add_zero q)).comp (Ext.mk₀ b) (add_zero q)
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hAdj]

end ArithCoh.SheafCoh
