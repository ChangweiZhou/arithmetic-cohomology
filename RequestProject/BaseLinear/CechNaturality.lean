module

public import RequestProject.Curves.FiniteCech
public import RequestProject.BaseLinear.CechNaturalityCore
public import RequestProject.SheafCohomology.MayerVietorisNaturality
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import RequestProject.BaseLinear.ExtClassNaturalityCore

/-!
# Round 4D: naturality of the Čech-to-sheaf comparison in the sheaf

The Round-4C comparison `Ȟ¹(W, F) ≃+ H¹(U, F)` (`cechH1_equiv_sheafH1`) goes through an
injective presentation `0 → F → I → Q → 0` and the connecting map of the long exact `Ext`
sequence.  To prove that it is linear for a base-ring action (an action by sheaf endomorphisms,
acting on `H¹` through functoriality of `Ext`) we need it to be **natural in the sheaf**.  This
file proves:

* `extClass_naturality`: for a morphism `φ : S ⟶ S'` of short exact sequences in any abelian
  category, `e_S ∘ φ₁ = φ₃ ∘ e_{S'}` for the extension classes `e_S ∈ Ext¹(S.X₃, S.X₁)`.  Mathlib
  does not contain this statement; it is proved in the derived category (completion of a morphism
  of distinguished triangles, uniqueness from the vanishing `Hom(A[1], B) = 0` for objects of the
  heart of the canonical t-structure).
* `connectingSections_naturality`, `H1_equiv_coker_sections_naturality`: the sections form of the
  connecting map and the cokernel description of `H¹` are natural.
* `cechH0_equiv_sheafH0_naturality`, `cechH1_equiv_sheafH1_naturality`: the Čech comparison
  isomorphisms in degrees `0` and `1` commute with the maps induced by a morphism of sheaves
  `ψ : F ⟶ G` (on Čech cochains: `ψ` sectionwise; on sheaf cohomology: `H'map ψ`, i.e. composition
  with `Ext.mk₀ ψ`).

All cohomology here is Mathlib's derived-functor sheaf cohomology `Sheaf.H'`.
-/

