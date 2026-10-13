module

public import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

@[expose] public section
noncomputable section
universe u
namespace ArithCoh.Curves
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom

/-! ### (C1) affine intersections -/

/-- **(C1)** In a separated scheme, the intersection of two affine opens is affine. -/
theorem isAffineOpen_inf_of_isSeparated {X : Scheme.{u}} [X.IsSeparated] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) : IsAffineOpen (U ⊓ V) := by
  have : IsAffine U := hU
  have : IsAffineHom U.ι := IsAffineHom.of_comp U.ι (terminal.from X)
  have h := (hV.preimage U.ι).image_of_isOpenImmersion U.ι
  convert h using 1
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

/-! ### Finite affine covers -/

/-- **A finite affine open cover** of a scheme `X`: a finite index type `ι`, opens `U i`, each
affine, whose union is `X`.  Nothing about cohomology is recorded here. -/
structure FiniteAffineCover (X : Scheme.{u}) where
  /-- The index type. -/
  ι : Type u
  /-- The index type is finite. -/
  [finite : Finite ι]
  /-- The opens of the cover. -/
  U : ι → X.Opens
  /-- Each open is affine. -/
  isAffine : ∀ i, IsAffineOpen (U i)
  /-- The opens cover `X`. -/
  covers : iSup U = ⊤

attribute [instance] FiniteAffineCover.finite

namespace FiniteAffineCover

variable {X : Scheme.{u}} (𝔘 : FiniteAffineCover X)

lemma le_top' (i : 𝔘.ι) : 𝔘.U i ≤ ⊤ := le_top

lemma top_le : (⊤ : X.Opens) ≤ iSup 𝔘.U := 𝔘.covers.ge

/-- **(C1) for covers.** Pairwise intersections of members of a finite affine cover of a separated
scheme are affine. -/
theorem isAffine_inf [X.IsSeparated] (i j : 𝔘.ι) : IsAffineOpen (𝔘.U i ⊓ 𝔘.U j) :=
  isAffineOpen_inf_of_isSeparated (𝔘.isAffine i) (𝔘.isAffine j)

/-- Triple intersections of members of a finite affine cover of a separated scheme are affine. -/
theorem isAffine_inf₃ [X.IsSeparated] (i j k : 𝔘.ι) :
    IsAffineOpen (𝔘.U i ⊓ 𝔘.U j ⊓ 𝔘.U k) :=
  isAffineOpen_inf_of_isSeparated (𝔘.isAffine_inf i j) (𝔘.isAffine k)

end FiniteAffineCover

variable {X : Scheme.{u}}

/-- A **line-bundle atlas** of `L` on a finite affine cover: a trivialisation (local frame) of `L`
on every member of the cover. -/
abbrev LineBundleAtlas (L : X.Modules) (𝔘 : FiniteAffineCover X) : Type u :=
  ∀ i, ModuleTrivialOn L (𝔘.U i)

/-- **`Trivializes L 𝔘`**: the `𝒪_X`-module `L` is free of rank one on every member of `𝔘`. -/
def Trivializes (L : X.Modules) (𝔘 : FiniteAffineCover X) : Prop :=
  Nonempty (LineBundleAtlas L 𝔘)

end ArithCoh.Curves
