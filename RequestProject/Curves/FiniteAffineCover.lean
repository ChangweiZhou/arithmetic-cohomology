module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import RequestProject.Curves.FiniteCech
public import RequestProject.SheafCohomology.H2Vanishing
public import RequestProject.SheafCohomology.P1SheafCohomology

/-!
# Round 4C: finite affine covers, trivialisations, affine intersections, affine vanishing

* `FiniteAffineCover X` (§III): a finite index type, opens `Uᵢ` of `X`, each affine, covering `X`.
  No acyclicity or Čech-comparison statement is part of the structure.
* `ModuleTrivialOn L U`: an actual `𝒪_X`-module `L` (`L : X.Modules`) is free of rank one on the
  opens contained in `U`: `Γ(W)`-linear identifications `Γ(L, W) ≃ Γ(X, W)` for `W ≤ U`,
  compatible with restriction.  `LineBundleAtlas L 𝔘` is a choice of such a trivialisation on
  every member of the cover, and `Trivializes L 𝔘` is the proposition that one exists.
* **(C1)** `isAffineOpen_inf_of_isSeparated`: in a separated scheme the intersection of two affine
  opens is affine (only `U` affine, `V` affine and `X` separated are used).  Mathlib does not
  contain this statement; it is proved from Mathlib's `IsAffineHom.of_comp` (a morphism from an
  affine scheme to a separated scheme is affine).
* **(C2)** `affine_vanishing_H1`, `affine_vanishing_H2`: for an affine open `U` on which `L` is
  trivialised, `H¹(U, L) = H²(U, L) = 0` (Mathlib's derived-functor cohomology).  These are the
  Round-3B theorems, re-packaged for `𝒪_X`-modules.  This is the "trivialised on an affine open"
  class (locally free of rank one), not general quasi-coherent sheaves; see the report.
* **(C5) for schemes** `cover_cechH0_equiv`, `cover_cechH1_equiv`: for `L` trivialised on a finite
  affine cover `𝔘`, `H⁰(X, L) ≃+ Ȟ⁰(𝔘, L)` and `H¹(X, L) ≃+ Ȟ¹(𝔘, L)`.  Affine acyclicity is
  *proved* (C2), not assumed; no separatedness is needed for this step.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.Curves

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh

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

/-! ### Trivialisations of `𝒪_X`-modules -/

variable {X : Scheme.{u}}

/-- The abelian sheaf underlying an `𝒪_X`-module. -/
abbrev modAb (L : X.Modules) : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj L

/-- An `𝒪_X`-module `L` is **free of rank one on the opens inside `U`**: `Γ(X, W)`-linear
identifications `Γ(L, W) ≃ Γ(X, W)` for `W ≤ U`, compatible with restriction. -/
structure ModuleTrivialOn (L : X.Modules) (U : X.Opens) where
  /-- The identification of sections (a local frame of `L` on `U`). -/
  e : ∀ W : X.Opens, W ≤ U → (Γ(L, W) ≃ₗ[Γ(X, W)] Γ(X, W))
  /-- Compatibility with restriction. -/
  res : ∀ (W W' : X.Opens) (hW : W ≤ U) (h : W' ≤ W) (s : Γ(L, W)),
    e W' (h.trans hW) (L.presheaf.map (homOfLE h).op s) = resO h (e W hW s)

namespace ModuleTrivialOn

variable {L : X.Modules} {U : X.Opens}

/-- The underlying additive trivialisation of the abelian sheaf. -/
def toTrivialOn (t : ModuleTrivialOn L U) : TrivialOn (modAb L) U where
  e W hW := (t.e W hW).toAddEquiv
  res W W' hW h s := t.res W W' hW h s

/-- Restriction of a trivialisation to a smaller open. -/
def mono (t : ModuleTrivialOn L U) {V : X.Opens} (h : V ≤ U) : ModuleTrivialOn L V where
  e W hW := t.e W (hW.trans h)
  res W W' hW h' s := t.res W W' (hW.trans h) h' s

end ModuleTrivialOn

/-- A **line-bundle atlas** of `L` on a finite affine cover: a trivialisation (local frame) of `L`
on every member of the cover. -/
abbrev LineBundleAtlas (L : X.Modules) (𝔘 : FiniteAffineCover X) : Type u :=
  ∀ i, ModuleTrivialOn L (𝔘.U i)

/-- **`Trivializes L 𝔘`**: the `𝒪_X`-module `L` is free of rank one on every member of `𝔘`. -/
def Trivializes (L : X.Modules) (𝔘 : FiniteAffineCover X) : Prop :=
  Nonempty (LineBundleAtlas L 𝔘)

/-! ### (C2) affine vanishing -/

/-- **(C2), degree 1.** `H¹(U, L) = 0` for an affine open `U` on which `L` is trivialised. -/
theorem affine_vanishing_H1 {L : X.Modules} {U : X.Opens} (hU : IsAffineOpen U)
    (t : ModuleTrivialOn L U) : Subsingleton ((modAb L).H' 1 U) :=
  H1_subsingleton_of_trivialOn_affine.{u} (X := X) (F := modAb L) hU t.toTrivialOn

/-- **(C2), degree 2.** `H²(U, L) = 0` for an affine open `U` on which `L` is trivialised. -/
theorem affine_vanishing_H2 {L : X.Modules} {U : X.Opens} (hU : IsAffineOpen U)
    (t : ModuleTrivialOn L U) : Subsingleton ((modAb L).H' 2 U) :=
  H2_subsingleton_of_trivialOn_affine.{u} (X := X) (F := modAb L) hU t.toTrivialOn

/-- **(C2) on intersections.** If `X` is separated and `L` is trivialised on the members of a
finite affine cover, then `H¹` and `H²` of `L` vanish on every pairwise intersection. -/
theorem inter_vanishing [X.IsSeparated] {L : X.Modules} {𝔘 : FiniteAffineCover X}
    (A : LineBundleAtlas L 𝔘) (i j : 𝔘.ι) :
    Subsingleton ((modAb L).H' 1 (𝔘.U i ⊓ 𝔘.U j)) ∧ Subsingleton ((modAb L).H' 2 (𝔘.U i ⊓ 𝔘.U j)) :=
  ⟨affine_vanishing_H1 (𝔘.isAffine_inf i j) ((A i).mono inf_le_left),
    affine_vanishing_H2 (𝔘.isAffine_inf i j) ((A i).mono inf_le_left)⟩

/-! ### (C5) for a trivialising finite affine cover -/

variable {L : X.Modules} (𝔘 : FiniteAffineCover X)

/-- **(C5), degree 0, schemes.** `H⁰(X, L) ≃+ Ȟ⁰(𝔘, L)`. -/
def cover_cechH0_equiv : (modAb L).H' 0 ⊤ ≃+ CechH0 (X := X.toTopCat) (modAb L) 𝔘.U :=
  cechH0_equiv_sheafH0 (X := X.toTopCat) 𝔘.le_top' 𝔘.top_le

/-- **(C5), degree 1, schemes.** For an `𝒪_X`-module `L` trivialised on every member of a finite
affine cover `𝔘`, `Ȟ¹(𝔘, L) ≃+ H¹(X, L)`.  The vanishing of `H¹(𝔘ᵢ, L)` is proved (C2). -/
def cover_cechH1_equiv (A : LineBundleAtlas L 𝔘) :
    CechH1 (X := X.toTopCat) (modAb L) 𝔘.U ≃+ (modAb L).H' 1 ⊤ :=
  cechH1_equiv_sheafH1 (X := X.toTopCat) (F := modAb L) (W := 𝔘.U) 𝔘.le_top' 𝔘.top_le
    (fun i => affine_vanishing_H1 (𝔘.isAffine i) (A i))

end ArithCoh.Curves
