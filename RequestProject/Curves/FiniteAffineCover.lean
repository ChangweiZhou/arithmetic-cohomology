module

public import RequestProject.Curves.FiniteAffineCoverCore
public import RequestProject.Curves.FiniteAffineComparisonCore

public import RequestProject.Curves.ModuleAbSheaf
public import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore

public import RequestProject.Curves.FiniteCech
public import RequestProject.SheafCohomology.H2Vanishing
public import RequestProject.SheafCohomology.P1SheafCohomology
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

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

/-! ### Trivialisations of `𝒪_X`-modules -/

variable {X : Scheme.{u}}


/-! ### (C2) affine vanishing -/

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

end ArithCoh.Curves
