module

public import RequestProject.Curves.ModuleAbSheaf
public import RequestProject.Curves.FiniteAffineCoverCore
public import RequestProject.Curves.FiniteCechCore
public import RequestProject.SheafCohomology.SchemeCechCore
public import RequestProject.SheafCohomology.AbelianSheafExt

@[expose] public section
noncomputable section
universe u
namespace ArithCoh.Curves
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh
variable {X : Scheme.{u}}

namespace ModuleTrivialOn

variable {L : X.Modules} {U : X.Opens}

/-- The underlying additive trivialisation of the abelian sheaf. -/
def toTrivialOn (t : ModuleTrivialOn L U) : TrivialOn (modAb L) U where
  e W hW := (t.e W hW).toAddEquiv
  res W W' hW h s := t.res W W' hW h s

end ModuleTrivialOn

/-- **(C2), degree 1.** `H¹(U, L) = 0` for an affine open `U` on which `L` is trivialised. -/
theorem affine_vanishing_H1 {L : X.Modules} {U : X.Opens} (hU : IsAffineOpen U)
    (t : ModuleTrivialOn L U) : Subsingleton ((modAb L).H' 1 U) :=
  H1_subsingleton_of_trivialOn_affine.{u} (X := X) (F := modAb L) hU t.toTrivialOn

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
