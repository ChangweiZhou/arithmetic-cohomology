module

public import RequestProject.Curves.FiniteAffineComparisonCore
public import RequestProject.BaseLinear.CechLinearCore
public import RequestProject.BaseLinear.SchemeActionCore

@[expose] public section
noncomputable section
universe u
namespace ArithCoh.Curves
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh

section IntLinear
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)

/-- `ker` of `f` as a `ℤ`-linear map is the additive kernel. -/
def kerIntEquiv : TwoTermH0 f.toIntLinearMap ≃+ f.ker where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `coker` of `f` as a `ℤ`-linear map is the additive cokernel. -/
def cokerIntEquiv : TwoTermH1 f.toIntLinearMap ≃+ (B ⧸ f.range) :=
  QuotientAddGroup.quotientAddEquivOfEq (by ext; simp)

end IntLinear

/-! ### The actual Čech complex of `L` -/

variable {X : Scheme.{u}} (L : X.Modules) (𝔘 : FiniteAffineCover X)

/-- **The actual Čech complex** `C⁰(𝔘, L) → Ž¹(𝔘, L)` of the sheaf `L`, as a two-term
`ℤ`-linear complex. -/
def cechComplex :
    CechC0 (X := X.toTopCat) (modAb L) 𝔘.U →ₗ[ℤ] cechZ1 (X := X.toTopCat) (modAb L) 𝔘.U :=
  (cechD0Z (X := X.toTopCat) (modAb L) 𝔘.U).toIntLinearMap

/-- `H⁰` of the actual Čech complex is the actual sheaf `H⁰(X, L)`. -/
def cechComplex_H0_sheaf : TwoTermH0 (cechComplex L 𝔘) ≃+ (modAb L).H' 0 ⊤ :=
  (kerIntEquiv _).trans (cover_cechH0_equiv 𝔘).symm

/-- `H¹` of the actual Čech complex is the actual sheaf `H¹(X, L)`, for `L` trivialised on `𝔘`. -/
def cechComplex_H1_sheaf {L : X.Modules} {𝔘 : FiniteAffineCover X} (A : LineBundleAtlas L 𝔘) :
    TwoTermH1 (cechComplex L 𝔘) ≃+ (modAb L).H' 1 ⊤ :=
  (cokerIntEquiv _).trans (cover_cechH1_equiv 𝔘 A)

end ArithCoh.Curves

namespace ArithCoh.Curves
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh
variable {X : Scheme.{u}} {R : Type u} [CommRing R]
variable (φ : R →+* Γ(X, ⊤)) (L : X.Modules)

/-! ### The `R`-linear Čech complex of `L` -/

variable (𝔘 : FiniteAffineCover X)

/-- **(B5) The actual Čech complex of `L` on `𝔘`, `R`-linearly**: `C⁰(𝔘, L) →ₗ[R] Ž¹(𝔘, L)`. -/
abbrev cechComplexR : RC0 (baseAction φ L) 𝔘.U →ₗ[R] RZ1 (baseAction φ L) 𝔘.U :=
  cechD0ZR (baseAction φ L) 𝔘.U

/-- **(B6)** `restrictScalars ℤ` of the `R`-linear Čech complex is the Round-4C `cechComplex`. -/
theorem cechComplexR_restrictScalars :
    (cechComplexR φ L 𝔘).restrictScalars ℤ = cechComplex L 𝔘 := rfl

/-- **(B3), degree 0, schemes.** `ker(cechComplexR) ≃ₗ[R] H⁰(X, L)`. -/
def cechComplexR_H0_sheaf : TwoTermH0 (cechComplexR φ L 𝔘) ≃ₗ[R] HR φ L 0 :=
  cechH0_linearEquiv (baseAction φ L) 𝔘.le_top' 𝔘.top_le

variable {L 𝔘} in
/-- **(B3), degree 1, schemes.** For `L` trivialised on `𝔘`,
`coker(cechComplexR) ≃ₗ[R] H¹(X, L)`; the underlying additive map is the Round-4C
`cover_cechH1_equiv`. -/
def cechComplexR_H1_sheaf (A : LineBundleAtlas L 𝔘) : TwoTermH1 (cechComplexR φ L 𝔘) ≃ₗ[R] HR φ L 1 :=
  cechH1_linearEquiv (baseAction φ L) 𝔘.le_top' 𝔘.top_le
    (fun i => affine_vanishing_H1 (𝔘.isAffine i) (A i))

variable {L 𝔘} in
/-- The underlying additive map of `cechComplexR_H1_sheaf` is the Round-4C one. -/
theorem cechComplexR_H1_sheaf_apply (A : LineBundleAtlas L 𝔘) (x : TwoTermH1 (cechComplexR φ L 𝔘)) :
    cechComplexR_H1_sheaf φ A x = cechComplex_H1_sheaf A x := rfl

/-- The underlying additive map of `cechComplexR_H0_sheaf` is the Round-4C one. -/
theorem cechComplexR_H0_sheaf_apply (x : TwoTermH0 (cechComplexR φ L 𝔘)) :
    cechComplexR_H0_sheaf φ L 𝔘 x = cechComplex_H0_sheaf L 𝔘 x := rfl

end ArithCoh.Curves
