import RequestProject.Deligne.ArithmeticCartierLocalNorm
import RequestProject.Mumford.OriginalHeightOneNativeGenericTensorCore
import RequestProject.Mumford.LocalCanonicalLatticeActualMapCore

/-! Deligne6.1/7.4: the SAME localized original coefficient sections map to
native generic H0, with exact integral generators and entire lattice image.
This does not yet descend the norm square or assert an isometry. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR ArithCoh.DRR.Divisor
open ArithCoh.Mumford.OriginalS6Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne
-- Elaborate restriction of the canonical tensor actions before specializing
-- to the large original sheaf/H0 carriers; no scalar action is transported.
private def nativeSectionGenericBaseChange
    {R S F M N : Type*} [CommRing R] [CommRing S] [CommRing F]
    [Algebra R S] [Algebra S F]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (e : S ⊗[R] M ≃ₗ[S] N) :=
  (LinearEquiv.baseChange S F _ _ e.symm).restrictScalars S

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
local instance : v.asIdeal.IsPrime := v.isPrime
local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := originalCartierAlgebra C E
local notation "Rv" => arithmeticCartierLocalBase v
local notation "Fv" => FractionRing (arithmeticCartierLocalBase v)
local instance : Algebra Rv Fv := originalNativeFieldSourceAlgebra v
local instance : Algebra Rv K := originalHeightOneNumberFieldAlgebra v
local instance : IsScalarTower (𝓞 K) Rv K := originalHeightOneNumberFieldAlgebra_tower v

/-- Actual generic coefficient comparison, retaining literal supported H0.
It is constructed from the canonical H0/sections map and native field tensor
cancellation; no generic comparison or lattice square is supplied. -/
def arithmeticCartierLocalGenericToH0 (N : C.X.Modules) :=
  (nativeSectionGenericBaseChange (R := 𝓞 K) (S := Rv) (F := Fv)
    (M := HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)
    (N := arithmeticCartierLocalSections C E v N)
    (arithmeticCartierH0ToLocalSections C E v N)).trans
      (originalHeightOneNativeGenericTensor v
        (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0))

/-- Exact native coefficient formula for every original H0 vector. -/
theorem arithmeticCartierLocalGenericToH0_tmul (N : C.X.Modules)
    (x : Fv) (r : Rv)
    (w : HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) :
    arithmeticCartierLocalGenericToH0 C E v N
      (x ⊗ₜ[Rv] arithmeticCartierH0ToLocalSections C E v N (r ⊗ₜ[𝓞 K] w)) =
      (originalHeightOneToNumberField v r * originalHeightOneFractionEquiv v x)
        ⊗ₜ[𝓞 K] w := by
  simpa only [arithmeticCartierLocalGenericToH0, nativeSectionGenericBaseChange, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.symm_apply_apply] using
    (originalHeightOneNativeGenericTensor_tmul v _ x r w)

/-- Literal original sections acquire coefficient exactly one. -/
theorem arithmeticCartierLocalGenericToH0_one (N : C.X.Modules)
    (w : HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) :
    arithmeticCartierLocalGenericToH0 C E v N
      ((1 : Fv) ⊗ₜ[Rv] arithmeticCartierH0ToLocalSections C E v N ((1 : Rv) ⊗ₜ[𝓞 K] w)) =
        (1 : K) ⊗ₜ[𝓞 K] w := by
  simpa only [map_one, mul_one] using
    (arithmeticCartierLocalGenericToH0_tmul C E v N 1 1 w)

/-- The ENTIRE local canonical lattice maps to the localized original H0
lattice, by the actual map with its produced coefficient-one normalization. -/
theorem arithmeticCartierLocalGenericToH0_canLattice (N : C.X.Modules) :
    (canLattice Rv Fv (arithmeticCartierLocalSections C E v N)).map
      (arithmeticCartierLocalGenericToH0 C E v N).toLinearMap =
    Submodule.span Rv (canLattice (𝓞 K) K
      (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) :
      Set (K ⊗[𝓞 K] HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)) := by
  exact actualGenericMap_maps_localCanonicalLattice
    (R := 𝓞 K) (S := Rv) (F := Fv) (K := K)
    (M := HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)
    (N := arithmeticCartierLocalSections C E v N)
    (arithmeticCartierH0ToLocalSections C E v N)
    (arithmeticCartierLocalGenericToH0 C E v N)
    (arithmeticCartierLocalGenericToH0_one C E v N)

end ArithCoh.Deligne
