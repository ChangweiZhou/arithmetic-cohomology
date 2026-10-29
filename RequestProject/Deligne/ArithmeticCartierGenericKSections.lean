import RequestProject.Deligne.ArithmeticCartierGenericSections
import RequestProject.Mumford.IntegralGenericKFixedReferenceLatticeCore

/-! Deligne6.1/7.4: actual K-linear original coefficient comparison for the
norm square's scalar extension to the ORIGINAL number field. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.Mumford.OriginalS6Divisor
open scoped TensorProduct
namespace ArithCoh.Deligne

section NativeKReceiver
variable {R S F M N : Type*} [CommRing R] [CommRing S] [Field F]
  [Algebra R S] [Algebra R F] [Algebra S F] [IsScalarTower R S F]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
private structure NativeKReceiver (e : S ⊗[R] M ≃ₗ[S] N) where
  map : F ⊗[S] N ≃ₗ[F] F ⊗[R] M
  mapR : F ⊗[S] N ≃ₗ[S] F ⊗[R] M
  mapR_apply : ∀ z, mapR z = map z
  tmul : ∀ x r w, map (x ⊗ₜ[S] e (r ⊗ₜ[R] w)) = (r • x) ⊗ₜ[R] w
  one : ∀ w, map ((1 : F) ⊗ₜ[S] e ((1 : S) ⊗ₜ[R] w)) = (1 : F) ⊗ₜ[R] w
  lattice : (canLattice S F N).map mapR.toLinearMap =
    Submodule.span S (canLattice R F M : Set (F ⊗[R] M))
  determinant : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F (F ⊗[R] M)),
    detIdeal (b.map map.symm) (canLattice S F N) =
      Submodule.span S (detIdeal b (canLattice R F M) : Set F)
private def nativeKReceiver (e : S ⊗[R] M ≃ₗ[S] N) : NativeKReceiver (F := F) e where
  map := integralGenericKEquiv e
  mapR := (integralGenericKEquiv e).restrictScalars S
  mapR_apply _ := rfl
  tmul := integralGenericKEquiv_tmul_integral e
  one := integralGenericKEquiv_one e
  lattice := integralGenericKEquiv_canLattice e
  determinant := fun b => integralGenericKEquiv_fixedReference_detIdeal b e
end NativeKReceiver

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
local instance : v.asIdeal.IsPrime := v.isPrime
local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := originalCartierAlgebra C E
local notation "Rv" => arithmeticCartierLocalBase v
local instance : Algebra Rv K := originalHeightOneNumberFieldAlgebra v
local instance : IsScalarTower (𝓞 K) Rv K := originalHeightOneNumberFieldAlgebra_tower v

private def arithmeticCartierKData (N : C.X.Modules) :=
  nativeKReceiver (R := 𝓞 K) (S := Rv) (F := K)
    (M := HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)
    (N := arithmeticCartierLocalSections C E v N)
    (arithmeticCartierH0ToLocalSections C E v N)

/-- SAME canonical K-linear comparison, produced with all compatibility
proofs before specialization to the original large geometric carriers. -/
def arithmeticCartierGenericKToH0 (N : C.X.Modules) :=
  (arithmeticCartierKData C E v N).map

/-- SAME underlying map with the actual native local scalar action. -/
def arithmeticCartierGenericKToH0Local (N : C.X.Modules) :=
  (arithmeticCartierKData C E v N).mapR

/-- The local and K-linear arrows are literally the same function. -/
theorem arithmeticCartierGenericKToH0Local_apply (N : C.X.Modules) (z) :
    arithmeticCartierGenericKToH0Local C E v N z = arithmeticCartierGenericKToH0 C E v N z :=
  (arithmeticCartierKData C E v N).mapR_apply z

/-- Native local scalar multiplication is the exact original field map. -/
theorem arithmeticCartierGenericKToH0_tmul (N : C.X.Modules) (x : K) (r : Rv)
    (w : HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) :
    arithmeticCartierGenericKToH0 C E v N
      (x ⊗ₜ[Rv] arithmeticCartierH0ToLocalSections C E v N (r ⊗ₜ[𝓞 K] w)) =
      (originalHeightOneToNumberField v r * x) ⊗ₜ[𝓞 K] w := by
  exact (arithmeticCartierKData C E v N).tmul x r w

/-- The ORIGINAL native H0 generator is transported with coefficient1. -/
theorem arithmeticCartierGenericKToH0_one (N : C.X.Modules)
    (w : HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) :
    arithmeticCartierGenericKToH0 C E v N
      ((1 : K) ⊗ₜ[Rv] arithmeticCartierH0ToLocalSections C E v N ((1 : Rv) ⊗ₜ[𝓞 K] w)) =
      (1 : K) ⊗ₜ[𝓞 K] w := by
  exact (arithmeticCartierKData C E v N).one w

/-- The SAME K-linear comparison identifies the ENTIRE local H0 lattice. -/
theorem arithmeticCartierGenericKToH0_canLattice (N : C.X.Modules) :
    (canLattice Rv K (arithmeticCartierLocalSections C E v N)).map
      (arithmeticCartierGenericKToH0Local C E v N).toLinearMap =
    Submodule.span Rv (canLattice (𝓞 K) K
      (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) :
      Set (K ⊗[𝓞 K] HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)) := by
  exact (arithmeticCartierKData C E v N).lattice

/-- Exact native determinant ideal in the unchanged original reference
basis, pulled back through the SAME K-linear map; coefficient1, not a class. -/
theorem arithmeticCartierGenericKToH0_fixedReference_detIdeal (N : C.X.Modules)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K
      (K ⊗[𝓞 K] HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)) :
    detIdeal (b.map (arithmeticCartierGenericKToH0 C E v N).symm)
      (canLattice Rv K (arithmeticCartierLocalSections C E v N)) =
    Submodule.span Rv (detIdeal b (canLattice (𝓞 K) K
      (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0)) : Set K) := by
  exact (arithmeticCartierKData C E v N).determinant b

end ArithCoh.Deligne
