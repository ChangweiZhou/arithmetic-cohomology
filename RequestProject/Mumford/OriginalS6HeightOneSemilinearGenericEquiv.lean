module

public import RequestProject.Mumford.OriginalS6SemilinearReferenceDeterminant
public import RequestProject.Mumford.OriginalS6HeightOneActualSectionLattice

/-!
# Upgrade the REAL original local generic Cartier comparison to K-linearity

The existing G1.8 localization maps are genuine R_v-linear maps

    F_v tensor_(R_v) N_v  ~=  K tensor_(O_K) M

with F_v = Frac(R_v), K the original number field, and M the
ORIGINAL S6 H0(E,omega|E) (or H0(E,omega²|E)).

The map is NOT ordinarily F_v-linear to a K-module because its
scalar transport is the actual algebra equivalence
    sigma_v : F_v ~=_(R_v) K.
Treating it as an ordinary K-linear map without transporting the
module action would silently lose the determinant normalization.

This file proves the precise SEMILINEAR identity

    g_v(a •_Fv z) = sigma_v(a) •_K g_v(z)

for the actual tensor cancellation and for the actual geometric
H0-to-local-Cartier-module comparisons.

It then equips the local source vector space with K-action via
sigma_v.symm and produces a GENUINE K-LINEAR EQUIVALENCE.
This is the exact input for the existing native
`determinantScalar` and `detIdeal_map_normalized` theorems.
No arbitrary vector-space comparison, norm line, H0 basis or
generic scalar is supplied.

The next module can use a real R_v-basis of N_v, extend it to
F_v, change its coefficients through sigma_v and map it along
this K-linear equivalence. The resulting K-basis on the
unchanged original S6 generic H0 admits an explicit nonzero
determinantScalar against the ORIGINAL S6 p.basis. That is the
still-open normalized local positive-norm comparison.

Source candidate; no Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section AbstractFieldTransport

variable {F K V W : Type*}
  [Field F] [Field K]
  [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module K W]

/-- An actual additive equivalence that is semilinear for a
specified FIELD equivalence becomes genuinely K-linear after
pulling back the K-action on V through sigma.symm.

This is not the false assertion that every F-linear map is
automatically K-linear under an unrelated field structure. -/
noncomputable def fieldSemilinearToKLinear
    (sigma : F ≃+* K)
    (g : V ≃+ W)
    (hg : ∀ (a : F) (z : V), g (a • z) = sigma a • g z) :
    letI : Module K V := Module.compHom V sigma.symm.toRingHom
    V ≃ₗ[K] W := by
  letI : Module K V := Module.compHom V sigma.symm.toRingHom
  exact {
    toFun := g
    invFun := g.symm
    left_inv := g.left_inv
    right_inv := g.right_inv
    map_add' := g.map_add
    map_smul' := by
      intro k z
      change g (sigma.symm k • z) = k • g z
      simpa only [sigma.apply_symm_apply] using hg (sigma.symm k) z
  }

end AbstractFieldTransport

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

private abbrev S := Localization.AtPrime v.asIdeal
private abbrev F := FractionRing (S v)

private noncomputable abbrev sigma :=
  (originalHeightOneLocalFractionAlgEquiv v).toRingEquiv

/-- Exact SEMILINEAR identity for the previously constructed
S-linear generic tensor equivalence. The proof is on the
actual tensor generators and their additive span; scalar
compatibility follows from the genuine ring equivalence. -/
theorem originalHeightOneSLinearGenericTensor_semilinear
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]
    (x : F v) (z : F v ⊗[S v] (S v ⊗[𝓞 K] M)) :
    originalHeightOneSLinearGenericTensor v M (x • z) =
      (sigma v x) • originalHeightOneSLinearGenericTensor v M z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw =>
      simp only [smul_add, map_add, hz, hw]
  | tmul y m =>
      simp only [originalHeightOneSLinearGenericTensor,
        LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      simp [TensorProduct.smul_tmul', map_mul, Algebra.smul_def,
        mul_assoc]

/-- The ACTUAL geometric original S6 H0-to-Cartier comparison
before tensor cancellation is F_v-linear, so the composite
is semilinear by the previous theorem. -/
theorem originalS6ActualLocalGeneric_semilinear
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]
    (N : Type*) [AddCommGroup N] [Module (S v) N]
    (e : N ≃ₗ[S v] (S v ⊗[𝓞 K] M))
    (x : F v) (z : F v ⊗[S v] N) :
    letI := originalGenericLocalModule v M
    originalS6ActualLocalGenericEquiv v M N e (x • z) =
      (sigma v x) • originalS6ActualLocalGenericEquiv v M N e z := by
  letI := originalGenericLocalModule v M
  let q := LinearEquiv.baseChange (S v) (F v) _ _ e
  have hq : q (x • z) = x • q z := q.map_smul x z
  change originalHeightOneSLinearGenericTensor v M (q (x • z)) =
    (sigma v x) • originalHeightOneSLinearGenericTensor v M (q z)
  rw [hq]
  exact originalHeightOneSLinearGenericTensor_semilinear v M x (q z)

/-- The actual original local Cartier coefficient generic tensor
space is now equipped with its transported K-action, and the
previously proved genuine S-linear geometric map becomes a
GENUINE K-linear equivalence, not a relabeled S-linear map.

The K-action is the pullback of the original F_v-action through
the inverse of the same original fraction-field algebra
equivalence used in the localization proof. -/
noncomputable def originalS6ActualLocalGenericKLinear
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]
    (N : Type*) [AddCommGroup N] [Module (S v) N]
    (e : N ≃ₗ[S v] (S v ⊗[𝓞 K] M)) :
    letI : Module K (F v ⊗[S v] N) :=
      Module.compHom (F v ⊗[S v] N) (sigma v).symm.toRingHom
    (F v ⊗[S v] N) ≃ₗ[K] (K ⊗[𝓞 K] M) := by
  letI : Module K (F v ⊗[S v] N) :=
    Module.compHom (F v ⊗[S v] N) (sigma v).symm.toRingHom
  letI := originalGenericLocalModule v M
  exact fieldSemilinearToKLinear (sigma v)
    (originalS6ActualLocalGenericEquiv v M N e).toAddEquiv
    (originalS6ActualLocalGeneric_semilinear v M N e)

end ArithCoh.Mumford.OriginalS6Divisor
