module

public import RequestProject.Mumford.OriginalS6HeightOneSLinearGenericLattice
public import RequestProject.Mumford.OriginalS6DivisorQuotientDeterminantSpan
public import RequestProject.Mumford.OriginalS6DivisorSectionCoordinates

/-!
# EXACT localized determinant ideals of original S6 Cartier Q1 and Q2

The original global S6 divisor-quotient determinant ideals
  Q1 = omegaDivisorQuotient C E,
  Q2 = omegaSquaredDivisorQuotient C E
are defined using the native `IntegralDeterminantData` and the
FIXED reference bases of the actual original H0 modules.

The previous modules construct:
  (1) the true height-one S-linear generic tensor equivalence
      F_v tensor_(R_v) (R_v tensor_R M) ~= K tensor_R M,
      normalized on every original generator;
  (2) equality of its image of the ENTIRE local canonical
      lattice with span_Rv(canLattice_R M);
  (3) the exact determinant ideal equality, for p an
      original S6 IntegralDeterminantData,
      detIdeal_(Rv) p.basis (span_Rv(canLattice_R M))
         = span_Rv(p.lattice).

This file COMPOSES those three actual maps/equalities, without
choosing or assuming an auxiliary norm-line isomorphism.
The result is the exact local determinant IDEAL of the
actual source canonical lattice transported along the
true R_v-linear fraction-field map, expressed in the
original reference basis p.basis:

    detIdeal_(Rv) p.basis (transport_v canLattice_(Rv))
      = span_Rv(p.lattice).

The theorem is then attached to BOTH original S6
`omegaDivisorQuotient` and `omegaSquaredDivisorQuotient`
of the SAME original relative Cartier divisor E.

This proves the local/global Q1/Q2 lattice-SPAN identification
in the original fixed K-coordinate space at source level.
There remains an independent **semilinear determinant-coordinate**
obligation: reconcile the locally constructed F_v-reference
bases and local positive norm map with those transported original
K-reference bases, retaining the induced determinant scalar
and its cancellation in Q2/Q1. Then prove change-of-cover
and height-one gluing to the intrinsic Deligne norm.

NO global Q2/Q1 norm-line map, Mumford-13, finite orders
or metric theorem is claimed. Source-only: NO Lean/Lake/CI.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

private abbrev S := Localization.AtPrime v.asIdeal
private abbrev F := FractionRing (S v)

/-- The actual original K-generic module carries its coefficient
action of the arithmetic LOCAL ring S through the canonical
algebra map S -> K. No nonstandard module structure is chosen. -/
private noncomputable def originalGenericLocalModule
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M] :
    Module (S v) (K ⊗[𝓞 K] M) :=
  Module.compHom (K ⊗[𝓞 K] M) (algebraMap (S v) K)

/-- The exact local coefficient action is the ordinary
restriction of the original K-module action. -/
private theorem originalGenericLocal_tower
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M] :
    letI := originalGenericLocalModule v M
    IsScalarTower (S v) K (K ⊗[𝓞 K] M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The original global O_K-action and its scalar-localized
action agree on every original generic module. -/
private theorem originalGenericArithmeticLocal_tower
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M] :
    letI := originalGenericLocalModule v M
    IsScalarTower (𝓞 K) (S v) (K ⊗[𝓞 K] M) := by
  letI := originalGenericLocalModule v M
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  change
    (algebraMap (S v) K (algebraMap (𝓞 K) (S v) r)) • x =
      r • x
  rw [IsScalarTower.algebraMap_apply]
  exact IsScalarTower.algebraMap_smul r x

/-- **Exact original S6 determinant localization in the SAME
global K-reference basis**, for any original arithmetic H0 module.

The local lattice is NOT defined by the desired equality: it is the
actual canonical lattice of the base-changed original module,
mapped through the explicitly constructed S-linear generic
tensor equivalence. -/
theorem originalS6HeightOneDetIdeal_exact
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]
    (p : IntegralDeterminantData (𝓞 K) K M) :
    letI := originalGenericLocalModule v M
    detIdeal p.basis
      ((canLattice (S v) (F v) ((S v) ⊗[𝓞 K] M)).map
        (originalHeightOneSLinearGenericTensor v M).toLinearMap) =
    Submodule.span (S v) ((p.lattice : Submodule (𝓞 K) K) : Set K) := by
  letI := originalGenericLocalModule v M
  letI : IsScalarTower (S v) K (K ⊗[𝓞 K] M) :=
    originalGenericLocal_tower v M
  letI : IsScalarTower (𝓞 K) (S v) (K ⊗[𝓞 K] M) :=
    originalGenericArithmeticLocal_tower v M
  rw [originalHeightOneSLinearGenericTensor_canLattice]
  exact originalS6DetIdeal_scalarExtended (S := S v) p

variable (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)

/-- The ACTUAL original Q1 omega|E S6 quotient determinant
ideal after height-one localization, under its original
fixed generic basis and the true geometric H0 module. -/
theorem originalOmegaHeightOneQ1DetIdeal :
    let M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0
    let p := originalQuotientH0Data C E
      (omegaLine C).sheaf (omegaLine C).rankOne
    letI := originalGenericLocalModule v M
    detIdeal p.basis
      ((canLattice (S v) (F v) ((S v) ⊗[𝓞 K] M)).map
        (originalHeightOneSLinearGenericTensor v M).toLinearMap) =
      Submodule.span (S v)
        ((omegaDivisorQuotient C E : Submodule (𝓞 K) K) : Set K) := by
  have h := originalS6HeightOneDetIdeal_exact v
    (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)
    (originalQuotientH0Data C E (omegaLine C).sheaf
      (omegaLine C).rankOne)
  simpa only [omegaQuotient_eq_originalS6H0Data] using h

/-- The analogous ACTUAL original Q2 omega²|E quotient
determinant ideal, with its ORIGINAL S6 generic basis,
over the SAME height-one localized arithmetic base ring. -/
theorem originalOmegaSquaredHeightOneQ2DetIdeal :
    let M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0
    let p := originalQuotientH0Data C E
      (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C)
    letI := originalGenericLocalModule v M
    detIdeal p.basis
      ((canLattice (S v) (F v) ((S v) ⊗[𝓞 K] M)).map
        (originalHeightOneSLinearGenericTensor v M).toLinearMap) =
      Submodule.span (S v)
        ((omegaSquaredDivisorQuotient C E :
          Submodule (𝓞 K) K) : Set K) := by
  have h := originalS6HeightOneDetIdeal_exact v
    (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)
    (originalQuotientH0Data C E (omegaSquaredSheaf C)
      (omegaSquared_locallyRankOne C))
  simpa only [omegaSquaredQuotient_eq_originalS6H0Data] using h

end ArithCoh.Mumford.OriginalS6Divisor
