module

public import RequestProject.Mumford.OriginalS6HeightOneCanonicalLatticeMap
public import RequestProject.Mumford.OriginalS6DivisorHeightOneFractionField
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# TRUE R_v-linear generic transport of original S6 height-one canonical lattices

G1.8 previously had an O_K-linear generic tensor comparison and
its normalization on original generators. To identify a full
LOCALIZED determinant lattice one needs more: a genuinely
R_v-LINEAR equivalence, not only an additive/old-base map.

Let R=O_K, S=Localization.AtPrime(v.asIdeal), F=Frac(S),
and K the ORIGINAL number field. The pinned Mathlib
`RingTheory/DedekindDomain/Instances` provides the original
localization algebra S -> K and proves K is the field of
fractions of S. We can therefore use directly

  e_v := FractionRing.algEquiv S K : F ~=_S K,

which is normalized on every S-coefficient by construction.
There is no uniformizer, arbitrary automorphism of K, or
generic determinant scalar.

The ACTUAL desired S-linear map is the composite

  F tensor_S (S tensor_R M)
    -- e_v tensor id -->
  K tensor_S (S tensor_R M)
    -- cancelBaseChange -->
  K tensor_R M.

The first map is `LinearEquiv.rTensor` on the true
S-algebra field equivalence; the second is the native
`TensorProduct.AlgebraTensorModule.cancelBaseChange`.
Both are genuine S-LINEAR EQUIVALENCES, not just an
equality of dimensions.

The map sends every literal ORIGINAL section generator
  1_F tensor (1_S tensor m) |-> 1_K tensor m.

By `genericTensorEquiv_maps_localCanonicalLattice`, this
proves the stronger equality of complete S-submodules

  e_v(canLattice_S (S tensor_R M))
      = span_S(canLattice_R M),

on the SAME original K-generic vector space. The result is
valid for all original modules M, even before choosing a basis.

Specialization to the original Cartier E H0 of omega and omega²
will combine this with the fixed ORIGINAL S6 determinant
reference bases, using `OriginalS6DeterminantScalarExtension`.
Matching the already-constructed positive norm map to those
fixed bases is still open, as are height-one gluing and
Mumford-13.

UNCOMPILED SOURCE CANDIDATE. No Lean/Lake/Actions/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.DRR
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

private abbrev Rv := Localization.AtPrime v.asIdeal
private abbrev Fv := FractionRing (Rv v)

/-- The DIRECT original S-algebra fraction-field equivalence.
Unlike a chosen field equivalence, this is uniquely normalized
on the original local coefficient ring R_v. -/
noncomputable def originalHeightOneLocalFractionAlgEquiv :
    Fv v ≃ₐ[Rv v] K :=
  FractionRing.algEquiv (Rv v) K

/-- In particular every ACTUAL local scalar s is preserved.
This is the exact algebra-compatibility needed for the
S-linear lattice transport, not merely compatibility on O_K. -/
@[simp] theorem originalHeightOneLocalFractionAlgEquiv_base
    (s : Rv v) :
    originalHeightOneLocalFractionAlgEquiv v
      (algebraMap (Rv v) (Fv v) s) =
        algebraMap (Rv v) K s :=
  (originalHeightOneLocalFractionAlgEquiv v).commutes s

/-- The explicit TRUE S-linear generic tensor transport
of the actual height-one localization of an ORIGINAL
arithmetic O_K-module M. No abstract module comparison
equivalence or scalar is supplied as a hypothesis. -/
noncomputable def originalHeightOneSLinearGenericTensor
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M] :
    (Fv v ⊗[Rv v] (Rv v ⊗[𝓞 K] M))
      ≃ₗ[Rv v] (K ⊗[𝓞 K] M) :=
  (LinearEquiv.rTensor (Rv v ⊗[𝓞 K] M)
    (originalHeightOneLocalFractionAlgEquiv v).toLinearEquiv).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange
        (𝓞 K) (Rv v) (Rv v) K M)

/-- EXACT original S6-generator normalization under this
genuinely R_v-linear map. No field-scaling ambiguity remains. -/
@[simp] theorem originalHeightOneSLinearGenericTensor_one
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]
    (m : M) :
    originalHeightOneSLinearGenericTensor v M
      ((1 : Fv v) ⊗ₜ[Rv v]
        ((1 : Rv v) ⊗ₜ[𝓞 K] m)) =
      (1 : K) ⊗ₜ[𝓞 K] m := by
  simp only [originalHeightOneSLinearGenericTensor,
    LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    map_one, one_smul]

/-- **G1.8 normalized complete-lattice comparison.** The image
of the ACTUAL local S6 canonical lattice of the original
base-changed M, along a directly constructed S-linear generic
map, is EXACTLY the S-span of the original global canonical
lattice in the SAME K-generic vector space.

This identity is strictly stronger than agreement on
generators, and involves no choice of a local or global basis. -/
theorem originalHeightOneSLinearGenericTensor_canLattice
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M] :
    (canLattice (Rv v) (Fv v) (Rv v ⊗[𝓞 K] M)).map
      (originalHeightOneSLinearGenericTensor v M).toLinearMap =
        Submodule.span (Rv v)
          (canLattice (𝓞 K) K M : Set (K ⊗[𝓞 K] M)) := by
  exact genericTensorEquiv_maps_localCanonicalLattice
    (originalHeightOneSLinearGenericTensor v M)
    (originalHeightOneSLinearGenericTensor_one v M)

/-- Apply the full-lattice equality to the REAL original
omega|E S6 H0 module. It is the same H0 object whose
determinant is the original `omegaDivisorQuotient` Q1. -/
theorem originalOmegaHeightOneH0CanonicalLattice
    (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    (canLattice (Rv v) (Fv v)
      (Rv v ⊗[𝓞 K]
        HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)).map
      (originalHeightOneSLinearGenericTensor v _).toLinearMap =
      Submodule.span (Rv v)
        (canLattice (𝓞 K) K
          (HR (baseHom (E.ι ≫ C.f))
            ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0) :
              Set (K ⊗[𝓞 K]
                HR (baseHom (E.ι ≫ C.f))
                  ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)) :=
  originalHeightOneSLinearGenericTensor_canLattice v _

/-- Same genuine complete-lattice comparison for the
ORIGINAL omega²|E H0, which defines the global S6 Q2. -/
theorem originalOmegaSquaredHeightOneH0CanonicalLattice
    (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    (canLattice (Rv v) (Fv v)
      (Rv v ⊗[𝓞 K]
        HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)).map
      (originalHeightOneSLinearGenericTensor v _).toLinearMap =
      Submodule.span (Rv v)
        (canLattice (𝓞 K) K
          (HR (baseHom (E.ι ≫ C.f))
            ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0) :
              Set (K ⊗[𝓞 K]
                HR (baseHom (E.ι ≫ C.f))
                  ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)) :=
  originalHeightOneSLinearGenericTensor_canLattice v _

end ArithCoh.Mumford.OriginalS6Divisor
