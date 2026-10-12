module

public import RequestProject.Mumford.OriginalS6HeightOneDeterminantIdealBridge
public import RequestProject.Mumford.OriginalS6DivisorHeightOneMultiplication

/-!
# The LOCAL CANONICAL LATTICE of the TRUE original Cartier sections

The previous G1.8 work proved the exact local/global S6
determinant-ideal equality for the original H0 module M after
base-changing it to R_v. But the actual finite-norm producer
is applied to the LOCALIZED GEOMETRIC COEFFICIENT modules

    P'_v = B_v tensor_B Gamma(E,omega|_E),
    T'_v = B_v tensor_B Gamma(E,omega²|_E),

not directly to R_v tensor_(O_K) H0.

This file bridges that last *module-level* difference using the
already constructed ORIGINAL S6 H0-to-B_v module equivalences.
For each original M and any S-linear equivalence
   e : N ~= (S tensor_R M)
we prove that its TRUE generic base change carries the
ENTIRE canonical lattice of N to the canonical lattice of
S tensor_R M. The proof uses the actual generator images
and inverse of e, not a chosen lattice or determinant map.

Then apply this to the original omega and omega²
`originalOmegaH0ToLocalAlgebraSections.symm` and its
squared analogue, followed by the DIRECT S-linear
generic tensor transport already constructed via the true
Frac(R_v) ~=_S K algebra equivalence.

The result is an *actual map-level equality of canonical
S-lattices* for P'_v/T'_v INSIDE THE FIXED ORIGINAL S6
K-generic H0 spaces. No norm comparison is assumed.

The remaining determinant obligation is to apply the
original fixed K-basis p.basis to this equality (using
`originalS6DetIdeal_scalarExtended`) and then compare
its determinant coordinates to the independently constructed
local F_v-basis used by the positive local norm map.
That latter scalar comparison and integral gluing are still open.

Uncompiled source candidate. No Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.DRR
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section GeometricModuleLatticeChange

variable {R S F M N : Type*}
  [CommRing R] [CommRing S] [Field F]
  [Algebra R S] [Algebra S F]
  [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]

/-- The true canonical lattice is functorial under genuine
integral module equivalences after generic scalar extension.
No freeness, projectivity or determinant-line map is required. -/
theorem originalLocalCanonicalLattice_baseChange
    (e : N ≃ₗ[S] (S ⊗[R] M)) :
    (canLattice S F N).map
      ((LinearEquiv.baseChange S F _ _ e).toLinearMap.restrictScalars S) =
    canLattice S F (S ⊗[R] M) := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨e n, by simp only [LinearEquiv.baseChange_tmul,
      map_one, one_smul]⟩
  · rintro ⟨m, rfl⟩
    exact ⟨(1 : F) ⊗ₜ[S] (e.symm m), ⟨e.symm m, rfl⟩,
      by simp only [LinearEquiv.baseChange_tmul,
        LinearEquiv.apply_symm_apply, map_one, one_smul]⟩

end GeometricModuleLatticeChange

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

private abbrev S := Localization.AtPrime v.asIdeal
private abbrev F := FractionRing (S v)

/-- For an ACTUAL localized geometric S-module N and a
genuine S-linear identification N ~= S tensor_R M
with the ORIGINAL arithmetic H0 module M, construct
the generic comparison to its FIXED original K-vector space.

The first map is the BASE CHANGE of e; the second is the
genuine local-S-linear e_v tensor/cancellation map.
No arbitrary generic H0 comparison is a premise. -/
noncomputable def originalS6ActualLocalGenericEquiv
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]
    (N : Type*) [AddCommGroup N] [Module (S v) N]
    (e : N ≃ₗ[S v] ((S v) ⊗[𝓞 K] M)) :
    letI := originalGenericLocalModule v M
    (F v ⊗[S v] N) ≃ₗ[S v] (K ⊗[𝓞 K] M) := by
  letI := originalGenericLocalModule v M
  exact ((LinearEquiv.baseChange (S v) (F v) _ _ e).restrictScalars (S v)).trans
    (originalHeightOneSLinearGenericTensor v M)

/-- The generic comparison constructed from the ACTUAL
module equivalence e preserves the WHOLE canonical lattice:

   e_generic(canLattice_S N) = span_S(canLattice_R M).

This is an equality of local S-submodules of the SAME
original K-generic H0 module, not equality of Picard classes. -/
theorem originalS6ActualLocalGeneric_canLattice
    (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]
    (N : Type*) [AddCommGroup N] [Module (S v) N]
    (e : N ≃ₗ[S v] ((S v) ⊗[𝓞 K] M)) :
    letI := originalGenericLocalModule v M
    (canLattice (S v) (F v) N).map
      (originalS6ActualLocalGenericEquiv v M N e).toLinearMap =
    Submodule.span (S v)
      (canLattice (𝓞 K) K M : Set (K ⊗[𝓞 K] M)) := by
  letI := originalGenericLocalModule v M
  change (canLattice (S v) (F v) N).map
    (((LinearEquiv.baseChange (S v) (F v) _ _ e).restrictScalars (S v)).trans
      (originalHeightOneSLinearGenericTensor v M)).toLinearMap = _
  rw [LinearEquiv.trans_toLinearMap, Submodule.map_map,
    originalLocalCanonicalLattice_baseChange e,
    originalHeightOneSLinearGenericTensor_canLattice]

variable (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The actual original Cartier omega|E local coefficient module,
identified with the SAME original S6 omega H0 K-generic space
through its genuine geometric H0-to-B_v module map. -/
noncomputable def originalOmegaActualLocalCoeffGeneric :
    let M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0
    letI := originalGenericLocalModule v M
    ((F v) ⊗[S v] (originalPOverLocalB C E a v))
      ≃ₗ[S v] (K ⊗[𝓞 K] M) := by
  exact originalS6ActualLocalGenericEquiv v _
    (originalPOverLocalB C E a v)
    (originalOmegaH0ToLocalAlgebraSections C E a v).symm

/-- The ACTUAL original omega²|E local coefficient module
is compared to the SAME original nonacyclic S6 Q2 H0. -/
noncomputable def originalOmegaSquaredActualLocalCoeffGeneric :
    let M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0
    letI := originalGenericLocalModule v M
    ((F v) ⊗[S v] (originalTOverLocalB C E a v))
      ≃ₗ[S v] (K ⊗[𝓞 K] M) := by
  exact originalS6ActualLocalGenericEquiv v _
    (originalTOverLocalB C E a v)
    (originalOmegaSquaredH0ToLocalAlgebraSections C E a v).symm

/-- The WHOLE canonical lattice of the actual original
localized Cartier omega|E coefficient P'_v maps exactly
to the extension of the original global S6 H0 lattice. -/
theorem originalOmegaActualLocalCoeff_canLattice :
    let M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0
    letI := originalGenericLocalModule v M
    (canLattice (S v) (F v)
      (originalPOverLocalB C E a v)).map
      (originalOmegaActualLocalCoeffGeneric v C E a).toLinearMap =
    Submodule.span (S v)
      (canLattice (𝓞 K) K M : Set (K ⊗[𝓞 K] M)) := by
  exact originalS6ActualLocalGeneric_canLattice v _
    (originalPOverLocalB C E a v)
    (originalOmegaH0ToLocalAlgebraSections C E a v).symm

/-- The corresponding canonical lattice equality for
the ACTUAL original localized squared-differential
Cartier coefficient T'_v, on the original S6 Q2 H0. -/
theorem originalOmegaSquaredActualLocalCoeff_canLattice :
    let M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0
    letI := originalGenericLocalModule v M
    (canLattice (S v) (F v)
      (originalTOverLocalB C E a v)).map
      (originalOmegaSquaredActualLocalCoeffGeneric v C E a).toLinearMap =
    Submodule.span (S v)
      (canLattice (𝓞 K) K M : Set (K ⊗[𝓞 K] M)) := by
  exact originalS6ActualLocalGeneric_canLattice v _
    (originalTOverLocalB C E a v)
    (originalOmegaSquaredH0ToLocalAlgebraSections C E a v).symm

end ArithCoh.Mumford.OriginalS6Divisor
