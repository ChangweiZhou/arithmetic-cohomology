module

public import RequestProject.Mumford.OriginalS6DeterminantScalarExtension
public import RequestProject.DRR.FractionFieldCanonicalLattice
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Genuine local canonical-lattice transport from original generators

The previous height-one S6 work derived a concrete generic tensor
comparison taking each original geometric H0 generator

    1_F tensor_S (1_S tensor_R m)   |->   1_K tensor_R m.

A generator identity is not by itself equality of determinant
IDEALS. This module proves the missing entire-LATTICE extension
principle, without postulating a Picard equality:

(1) The canonical S-lattice of S tensor_R M in the generic space
    F tensor_S (S tensor_R M) is precisely the S-span of the
    displayed ORIGINAL section generators 1 tensor (1 tensor m).

(2) Consequently, for a TRUE S-linear generic module
    equivalence e to the original K tensor_R M, normalized on
    these generators, the image of that ENTIRE local canonical
    lattice under e is exactly

      span_S (canLattice R K M).

The first step is proved by genuine tensor induction; the
second by map-of-spans and the generator normalization. Neither
step assumes an equality of determinant ideals or a chosen
comparison scalar.

For the original S6 finite Cartier divisor, the next adapter
must instantiate e as the S-linear map induced by the native
Frac(S) to K algebra equivalence and tensor cancellation.
Then apply the EXISTING exact `detIdeal_scalarExtension` with
the original S6 reference bases to identify Q1/Q2.

The eventual local positive norm map, Deligne descent, Mumford-13
and metric comparison remain OPEN.

Typechecked with the pinned toolchain on 2026-10-14 after two proof repairs.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

open ArithCoh.DRR

section GenericOriginalCanonicalSpan

variable {R S F K M : Type*}
  [CommRing R] [CommRing S]
  [Field F] [Algebra R S] [Algebra S F]
  [Field K] [Algebra R K] [Algebra S K]
  [AddCommGroup M] [Module R M]
  [Module S (K ⊗[R] M)]

/-- The true local canonical lattice, directly as the image of
the original S-module S tensor_R M in its F-generic space,
is generated over S by the literal original section images
`1_F tensor (1_S tensor m)`.

This identity does NOT require M to be free or projective. -/
theorem localCanonicalLattice_span_originalGenerators :
    canLattice S F (S ⊗[R] M) =
      Submodule.span S
        (Set.range (fun m : M =>
          (1 : F) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m))) := by
  apply le_antisymm
  · rintro z ⟨x, rfl⟩
    change (1 : F) ⊗ₜ[S] x ∈
      Submodule.span S (Set.range
        (fun m : M => (1 : F) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m)))
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
        simpa only [TensorProduct.tmul_add] using
          (Submodule.span S (Set.range
            (fun m : M => (1 : F) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m)))).add_mem hx hy
    | tmul s m =>
        have h :
            (1 : F) ⊗ₜ[S] (s ⊗ₜ[R] m) =
              s • ((1 : F) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m)) := by
          rw [← TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            smul_eq_mul, mul_one]
        rw [h]
        exact Submodule.smul_mem _ s
          (Submodule.subset_span ⟨m, rfl⟩)
  · rw [Submodule.span_le]
    rintro x ⟨m, rfl⟩
    exact ⟨(1 : S) ⊗ₜ[R] m, rfl⟩

/-- This is the normalized whole-lattice comparison.
The hypothesis he concerns only the concrete original section
generators; the conclusion compares ENTIRE S-submodules via
the explicitly given S-linear generic map.

No lattice equality is assumed as a premise. -/
theorem genericTensorEquiv_maps_localCanonicalLattice
    (e : (F ⊗[S] (S ⊗[R] M)) ≃ₗ[S] (K ⊗[R] M))
    (he : ∀ m : M,
      e ((1 : F) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m)) =
        (1 : K) ⊗ₜ[R] m) :
    (canLattice S F (S ⊗[R] M)).map e.toLinearMap =
      Submodule.span S
        (canLattice R K M : Set (K ⊗[R] M)) := by
  rw [localCanonicalLattice_span_originalGenerators,
    Submodule.map_span]
  have hSet :
      e '' (Set.range (fun m : M =>
        (1 : F) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m))) =
      (canLattice R K M : Set (K ⊗[R] M)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, (he m).symm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨(1 : F) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m),
        ⟨m, rfl⟩, he m⟩
  exact congrArg (Submodule.span S) hSet

end GenericOriginalCanonicalSpan

end ArithCoh.Mumford.OriginalS6Divisor
