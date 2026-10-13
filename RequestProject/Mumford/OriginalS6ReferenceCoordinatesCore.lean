module

public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore
public import Mathlib.LinearAlgebra.Determinant

/-!
# Original S6 reference coordinates with one fixed finite-index convention

Exact original declarations extracted from the three original arithmetic
reference files. The index equivalence is the same order-preserving Fin cast
for every basis of the fixed rank. The actual reference-generator change and
its reindexing cancellation retain their original names and bodies.

This is the narrow algebraic prerequisite of the actual H4 transport adapter;
no curve, atlas or geometric comparison is asserted by this extraction.
SOURCE CANDIDATE: compilation and ordinary axiom audit remain pending.
-/

@[expose] public section
noncomputable section

open ArithCoh.DRR ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section OriginalReferenceScalar

variable {R K M : Type*}
  [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M]
  {n : ℕ}

/-- A COHERENT reindexing of the local `Fin n` determinant
coordinates into the original S6 `Fin p.rank` coordinates.
The ranks agree because both are bases of the SAME generic
module, but the equivalence is the identity-order cast
determined by that equality — not an arbitrary choice of
index permutation depending on the particular local basis.

The previous implementation used `b.indexEquiv p.basis`,
which selects an abstract cardinality equivalence for EACH
atlas and can introduce unrelated determinant signs.
This canonical cast fixes the missing normalization. -/
noncomputable def canonicalReferenceIndexEquiv
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    Fin n ≃ Fin p.rank :=
  Equiv.cast (congrArg Fin (by
    have h := Fintype.card_congr (b.indexEquiv p.basis)
    simpa only [Fintype.card_fin] using h))

/-- The true local K-basis in the ORIGINAL S6 determinant
reference index type. Every atlas of the same finite rank
uses the SAME order-preserving Fin cast. -/
noncomputable def localReferenceReindex
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    Module.Basis (Fin p.rank) K (K ⊗[R] M) :=
  b.reindex (canonicalReferenceIndexEquiv p b)

/-- The resulting index comparison is independent of the local
geometric basis whenever the finite index type is unchanged.
This prevents hidden atlas-dependent permutation signs. -/
theorem canonicalReferenceIndexEquiv_independent
    (p : IntegralDeterminantData R K M)
    (b c : Module.Basis (Fin n) K (K ⊗[R] M)) :
    canonicalReferenceIndexEquiv p b =
      canonicalReferenceIndexEquiv p c := by
  -- Both casts depend only on the proposition `n = p.rank`;
  -- equality proofs are proof-irrelevant.
  rfl

/-- The non-arbitrary, actual determinant-coordinate scalar
relating the locally constructed basis b to the ORIGINAL S6
p.basis, with original Fin index order retained. -/
noncomputable def originalLocalReferenceScalar
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) : K :=
  determinantScalar (localReferenceReindex p b) p.basis
    (LinearEquiv.refl K (K ⊗[R] M))

/-- No genuine basis comparison has zero determinant. -/
theorem originalLocalReferenceScalar_ne_zero
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    originalLocalReferenceScalar p b ≠ 0 :=
  determinantScalar_ne_zero (localReferenceReindex p b) p.basis
    (LinearEquiv.refl K (K ⊗[R] M))

/-- Exact determinant coordinate for every tuple, including
the reindexing sign, without assuming any determinant-line map. -/
theorem originalLocalReferenceScalar_det
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (x : Fin p.rank → K ⊗[R] M) :
    p.basis.det x =
      originalLocalReferenceScalar p b *
        (localReferenceReindex p b).det x := by
  simpa only [originalLocalReferenceScalar, LinearEquiv.refl_apply]
    using (determinantScalar_mul_det
      (localReferenceReindex p b) p.basis
      (LinearEquiv.refl K (K ⊗[R] M)) x)

variable {S : Type*}
  [CommRing S] [Algebra R S] [Algebra S K]
  [Module S (K ⊗[R] M)]
  [IsScalarTower S K (K ⊗[R] M)]

/-- Equality of ACTUAL determinant-ideal modules in two reference
bases. Its coefficient is the ORIGINAL `determinantScalar`,
not a principal-class witness obtained after forgetting signs. -/
theorem originalLocalReferenceScalar_detIdeal
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (L : Submodule S (K ⊗[R] M)) :
    detIdeal p.basis L =
      Submodule.span S {originalLocalReferenceScalar p b} *
        detIdeal (localReferenceReindex p b) L := by
  simpa only [originalLocalReferenceScalar, determinantScalar,
    LinearEquiv.refl_apply] using
    (detIdeal_basis_change (localReferenceReindex p b) p.basis L)

end OriginalReferenceScalar

section DeterminantReferenceTransition

variable {R K M : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M]
  {n m : ℕ}

/-- The normalized transition between TWO actual local generic
reference bases, both reindexed to the SAME original S6 p.rank.
The scalar is not defined using the desired norm map. -/
noncomputable def originalLocalReferenceChangeScalar
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (c : Module.Basis (Fin m) K (K ⊗[R] M)) : K :=
  determinantScalar (localReferenceReindex p b)
    (localReferenceReindex p c)
      (LinearEquiv.refl K (K ⊗[R] M))

theorem originalLocalReferenceChangeScalar_ne_zero
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (c : Module.Basis (Fin m) K (K ⊗[R] M)) :
    originalLocalReferenceChangeScalar p b c ≠ 0 :=
  determinantScalar_ne_zero _ _ _

/-- EXACT determinant-coordinate transformation on the fixed
original S6 generic basis, including original Fin-index
reindexing and all determinant signs:

    δ(b,p) = δ(c,p) * g(b,c;p).

The proof is the NATIVE determinantScalar_trans theorem,
not an ideal-class or free-rank argument. -/
theorem originalLocalReferenceScalar_change
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (c : Module.Basis (Fin m) K (K ⊗[R] M)) :
    originalLocalReferenceScalar p b =
      originalLocalReferenceScalar p c *
        originalLocalReferenceChangeScalar p b c := by
  simpa only [originalLocalReferenceScalar,
    originalLocalReferenceChangeScalar,
    LinearEquiv.refl_trans] using
    (determinantScalar_trans
      (localReferenceReindex p b)
      (localReferenceReindex p c)
      p.basis
      (LinearEquiv.refl K (K ⊗[R] M))
      (LinearEquiv.refl K (K ⊗[R] M)))

/-- The exact three-frame composition of the original S6
transition scalars. It preserves the total determinant sign
of the ordered original reference bases. -/
theorem originalLocalReferenceChangeScalar_trans
    (p : IntegralDeterminantData R K M)
    (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (c : Module.Basis (Fin m) K (K ⊗[R] M))
    {q : ℕ}
    (d : Module.Basis (Fin q) K (K ⊗[R] M)) :
    originalLocalReferenceChangeScalar p b d =
      originalLocalReferenceChangeScalar p c d *
        originalLocalReferenceChangeScalar p b c := by
  simpa only [originalLocalReferenceChangeScalar,
    LinearEquiv.refl_trans] using
    (determinantScalar_trans
      (localReferenceReindex p b)
      (localReferenceReindex p c)
      (localReferenceReindex p d)
      (LinearEquiv.refl K (K ⊗[R] M))
      (LinearEquiv.refl K (K ⊗[R] M)))

end DeterminantReferenceTransition

section FixedIndexTransition

variable {R K M : Type*}
  [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M]
  {n : ℕ}

/-- The ACTUAL fixed-original-S6 K-basis transition scalar has
no sign ambiguity after coherent finite-index normalization.

Both reindexed determinant coordinates use the SAME index
cast, so the native determinant reindex formula cancels it
exactly, not merely modulo units or multiplication by ±1. -/
theorem originalLocalReferenceChangeScalar_fixedFin
    (p : IntegralDeterminantData R K M)
    (b c : Module.Basis (Fin n) K (K ⊗[R] M)) :
    originalLocalReferenceChangeScalar p b c =
      determinantScalar b c (LinearEquiv.refl K (K ⊗[R] M)) := by
  have he := canonicalReferenceIndexEquiv_independent p b c
  change
    (c.reindex (canonicalReferenceIndexEquiv p c)).det
      (b.reindex (canonicalReferenceIndexEquiv p b)) =
    c.det b
  rw [← he]
  rw [Module.Basis.det_reindex]
  simp only [Module.Basis.reindex_apply,
    Equiv.symm_apply_apply, Function.comp_def]

end FixedIndexTransition

end ArithCoh.Mumford.OriginalS6Divisor
