module

public import RequestProject.Mumford.OriginalS6HeightOneAtlasReferenceScalarBisection
public import RequestProject.Mumford.OriginalS6HeightOneNormReferenceScalars
public import Mathlib.LinearAlgebra.Determinant

/-!
# H12: remove the hidden finite-index sign from ORIGINAL S6 atlas transitions

The H12 audit exposed a genuine normalization problem:
`localReferenceReindex` previously chose `b.indexEquiv p.basis`
separately for every local basis. Mathlib's `Basis.indexEquiv`
is selected from abstract cardinality equivalence, so its
underlying permutation is not proven independent of the
original omega atlas. Such a permutation can change an
actual determinant scalar by its SIGN, and the H11
`cP²=cT*cB` conclusion would not follow in fixed S6
coordinates without tracking those signs.

The original normalization producer is now REPAIRED to use
the SAME order-preserving `Fin` cast for every basis of
the same rank, with the rank equality obtained from the
genuine bases. This is a source change to the ORIGINAL
S6 δ producer, not a new parallel determinant convention.

The present module proves its exact benefit:

  originalLocalReferenceChangeScalar(p,b,c)
       = determinantScalar(b,c,id)

whenever b,c have the SAME finite index type `Fin n`.
The left side is the ACTUAL H11 reference scalar obtained
by reindexing to the original S6 `Fin p.rank`; the right
side is the ordinary determinant of the genuine local
basis change. The proof uses the native
`Module.Basis.det_reindex` and cancellation of the
SAME finite index equivalence on both sides.

This yields the exact original K-coordinate formulas for
the true Cartier local B,P,T bases:
  cB(a,b) = det_(b_B,b) (b_B,a),
  cP(a,b) = det_(b_P,b) (b_P,a),
  cT(a,b) = det_(b_T,b) (b_T,a),
with NO independently chosen permutation signs.

What remains is to prove that the original semilinear
F_v→K maps take the actual B_v atlas-change basis vectors
to the SAME fixed original H0 basis vectors.
The generic determinant theorem
`semilinearTwoBasisTransition` now applies directly,
without an extra sign correction.

All source-only candidates; no Lean/Lake/Actions/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.SerreLambda

namespace ArithCoh.Mumford.OriginalS6Divisor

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

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

/-- Actual original Q1 reference transition of TWO independent
omega atlases is the direct determinant of the two
geometrically constructed K-bases — no separate sign factor. -/
theorem originalOmegaQ1AtlasChangeScalar_eq_det :
    originalOmegaQ1AtlasChangeScalar v C E a b =
      determinantScalar
        (originalOmegaLocalBasisInS6K v C E a)
        (originalOmegaLocalBasisInS6K v C E b)
        (LinearEquiv.refl K _) :=
  originalLocalReferenceChangeScalar_fixedFin _ _ _

/-- The actual ORIGINAL omega² Q2 reference scalar likewise
equals the raw determinant of its two transported finite
Cartier-section bases in the SAME global K-generic H0 module. -/
theorem originalOmegaSquaredQ2AtlasChangeScalar_eq_det :
    originalOmegaSquaredQ2AtlasChangeScalar v C E a b =
      determinantScalar
        (originalOmegaSquaredLocalBasisInS6K v C E a)
        (originalOmegaSquaredLocalBasisInS6K v C E b)
        (LinearEquiv.refl K _) :=
  originalLocalReferenceChangeScalar_fixedFin _ _ _

/-- The third original Cartier algebra B reference transition,
retaining the same originally selected global S6 determinant
basis, has NO arbitrary atlas-dependent index permutation. -/
theorem originalCartierBAtlasChangeScalar_eq_det :
    originalCartierBAtlasChangeScalar v C E a b =
      determinantScalar
        (originalBLocalBasisInS6K v C E a)
        (originalBLocalBasisInS6K v C E b)
        (LinearEquiv.refl K _) :=
  originalLocalReferenceChangeScalar_fixedFin _ _ _

end ArithCoh.Mumford.OriginalS6Divisor
