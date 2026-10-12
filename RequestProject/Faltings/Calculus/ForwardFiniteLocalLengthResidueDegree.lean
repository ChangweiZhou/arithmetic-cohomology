import Mathlib.RingTheory.Length
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.FieldTheory.Finiteness

/-!
# Faltings §2: length times residue degree for a finite local algebra

The pinned Mathlib revision (8f9d9cff6bd728b17a24e163c9402775d9e6a365)
does not yet contain the later `IsLocalRing.length_restrictScalars`
theorem. Rather than importing a non-existent declaration or
postulating the desired multiplicity, this file proves the finite-
length case from the pinned composition-series and exact-sequence API.

If B is local and M has finite length over B, then for an
arbitrary commutative base ring R -> B:

  length_R M = length_B M * length_R kappa(B).

Each simple factor of a B-composition series is *genuinely*
isomorphic to kappa(B). This is obtained from the pinned
`isSimpleModule_iff_quot_maximal` and uniqueness of the maximal
ideal of B, not from a supplied isomorphism or length equality.

Specializing R to a field F and M=B gives for a FINITE local
F-algebra B:

  finrank_F B = length_B B * finrank_F kappa(B),

as an equality in ENat. Nilpotent multiplicities are counted
by length_B B; arbitrary residue extension degrees are retained.

This is the exact missing algebraic predecessor to the existing
source-specific sum over the true finite fibre localizations.

SOURCE WIP ONLY: no local Lean/Lake toolchain is available in
this runtime; these declarations are not compiled or kernel audited.
-/

set_option autoImplicit false
noncomputable section

open IsLocalRing Submodule LinearMap Module
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {R B M : Type*}
variable [CommRing R] [CommRing B] [IsLocalRing B] [Algebra R B]
variable [AddCommGroup M] [Module B M] [Module R M]
  [IsScalarTower R B M]

/-- A true composition-series step in a module over a LOCAL ring B
has quotient isomorphic to the actual residue field of B.
This yields the change of length after restricting scalars to R,
without requiring R itself to be local. -/
theorem localCovBy_length_restrictScalars
    {p q : Submodule B M} (h : p ⋖ q) :
    Module.length R q =
      Module.length R p + Module.length R (ResidueField B) := by
  let f : p →ₗ[B] q := inclusion h.le
  have key : IsSimpleModule B (q ⧸ f.range) := by
    rwa [range_inclusion, ← covBy_iff_quot_is_simple h.le]
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp key
  rw [eq_maximalIdeal hm] at e
  let g : q →ₗ[B] ResidueField B := e.comp f.range.mkQ
  have hf : Function.Injective f := inclusion_injective _
  have hg : Function.Surjective g :=
    e.surjective.comp f.range.mkQ_surjective
  have he : Function.Exact f g :=
    exact_iff.mpr ((e.ker_comp f.range.mkQ).trans f.range.ker_mkQ)
  exact Module.length_eq_add_of_exact
    (f.restrictScalars R) (g.restrictScalars R)
    (by simpa using hf) (by simpa using hg) (by simpa using he)

/-- Finite composition series over the true LOCAL ring B give
the exact scalar-restriction length law. The target factor is
length over R of B's residue field, not an arbitrary degree. -/
theorem finiteLocal_length_restrictScalars
    [IsFiniteLength B M] :
    Module.length R M =
      Module.length B M * Module.length R (ResidueField B) := by
  obtain ⟨s, hs_bot, hs_top⟩ :=
    isFiniteLength_iff_exists_compositionSeries.mp
      (inferInstance : IsFiniteLength B M)
  rw [← Module.length_compositionSeries s hs_bot hs_top]
  suffices ∀ k, Module.length R (s k) =
      (k : ℕ∞) * Module.length R (ResidueField B) by
    rw [← Fin.val_last s.length, ← this, ← RelSeries.last, hs_top]
    exact Module.length_top.symm
  intro k
  induction k using Fin.induction with
  | zero =>
      rw [← RelSeries.head, hs_bot]
      simp
  | succ i hi =>
      simpa [hi, add_one_mul] using
        (localCovBy_length_restrictScalars (R := R) (s.step i))

/-- An actual finite (possibly nonreduced) commutative LOCAL
F-algebra B has k-vector-space degree equal to its
Jordan-Hoelder length times the residue extension degree.
All the relevant finite-length and finite-dimensional instances
are DERIVED from the finite underlying ring. -/
theorem finiteFieldLocalAlgebra_finrank_eq_length_mul_residueFinrank
    (F B : Type*) [Field F] [CommRing B]
    [IsLocalRing B] [Algebra F B] [Finite B] :
    (Module.finrank F B : ℕ∞) =
      Module.length B B *
        (Module.finrank F (ResidueField B) : ℕ∞) := by
  letI : IsNoetherian B B := isNoetherian_of_finite
  letI : IsArtinian B B := isArtinian_of_finite
  letI : IsFiniteLength B B :=
    (isFiniteLength_iff_isNoetherian_isArtinian).mpr
      ⟨inferInstance, inferInstance⟩
  letI : Module.Finite F B := Module.Finite.of_finite
  letI : Finite (ResidueField B) :=
    Finite.of_surjective (IsLocalRing.residue B)
      (IsLocalRing.residue_surjective)
  letI : Module.Finite F (ResidueField B) :=
    Module.Finite.of_finite
  have h := finiteLocal_length_restrictScalars (R := F) (B := B) (M := B)
  rw [Module.length_eq_finrank F B,
    Module.length_eq_finrank F (ResidueField B)] at h
  exact h

end ArithCoh.Faltings.Calculus
