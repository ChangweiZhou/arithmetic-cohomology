# Checked length and residue-degree formula for a finite local algebra

Date: 2026-10-16. Parent: `c4ec46f3b39150743d0173c93e13716a688756f7`, existing `codex/faltings-branch`.

## New checked algebraic result

For any field `k` and commutative local `k`-algebra `B` finite-dimensional over `k`, the theorem `ArithCoh.Faltings.Calculus.finiteLocalAlgebra_finrank_eq_length_mul_residue_finrank` proves

`(dim_k B : ℕ∞) = length_B(B) * (dim_k (IsLocalRing.ResidueField B) : ℕ∞)`.

The residue field is the actual quotient by the maximal ideal, with its inherited `k`-action. No assumption that `k` is a finite field is used. The length remains in extended natural numbers, as in the checked theorem; no additional conversion to an ordinary natural-number statement is claimed.

The equality is proved rather than supplied as a hypothesis. A private finite-length induction restricts scalars along `k → B`. Each simple quotient over the local ring is identified with its actual residue field, and exact-sequence additivity gives the formula. Finite-dimensionality yields the required Noetherian and Artinian instances; the field-module length/finrank comparison then gives the displayed equality.

## Validation

The unchanged producer and exact four-name audit passed on their first attempt at 18:13:50 and 18:13:57 UTC on 2026-10-16. Both compiler exits are zero, setup and compiler stderr are empty, and every axiom report uses only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. All fourteen accepted producer artifact hashes were rechecked; no compiled artifacts are published.

The producer imports four official Mathlib owners and no project modules. The active audit's project closure consists only of the producer and audit. The immutable gate also binds 169 retained source files as evidence; all match the remote parent byte-for-byte. No new donor or compatibility facade is needed.

See the [compact checked receipt](../../verification/faltings-finite-local-algebra-length-20261016/CHECKED_RECEIPT.json) and [exact audit output](../../verification/faltings-finite-local-algebra-length-20261016/FiniteLocalAlgebraLengthAudit.log). This is a focused producer/audit checkpoint, without a whole-branch build or CI claim.

## Geometric joins still required

This closes the algebraic length-times-residue-degree factor, which can later be used to compare the independently defined finite-support coordinate dimension with local intersection contributions. The preceding actual restriction-kernel Euler identity remains checked; this algebra theorem does not yet join it to the original surface intersection multiplicity.

The original surface stalk must not simply be assumed to be a `κ(v)`-algebra. The finite meeting quotient/stalk needs its actual compatible `κ(v)`-action, transport from the surface quotient, and a proof that the original surface-module length agrees with the local algebra's self-length. Its actual residue field and scalar action must also be matched to the geometric residue-field degree.

For a global finite zero scheme, finiteness alone does not identify `Γ(Z,O_Z)` with a single stalk. The support decomposition, or an explicitly justified singleton-support sections-to-stalk comparison, remains to be proved. Kernel identification with the intended Cartier/inverse-ideal tensor line, the cycle/intersection and principal-divisor comparisons, and global insertion/RR assembly remain open. Intrinsic constant-field extension degrees, component higher vanishing, geometric adjunction, and actual determinant/analytic metric constructions remain separate obligations. The prior uncompiled compatibility facade is unchanged, and full arithmetic RR is not complete.
