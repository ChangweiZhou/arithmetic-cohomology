# Actual ordered rectangles: affine geometry and coefficient comparison

This capsule proves a section-level relative comparison for the original ordered parameter family. The exact acceptance receipt and complete declaration audit determine its checked status.

## Checked mathematical endpoint

For schemes X and Y over Spec R and affine opens U in X and V in Y, the source constructs the actual open rectangle p⁻¹(U) ∩ π⁻¹(V) in X ×_(Spec R) Y and proves that it is affine. For a module E whose restriction to U is quasicoherent, it constructs

Γ(Y,V) ⊗_R Γ(E,U) ≃ Γ(p*E, p⁻¹(U) ∩ π⁻¹(V)).

This is linear over the original projection action of Γ(Y,V). Its value on a pure tensor is the literal projection scalar times the restriction of the same global pullback-adjunction-unit section. It commutes with actual restrictions in both U and V; base-open restriction uses the original ring restriction Γ(V) → Γ(V′).

For the original complex ordered family, the module hypothesis is derived from the original locally rank-one frames. The public specialization applies to every r, including r = 0 and collisions, without a distinct-point, H¹-vanishing, equal-rank, or supplied relative determinant comparison assumption.

## What this does not prove

This is not a global relative determinant, theta, metric, or arithmetic Riemann–Roch theorem. Remaining work includes the relative Čech chain comparison, acyclicity assembly and cycle/boundary scalar extension; finite relative models and overlap homotopies; determinant descent; negative-theta identification and rigidification; and metric/arithmetic-degree normalization.

The actual derived evaluation map and its overlap homotopies must be retained. Coning only H⁰ evaluation and appending an unrelated constant H¹ summand can lose the nonzero extension class. Arbitrary fibre equivalences do not prove a global sheaf isomorphism.

## Verification and reproduction

The two Lean files are byte-exact checked sources, not documentation-edited compatibility variants. The source depends only on the three existing project imports; PREREQUISITE_SOURCE_BINDING.json binds their complete 117-source project closure to the existing branch. No new prerequisite source or compiled artifact is included here.

The compiler is Lean 4.28.0 with the repository's pinned Mathlib and accepted project context. Each producer/audit job used a 180-second timeout, one worker, a 6500 MB Lean memory limit, 200000 heartbeats and a 5 GiB disk-reserve guard. The explicit maxRecDepth 2000 setting handles the depth of concrete sheaf/functor expressions without raising the heartbeat budget.

To reproduce, build the existing project prerequisites, expose their compiled artifacts and this capsule's output directory through LEAN_PATH, then run Lean from this capsule's source directory, compiling FaltingsOrderedRelativeRectangleComparison.lean before FaltingsOrderedRelativeRectangleComparisonAudit.lean. Keep the module basenames unchanged because the audit includes private module-owned helpers and generated declarations.

The recorded producer and audit receipts bind commands, source hashes, artifact hashes, duration and logs. ACCEPTANCE.json records the complete declaration count and allowed axiom set. The audit enumerates every declaration owned by the new module, rather than omitting private helpers.
