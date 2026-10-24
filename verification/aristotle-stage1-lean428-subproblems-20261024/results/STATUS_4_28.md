# IutBridge428 standalone lemma files: status (Lean 4.28 check only)

Toolchain: Lean `v4.28.0`, with Mathlib at commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
This was a separate scratch project, not the accepted 4.32 repository. Nothing in the 4.32
repository was built or changed.

**Scope.** This is a 4.28 check only. It does NOT certify Gate A, any original theta-root
object, the canonical `E`, any global class identification, or `hJoint`. The files contain
generic Mathlib-only algebra, meant to be integrated and rechecked under 4.32 later.

## Files

| File | Namespace | Result under 4.28 |
| --- | --- | --- |
| `RequestProject/IutBridge428/RescaledRoot.lean` | `IutBridge428.RescaledRoot` | compiles, no errors or warnings |
| `RequestProject/IutBridge428/NormalizationQuotient.lean` | `IutBridge428.NormalizationQuotient` | compiles, no errors or warnings |
| `RequestProject/IutBridge428/AxiomCheck.lean` | (audit only) | compiles; runs the `#print axioms` commands |

None of the files contains `sorry`, `admit`, `axiom` or `implemented_by`.

Imports used:
- `RescaledRoot.lean`: `Mathlib.RingTheory.AdjoinRoot` only.
- `NormalizationQuotient.lean`: `Mathlib.Algebra.Group.Basic`, `Mathlib.Algebra.Group.Units.Basic` and `Mathlib.Algebra.Field.Basic`.

**Integration note.** The two source files start with `module` / `public import` /
`@[expose] public section`. If the 4.32 repository uses non-module files, delete the
`module` line, change `public import` to `import`, and delete the `@[expose] public section`
line (that section is never explicitly closed, so no matching `end` needs removing). The audit file is intentionally not a module, because 4.28 rejects
`#print axioms` inside a module.

## `#print axioms` results (4.28)

Every declaration depends only on standard axioms, all within `propext`, `Classical.choice` and `Quot.sound`:

- `rescaledPow`, `rescaledPow_of`, `rescaledPow_root`, `rescaledPow_unique`, `rescaledPow_id`,
  `rescaledPow_comp`, `rescaledPow_congr`, `rootAction`, `rootAction_comp`, `rootActionEquiv`,
  `rescaledPow_equivariant`, `rescaledPow_factorization`, `unitRescaleEquiv`,
  `rescaledPow_factorization_unit`: `[propext, Classical.choice, Quot.sound]`
- `rescaledPow_comp_coeff`: `[propext, Quot.sound]`
- `rescaledPow_comp_deg`: `[propext]`
- `F_eq_F_mul_lambda_pow`, `lambda_transitivity`, `root_coordinate`: `[propext]`
- `quotient_invariant`, `quotient_comp_eq`: `[propext, Classical.choice, Quot.sound]`

## Statement notes

- `RootAlg a N := AdjoinRoot (X ^ N - C a)`.
- `rescaledPow f v hfa hkN` takes `hfa : f a = v ^ N * b` and `hkN : k * N = M`. It is
  defined with `AdjoinRoot.lift`: constants map through `f`, and `root ↦ of v * root ^ k`.
  No positivity, nonvanishing or unit premise is used.
- **Composition.** In `rescaledPow_comp` the composite's coefficient relation
  (`rescaledPow_comp_coeff`) and degree relation `(l * k) * N = L` (`rescaledPow_comp_deg`)
  are derived from the inputs, not assumed. The proof arguments are handled by
  `rescaledPow_congr`: the map depends only on `f`, `v` and `k`, never on the proofs.
- **Root action.** `rootAction a N ζ hζ` sends `root ↦ of ζ * root`; it is the rescaled
  map with `f = id`, `v = ζ` and `k = 1`.
  - Composition order: `ρ(ζ) ∘ ρ(ζ') = ρ(ζ' * ζ)`.
  - Equivariance: if `f ζA = ζB ^ k`, then `Φ ∘ ρ_A(ζA) = ρ_B(ζB) ∘ Φ`.
- **Factorization.** `rescaledPow f v = powLift k ∘ unitRescale v ∘ baseLift f` holds for
  any `v`. When `v` is a unit, the middle factor is a ring isomorphism (`unitRescaleEquiv`).
  The `baseLift` and `powLift` here are local special cases of `rescaledPow`. Their
  correspondence with the repository's existing `baseLift` and `powLift` still has to be
  checked during integration.
- **Group identities.** These hold in any `CommGroup`, for example `Kˣ` or `Rˣ`. Positivity
  of `N`, `k` and `j` is not needed, so it is not assumed.
- **Cancellation lemma.** `quotient_invariant` needs only `a x ≠ 0`. Under Lean's convention
  `y / 0 = 0`, the hypothesis `g x ≠ 0` is not needed. A variant that also takes the
  requested (unused) hypothesis `g x ≠ 0` is provided as `quotient_invariant_of_ne_zero`.
