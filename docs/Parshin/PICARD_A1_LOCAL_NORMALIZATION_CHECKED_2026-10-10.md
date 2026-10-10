# Picard A1: checked local normalization bridge — 2026-10-10

## Frozen verification receipt

- **Research branch:** `research/picard-node-normalization-closure-20261010`
- **Checked commit:** `8eeba0973433ab20766e128ab75a9f1375c99de6`
- **GitHub Actions run:** https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38070597034
- **Lean toolchain:** `leanprover/lean4:v4.28.0` (repository `lean-toolchain`)
- **Focused target:** `RequestProject.Parshin.PicardCompletedIntegralClosure.FractionFieldInstanceAudit`
- **Result:** PASS, 3,243 jobs. Audit traversed 8 declarations in 4 named modules. Recursive axioms: `Quot.sound`, `propext`, `Classical.choice`. No additional axioms.

## What the new checked declarations actually prove

| Module | Declaration | Exact mathematical scope |
|---|---|---|
| `FractionFieldInstance` | `fractionRing_of_common_denominator` | From injective `A→S` and a concrete nonzero common conductor denominator, constructs the genuine Mathlib `IsFractionRing A (FractionRing S)` |
| `FractionFieldInstance` | `completed_cover_fractionRing_instance` | Instantiates that theorem for the **actual monic cubic cover** and **full formal-series toric node**, using already checked injection and `s^4` conductor |
| `ParameterRegularity` | `completed_node_parameter_regular` | The smoothing parameter `s=UV` is a nonzerodivisor in the actual quotient |
| `ParameterRegularity` | `completed_node_parameter_ne_zero` | Nonzero smoothing parameter under an explicitly stated nontriviality premise |
| `ParameterRegularity` | `completed_node_parameter_power_regular` | All powers of the smoothing parameter are nonzerodivisors |
| `ParameterRegularity` | `completed_node_divisor_regular` | Any coefficient-ring factor dividing `s` is regular, in particular a DVR uniformizer when `s=unit*pi^n` |
| `CubeUnitHensel` | `henselian_cube_unit` | Produces an actual unit `gamma` with `gamma^3=C` from a simple approximate root of `X^3-C` in a Henselian local ring where 3 is a unit |
| `NormalizationEndpoint` | `actual_completed_picard_integralClosure_of_node_normal` | Actual `IsIntegralClosure` of the completed cubic source in the toric node's fraction field, **conditional only on supplied target normality as far as the purely completed-algebra result is concerned**; the concrete `gamma` and its relation are inputs to be produced in the Picard chart |

## What remains mathematically distinct

**The pivotal Lean theorem still missing is**

```lean
IsIntegrallyClosed (PicardToricIntegration.SeriesNode s)
```

under the complete local PID/DVR hypotheses with nonzero nonunit `s`. This is a claim about a *constructed quotient*, not an abstract `[IsIntegrallyClosed _]` premise. The paper-level proof via Serre `R1 + S2` exists. An alternative compatible with current mathlib infrastructure proceeds through the already checked Weierstrass quadratic presentation with squarefree discriminant `W^2-4s`; its quadratic-order trace/norm *integrality* bridge is the remaining substantial step. The completed normality claim is NOT derivable merely from the checked `IsDomain` producer, squarefree discriminant or squarefree denominator lemmas.

**The global geometry still missing** is to construct the blowup and its finite normalization as actual `Scheme` objects, prove compatibility of the actual local algebraization/completion with the above source, and check every tail/main/branch/infinity chart. Hensel's completed-ring cube-root existence does not itself prove this Scheme-level transport.

The separate A2–A4 endpoints remain: actual dualizing sheaf and Hodge/bicanonical pushforwards; geometric Petri map and its cokernel; canonical integral Deligne pairing and Hermitian metric and final thickness equality. No genus-three-specific de Jong modular form or general genus-three Petri-height theorem is assumed. No reduced-node Parshin inequality is claimed.

**No new conditional `Real`-valued inequality was added in this round.** New mathematical output is the actual fraction-ring producer, explicit parameter regularity and Hensel cube root, plus the terminal algebraic `IsIntegralClosure` bridge, all individually kernel audited.
