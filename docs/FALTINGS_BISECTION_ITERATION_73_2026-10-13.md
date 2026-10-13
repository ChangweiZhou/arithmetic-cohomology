# Faltings iteration 73 — reverse bisection of nonaffine quotient descent

Date: **2026-10-13**. Repository: `ChangweiZhou/arithmetic-cohomology`.
Existing branch: `codex/faltings-branch`. **No new branch.**

## Backward dependency bisection

Desired eventual result: the *actual* global original ordered-pair quotient
`q : B = X_ℂ × X_ℂ → Q` should be a categorical coequalizer of its real
factor swap among **all schemes**, not only maps with an affine target. This
is needed before descending the existing original ordered universal effective
degree-two Cartier divisor to the symmetric target.

Reverse the final descent into four independent obligations:

1. **Topological quotient and descent of saturated opens:** show the same
   `q` is closed and surjective; hence it has the quotient topology.
   A source open saturated for q-fibres descends to a real target scheme open.
2. **Fibre/orbit classification:** prove on *all original scheme points*
   (not just closed complex points) that two points of `B` have the same
   q-image exactly when they are related by the original transposition. This
   turns swap-invariant target-open inverse images into q-saturated opens.
3. **Structure-sheaf descent:** on each descended open, identify the
   scheme-map coefficients through the true fixed-subalgebra/localized
   structure-sheaf comparison, not only the continuous quotient map.
4. **Nonaffine gluing:** glue the morphisms on the descended target-affine
   preimages, prove agreement on actual intersections and uniqueness for
   arbitrary target schemes. Then descend the true ordered universal
   Cartier divisor and its finite-flat rank-two family.

## Source amendment

`RequestProject/Archimedean/ComplexFibreOriginalGlobalSymmetricTopologicalDescent.lean`
provides three original-object theorems:

- `complexFibreOriginalGlobalSymmetricQuotient_isQuotientMap`: from
  iterations 62/72's original surjective finite q, infer universally closed
  and apply the pinned Mathlib `IsClosedMap.isQuotientMap`.
- `complexFibreOriginalGlobalSymmetricQuotient_saturatedOpen_descends`:
  an *explicit* q-fibre saturation equality gives a real quotient-target
  Zariski open with precisely the desired preimage.
- `complexFibreOriginalGlobalSymmetricQuotient_continuous_existsUnique`:
  a continuous map constant on q-fibres has a **unique continuous** factor
  into ANY topological target, using the true quotient topology. Fibre
  constancy is not falsely inferred from swap invariance.

The module imports the *existing original global map*, not a synthetic
formal quadratic ring, and does not alter older source files.

## Remaining gaps after iteration 73

| ID | Exact missing producer or acceptance gate | Status |
| --- | --- | --- |
| G0 | Lean parser, elaboration, kernel and axiom receipts for iterative symmetric sources 9–73 | **U**; not run |
| S2c-top | q finite+surjective ⇒ topological quotient; q-saturated opens descend; fibrewise-constant continuous maps factor uniquely | **U-73** source |
| **S2c-orbit** | **First missing mathematical leaf:** true prime-spectrum fibre is one orbit under original involution, local then glued globally | **M** |
| S2c-sheaf | Invariant maps to target affines on descended source opens have the exact quotient structure-sheaf restriction; overlap compatibility | **M** |
| S2c-all | Categorical quotient into arbitrary nonaffine schemes; target separation/properness checked independently | **M** |
| S3/S4 | Genuine length-two universal Cartier divisor and line-bundle/restriction/finite-flat descent from ordered base to quotient | **M** |
| I1–I4 | Collision jet H¹/Čech/S6 determinant insertion, metric comparison, adjacent-swap, theta/Abel–Jacobi descent | **M**, narrow subproducers only |
| M1–M4 | One global positive smooth Green O(p) metric, canonical normalized Bergman area and original metric coherence | **M** |
| R1–R4 | Original arithmetic RR horizontal, vertical, infinite, principal relations and divisor generation | **M** |
| V/H | Genuine Haar volume/height/component intersection/effectivity | **M** |
| N1/N2 | Global Mumford/Noether same section and Quillen/η/δ exact normalization | **M** |
| Z1–Z4 | Original effective divisor ↔ H⁰/unit classification, exact fixed-class Green series pole, uniform estimates, covers | **M** |
| D1–D3 | Faltings 2021 actual semistable/plumbing/period/Green/δ degeneration geometry | **M** |

**First next mathematical leaf:** prove the local prime fibre/orbit theorem for
`A_U^{τ_U} ⊆ A_U` (incomparability + norm relation) and transport it through
the **true cartesian quotient-chart squares** of iteration 71. Only then can
the current source-level topological descent be applied to inverse images of
arbitrary affine target opens.

**Scope and verification:** This is a carefully delimited source amendment,
not full completion of Faltings 1984/2021. No compiler, Lake build, GitHub
Actions, parser/kernel, or axiom verification was run. All new statements are
**U source candidates**, not checked theorems. Existing branch main divergence
and unrelated Parshin work are unchanged.
