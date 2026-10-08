# M12 — fixed double-conic geometric realization

This iteration closes the basepoint local-ring obligation. It does **not**
complete M12's global stable-family, dualizing-sheaf or direct-image construction.
The published starting point is `9cd39520f8d81b7dd5ffe335052889bd476db7d0`,
on the existing shared `codex/parshin-ramification` checkout.

## Concrete geometric input now proved

The frozen quartic is

\[
f=X^4+Y^4+Z^4+X^3Y+2XYZ^2+3YZ^3+Y^3Z,
\qquad q=XZ-Y^2.
\]

Every nonzero homogeneous basepoint tuple satisfying the repository equations
`q=0`, `w=0`, `w^2=f` has `Z != 0`. Normalize to `Z=1` and set
`Q=x-y^2`. The actual surface coordinate ring used by the proof is

\[
A=K[y,Q,w]/\bigl(w^2-f(Q+y^2,y,1)\bigr).
\]

This is an explicit `AdjoinRoot` quotient of polynomial rings. The nonlinear
change of coordinates is an actual `RingEquiv` from
`K[y,x,w]/(w^2-f(x,y,1))`; it sends the original base generators to `Q,w`.
It is not a structure containing geometric conclusions.

The restriction to `Q=0` is

\[
B(y)=y^8+y^7+y^4+3y^3+3y+1.
\]

`BasepointSurface` proves that `Q` is a nonzerodivisor in `A`, and `w` is a
nonzerodivisor in `A/(Q)`. Its existing two-generator Rees consumer therefore
constructs the actual incidence presentation for the base ideal in `A`.
This concerns generators **on the double-plane surface**, not the older
regularity of two defining equations in an ambient polynomial ring.

For every `a` with `B(a)=0`, `BasepointLocal` constructs the evaluation map
`A -> K`, its prime kernel `p_a`, and the actual localization `A_(p_a)`.
The exact branch Bezout certificate already in the repository proves
`B'(a) != 0` in characteristic zero. For `U_a=B/(y-a)` it proves

\[
(y-a)U_a=w^2-QG(Q,y),\qquad U_a(a)=B'(a)\ne0,
\]

where `G` is the explicit quartic remainder. Thus `U_a` is a unit in the
localization and `y-a` belongs to `(Q,w)`. The proof concludes

\[
\mathfrak m_{A_{p_a}}=(Q,w),
\qquad Q\text{ regular on }A_{p_a},
\qquad w\text{ regular on }A_{p_a}/(Q).
\]

The localized Rees presentation is instantiated with these proved facts.
The local-ring theorem takes only a field of characteristic zero and the
equation selecting the point; it does not take transversality, regularity,
Jacobian invertibility or a Rees-kernel formula as hypotheses.

Over an algebraically closed field of characteristic zero, `BasepointCensus`
proves degree eight and separability. `BasepointProducer` constructs an
equivalence between the roots and the **normalized solution set of the
repository's homogeneous equations**, and proves its cardinality is eight.
Both directions of this equivalence are checked. The source equations also
produce the local parameter theorem for every homogeneous basepoint tuple.

These results are imported by the existing `PrymFixedModelRealization`
entry point. No final Hodge splitting, Cartier comparison, height inequality,
or global stable-family conclusion was introduced as a new structure field.

## Precise remaining bridges

| Obligation | Available result | Still unconstructed |
| --- | --- | --- |
| Global pencil over `P^1_Q` | Actual surface rings, local parameter pairs, Rees incidence presentation, existing algebraic finite/infinity overlap | Graded Rees/weighted quotient realization as schemes; identification of its standard affine opens with these rings; projective-base gluing and the global morphism |
| Stable genus-three family | Existing exact critical-point, critical-value, branch and Hessian certificates | Scheme-level flatness, properness of this specific morphism, geometric connectedness/genus and identification of the 26 critical values with transverse single nonseparating nodal fibers |
| Relative dualizing line | Existing relative LCI/conormal/adjunction infrastructure | Relative adjunction instantiated on this vertex-avoiding weighted family, including singular nodal fibers |
| `pi_*omega` and `pi_*omega^2` | Proved coordinate-piece bases, multiplication matrices and residue-transition consumers | Actual `H^0`/graded-piece comparison, higher-cohomology/base-change instances, connected proper-family scalar identification, and descent to the claimed vector-bundle splittings |
| Boundary and Petri Cartier pairs | Degree-26 polynomial, local polynomial certificates, Petri coordinates `s` and `1` under the existing sheaf comparisons | Identification with the **actual** stable-boundary and Petri sections, multiplicities and global line/section isomorphisms |
| Arithmetic consumers | Existing `PrymAllRational` and fixed-pencil conditional deductions | Geometric producers for their line/section comparisons; integral models, Hodge/Quillen metrics, Noether/DRR and arithmetic comparison remain for M13 |

In the pinned mathlib, general `Proj` and properness of `Proj.toSpecZero`
are available (`AlgebraicGeometry/ProjectiveSpectrum/Proper.lean`). This is
not a missing general properness theorem. The concrete missing adapter is
the weighted homogeneous quotient/graded Rees scheme with its affine chart
identifications and gluing. Searches of the pinned graded-algebra and project
sources did not locate an existing quotient-grading or relative blow-up
producer that instantiates this family. The existing ring overlaps alone
do not identify sheaves on a global scheme.

Constructing this adapter, or replacing it with a fully checked finite-chart
scheme gluing, requires additional geometric implementation. It has not been
replaced by an assumed `StableFamily` or by preassigned direct-image splittings.
Similarly, the general relative adjunction and base-change foundations remain
uninstantiated here; citing them is not recorded as a Lean proof of their
source-specific instances.

## Standard mathematical references and formal boundary

The interpretation of the proved Rees algebra as blow-up charts is standard
commutative algebra; see [Stacks, blow-up algebras](https://stacks.math.columbia.edu/tag/052P).
The distinction between a regular sequence and its proper quotient is described
in [Stacks, regular sequences](https://stacks.math.columbia.edu/tag/0AUH).
The local parameter interpretation is part of
[Stacks, regular local rings](https://stacks.math.columbia.edu/tag/00NN).
These references explain the geometry; no external theorem has been inserted
as a Lean axiom. The formal conclusion is the displayed regular pair plus
maximal-ideal equality in the actual localizations. A scheme-level weighted
chart/stalk identification and any separate Krull-dimension API remain distinct
from this explicit local-ring statement.

In particular this iteration does not establish the four requested global
isomorphisms, the arithmetic identity `9W-2D=38H+O(1)`, an unconditional
`W <= (7/3)D+O(1)`, or a uniform inequality for all genus-three curves.
The former basepoint regularity premise has been discharged; the remaining
geometric and arithmetic premises listed above have not.

### Remaining named inputs in the current consumers

The new `frozen_basepoint_parameters` producer needs only `[Field K]`,
`[CharZero K]`, the three frozen basepoint equations and a nonzero homogeneous
tuple. Counting geometric points additionally uses `[IsAlgClosed K]`.
There is no basepoint transversality or regularity input in this theorem.

For the requested global realization, the existing consumers still require:

1. `FiniteKoszulAdjunctionInput` and `InfinityKoszulAdjunctionInput`: identify
   the actual relative dualizing line, its linear and quadratic sections with
   the proved coordinate pieces, and prove multiplication naturality.
2. `ResidueOverlapInput`: prove linear and quadratic residue naturality for
   the **same** actual family on the finite/infinity intersection. The current
   formulas derive transitions from these diagrams but do not construct them.
3. Actual relative cohomology/base-change and descent, including the
   connected-proper-family scalar identification, to turn these local section
   comparisons into vector bundles on the base.
4. Actual Cartier line/section comparisons for the stable boundary and Petri
   section. `NormalCartierAtlas` and `FixedCartierComparisons` in the arithmetic
   comparison route still need their geometric instances.
5. For the later arithmetic step: the proper stable-moduli cover and family,
   `FullGenericFibreInput`, finite relative normalization, compatible
   `NumberFieldSectionLift`/`RationalNumberFieldSectionLift` data and universal
   boundary trait laws, followed by the Hodge/Quillen metric and arithmetic
   Noether comparisons documented in `Audit.lean`.

In particular the four intended global comparisons remain precise targets:

\[
\pi_*\omega\simeq\mathcal O(1)^{\oplus3},\qquad
\pi_*\omega^2\simeq\mathcal O(2)^{\oplus5}\oplus\mathcal O(3),
\]
\[
(\mathcal O(\Delta),s_\Delta)\simeq(\mathcal O(26),P_h),\qquad
(\mathcal P_{\rm Petri},s_{\rm Petri})\simeq(\mathcal O(1),u).
\]

They have not been added as fields of a new purported realization.

## Verification

`BasepointAudit.lean` audits every public, private and generated declaration
owned by the five implementation modules, checks ordinary kernel receipts,
and traverses all transitive axiom dependencies. Build and source-snapshot
receipts for this iteration are recorded separately in `M12_VERIFICATION.json`.
The older `CHECKS.json` remains a historical receipt for its earlier sources.

With the pinned Lean 4.28.0 toolchain, the proof checks are reproducible with:

```sh
lake build RequestProject.Parshin.PrymFixedModelRealization.BasepointAudit \
  RequestProject.Parshin.PrymFixedModelRealization.Audit
python3 scripts/check_source.py
lake --no-cache build
```

This run used the existing local two-process concurrency wrapper and the
official compiler; the receipt records that execution chain and the exact
full-build command. `--no-cache` disables Lake's build-cache service; valid
local build artifacts are still reused. It is not a clean rebuild claim.

Final checks: the exhaustive audit passed 125 declarations across
5 implementation modules, with only `propext`, `Classical.choice` and
`Quot.sound`. The frozen shared full Lake build passed 9,602 jobs. The source
scan passed 1,576 project Lean files. Project proof and Lake
configuration hashes, and the compiler execution chain, stayed unchanged during
the source guard and full build. These checks certify the local-ring results;
they do not close the remaining geometric bridges listed above.

Publication preparation: after the upstream covariance commits were merged,
the separate frozen shared integration build passed 9,606 jobs and scanned
1,580 Lean sources. Its 1,583 proof/config hashes were independently checked
against the working tree; all eight M12-owned source hashes match the original
125-declaration audit. `M12_INTEGRATION_VERIFICATION.json` preserves that
separate receipt. The original 9,602-job receipt remains unchanged. No new
M12 theorem or geometric realization is claimed by this integration check.
