# Active-branch hostile audit response — 28 October 2026

Scope: both user-supplied audits; IUT and Muse are excluded by explicit user instruction.
This response is a source-fidelity triage and revised acceptance ledger, not a claim
that the reported mathematical gaps have all been proved away.

## Findings and concrete acceptance gates

| Finding | Source evidence / disposition | Required closure and owner |
| --- | --- | --- |
| S4 H0/H1 versus actual derived RΓ | Deligne agent confirms the existing original model carries a Čech quasi-isomorphism, so it is stronger than unrelated H0/H1 identifications. All-degree vanishing and the actual derived global-sections identification have not been verified. | Deligne agent: original-curve cohomological amplitude and derived comparison, with naturality; H² on individual affine/two-open pieces alone is insufficient. |
| Virtual objects on disconnected bases | Confirmed: `FPModN` uses a single constant rank. | Deligne agent: correct claimed scope to the constant-rank exact category; connected arithmetic base may use this only after its hypotheses are matched. Do not claim all vector bundles on arbitrary disconnected bases. |
| Generic `pairDet` is a four-object cross-effect | Confirmed. Arbitrary `O L M LM` is not intrinsically the pairing of two given line bundles. | Deligne agent: original unit and tensor-product identifications, restrictions and canonical determinant comparisons must be attached before a geometric pairing claim. |
| Model/presentation independence versus geometric descent | Confirmed distinction. Fixed-overlap presentation independence and fixed-CBun remodeling do not prove frame/cover independence. | Deligne agent: nonconstant frame-change square, cover refinement/change square, base-change square, all on the same original objects and normalized maps. |
| §9.7–9.8 does not prove Mumford | Confirmed by the primary Deligne text; the independent constant-12 map remains OPEN. | Deligne agent: `MUM-global` precedes consumption of Theorem 9.9. Never derive this prerequisite from 9.9 itself. |
| Smooth 9.9 versus singular arithmetic fibres | Valid theorem-scope distinction. Completing smooth 9.9 does not extend integral lattices or prove discriminant orders. | Keep integral comparisons required for the full paper/Jorgenson glue open and owned. The extra standalone arithmetic DRR endpoint was explicitly removed by the user; this audit does not restore it. |
| Modeled/rescaled Quillen norms and arbitrary-map norm defects | Valid conditional algebra is not the actual Quillen/Bott–Chern theorem or a canonical map. | Root analytic lane: actual determinant line, actual spectral norm and same canonical Deligne map, with scalar normalization. Do not count `ActualLineNormDefect` or rescaling identities as this endpoint. |
| Fixed Fay data and symplectic marking | Confirmed in `FayFixedBPeriodData`: closed B cycles plus one coupling identity, with no intersection pairing. `FayActualOneNodePeriods` proves integral-matrix block asymptotics from these inputs; it does not prove a marked Riemann period matrix. | Root D1b: construct original A/B homology marking, intersection matrix and genus; derive symmetry/positive imaginary part through the actual Riemann bilinear relations, and compatible characteristic. The all-small-parameter statement also remains open. |
| Infinite cylinder versus compact surface spectrum | Valid boundary; not an invalid cylinder theorem. The actual model uses radial L²(R), not compact resolvent or ordinary trace class. | Root D3–D4: model kernels, finite-neck/exterior matching, actual compact-surface heat operator, trace-class relative difference and uniform trace estimates. No ordinary cylinder trace is substituted for the compact determinant. |
| Grafted metric versus uniformizing hyperbolic metric | The objects differ. However, requiring global uniformization for our selected Thms 3.11–3.12 route is contradicted by the paper: these theorems permit metrics hyperbolic near nodes. | Root D1/D4/D5: verify the exact §2 family definition, including fixed exterior/C∞ compatibility, limit and condition (2.4); then gluing/relative theory for those actual metrics. Any future consumer about a uniformizing metric requires a separate comparison theorem. |
| Complex-fibre omegaAdj–Kähler isomorphism versus integral duality | Confirmed boundary from `OmegaAdjKaehler/GlobalIso`: its codomain is on the complex fibre only. | Deligne/Faltings: actual integral trace/derived duality/torsion where required. Root uses the complex isomorphism only for its stated analytic comparison, never as an integral-duality or isometry theorem. |
| Active Faltings Jacobian | Older nonvanishing criticism is obsolete: published `a1b22eb94` proves the actual rational Jacobian nonzero; `fedd8f88c` supplies original residue H0/determinant data. | Faltings agent: same original coefficient/J image equals trace-dual lattice; finite determinant norm; actual archimedean residue pairing. None is closed merely by Jacobian nonvanishing. |
| Chosen-chart residue metric | Still open for an intrinsic endpoint. Classical.choice alone proves no chart independence. | Faltings agent: explicit coordinate/coefficient/Green covariance and same determinant-map norm comparison; until then statements must retain their chosen chart/metric data. |

## Primary Jorgenson text: why the metric/model route is legitimate

Inspected the actual local paper, *Degenerating hyperbolic Riemann surfaces and an
evaluation of the constant in Deligne’s arithmetic Riemann–Roch theorem*, 30 May
2019; SHA-256 `4d5994f70df575f0b87a0a04cc2d96c7d07e45d84e04a669f755dff925c9c9b4`.

- §2, printed p.12, defines the allowed family by hyperbolicity near nodes, a fixed
  exterior, smooth convergence, and the additional volume bound (2.4).
- Thms 3.11–3.12, printed pp.19–20, use this class of metrics; corresponding node
  neighborhoods must match, and 3.12 also requires the stated spin H0 vanishing.
- §4, printed p.22, explicitly introduces the infinite model cylinder
  `A_ℓ ≅ h/Γ_ℓ`, equations (4.2)–(4.3), before the modified parametrix.

Therefore `graftedCoreLength_lemma_3_6` is accepted only for the constructed grafted
metric. It is not relabeled as Wolpert’s uniformizing-metric theorem. Its exact
length computation also does not prove the whole §2 metric-family definition.
The cylinder operator is accepted only as the model needed for the parametrix.
No compact-surface determinant endpoint follows from its self-adjointness alone.

## Changed execution and acceptance policy

1. Preserve every proved statement at its actual source type. Fresh compilation,
   ordinary-axiom reports and unchanged hashes establish kernel/source integrity,
   not correspondence with the printed theorem by themselves.
2. A final-theorem milestone additionally records the original geometric carrier,
   canonical map, exact paper hypotheses, their concrete producers, and the metric,
   normalization, naturality and integral data used by its actual downstream consumer.
3. D1b remains OPEN. No unmarked cycle-integral matrix is accepted as a geometric
   Riemann period matrix in a final theta/spin-characteristic integration.
4. D3–D6 remain OPEN. After the pending physical adjoint/energy and descended square
   check, cylinder algebra is not an open-ended substitute for actual heat-kernel
   PDE/initial-value estimates, finite-neck matching and the compact relative trace.
5. Full Deligne paper and arithmetic-surface Faltings–Riemann–Roch remain mandatory;
   no generic or standalone bad-reduction DRR expansion is added by this response.

Companion responses are maintained in the Deligne and Faltings publication
checkouts. Their unresolved gates are dependencies, not completed theorems.
