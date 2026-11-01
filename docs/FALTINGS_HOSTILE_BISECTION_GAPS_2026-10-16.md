# Faltings hostile backward-bisection gap ledger — 2026-10-16

## Branch-transfer note

This memo transfers a source-level hostile audit of [`muse-branch` at `0896948a176f`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/0896948a176f85eb1eaad41213b9b25ca93dccf8),
cross-checked against [`codex/faltings-branch` at `52ea8aaab812`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/52ea8aaab812ec4c5eb456ea3da058504e61c852).
It is **not** a claim that every leaf remains open in the target branch. The branch's
[active bisection ledger](FALTINGS_ACTIVE_BISECTION_AND_GAP_LIST_2026-10-12.md)
records narrower original-surface results, particularly recent checked full-fibre Euler
and local ideal/kernel proofs, that must be reconciled with T10 before reuse.

**First priority:** correct Theorem 2's source-inverted inequality and related
Green/determinant formulas (C01–C03), then construct the actual Faltings
unit-ball volume (T04). Preserve independently checked lemmas; do not
declare either Faltings paper complete from conditional endpoint builds.

---


**Verdict: NOT COMPLETE. Source-level audit only; no independent Lean build or complete kernel audit.**

- **Muse snapshot:** [0896948a176f](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/0896948a176f85eb1eaad41213b9b25ca93dccf8); comparison with `main` at this snapshot: 29 ahead, 0 behind.
- **Independent Faltings branch snapshot:** [52ea8aaab812](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/52ea8aaab812ec4c5eb456ea3da058504e61c852); check its own [active gap ledger](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/52ea8aaab812ec4c5eb456ea3da058504e61c852/docs/FALTINGS_ACTIVE_BISECTION_AND_GAP_LIST_2026-10-12.md) before reimplementing original-component / full-fibre geometry.
- **Primary source:** G. Faltings, *Calculus on arithmetic surfaces*, Ann. of Math. 119 (1984), pp. 387–424, especially **pp. 398–400 and 406–407**, https://annals.math.princeton.edu/1984/119-2/p04. The source was checked directly against the scanned original. The later degeneration paper (2021) is a separate theorem family.
- **Legend:** INVALID = statement/model does not match source or intended geometry; OPEN = missing original construction; CONDITIONAL = correct deduction from undischarged named hypotheses; PARTIAL = nontrivial independent mathematics exists, but target comparison remains unproved.
- **Count:** **4 immediate source/model defects** (C01–C04) plus **31 tracked leaf entries** (T01–T31) grouped into eight mathematical tracks. Entries share dependencies and **are not** 31 independent projects. This is a gap *lower bound* from the inspected endpoint signatures, not a claim that all sublemmas have been enumerated.

## Method: reverse dependency bisection

At each endpoint, split **(a)** an actual, source-identified object from **(b)** a conditional formal consequence. Follow (a) backwards through constructors and theorem parameters to the *first* unbuilt object/hypothesis. A theorem with an assumption equal to the target assertion is *not* closed. A successful compilation of such a theorem proves the implication only. No source should be marked COMPLETE until the constructed original-geometry instance is supplied to the endpoint, the source theorem matches the printed theorem, and `#print axioms` is collected for that endpoint.

## 0. Critical source/model defects: fix before further theorem-2 iteration

| ID | State | Exact defect | Immediate repair |
|---|---|---|---|
| **C01** | **INVALID** | Faltings 1984 **Theorem 2, p. 398 is a lower bound**: `Vol(unit ball) >= exp(-epsilon*d^2)` for sufficiently large `d`. [VolumeBound.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Calculus/VolumeBound.lean), [Theorem2VolumeEstimate.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Theorem2VolumeEstimate.lean), and the 2026-10-16 edit to [Section3VolumeReverse.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Calculus/Section3VolumeReverse.lean) instead assert the **opposite upper bound**. The earlier reverse lower-bound direction was faithful to the primary source. | Restore source-faithful lower bound, update all dependent descriptions; do not count the recent sign flip as progress. |
| **C02** | **INVALID** | Faltings p.399 bounds `sup prod_{j<k} G(Pj,Pk) <= exp(+epsilon*r^2)`, not the negative exponential in `GreenProductEstimate.supBound`. The proof uses `1/V` and its determinant Green integral, while `DeterminantIdentity.identity` now relates **V directly** to an arbitrary real `greenIntegral`. `theorem2_of_green_estimate` separately assumes `hvol`, the key estimated comparison; it does not derive this from `green.supBound` or `det.identity`. | Reconstruct the reciprocal determinant-volume equation with exact `pi^r`, `r!`, Green factors and the positive lower bound for the residual `v(P)`. Derive the bound from it, not an assumed `hvol`. |
| **C03** | **INVALID for a genuine compactly supported mollifier** | [Theorem2VolumeEstimate.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Theorem2VolumeEstimate.lean) uses both `MollifierData.pos : forall P Q, 0 < K P Q` and `support : dist P Q >= 1/n -> K P Q = 0`. On any curve with a pair outside the small neighborhood these imply `0 < 0`. Faltings pp.399–400 requires **nonnegativity** `K >= 0`, not global strict positivity. It also supplies an arbitrary function `integral`, not an actual integration operator. | Use `0 <= K` plus localized positivity as needed; construct the true measure/integral; prove support, normalization and `O(n^2)` bound. |
| **C04** | **UNRESOLVED DOMAIN MISMATCH** | [DivisorZetaToTheorem8.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Calculus/DivisorZetaToTheorem8.lean) defines the series index as **raw** `{D // Eff D && deg D=d && D != 0}`. Faltings's series requires quotient/representatives **modulo vertical (-2)-components**; assigning them the same class later does not quotient the source index. Also [ZetaFunctions_Defs.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Calculus/ZetaFunctions_Defs.lean) assumes `pair_pos` for *every* nonzero effective `D`, incompatible with nonzero effective exceptional components perpendicular to `L` unless `Eff` silently excludes them. | Define the admissible divisor quotient or a canonical representative type, with proved summation equivalence and positivity on that **quotiented** domain. |

**Important:** p.406–407 uses the *lower* volume estimate in its Minkowski/RR argument. The source-fidelity reversal infects downstream claims of RR effectivity and Theorem 5 even if all Lean proofs compile.

## Track 1. Theorem 1: determinant of cohomology / canonical metrics — 3 entries

- **T01 OPEN (first leaf):** Construct the actual Faltings determinant-line metric on original complex-fibre `det RΓ(X,L)`, rather than assuming `FaltingsTheorem1.sys : DetSystem`. The 'complete' version [DetCohomologyGeometric.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Calculus/DetCohomologyGeometric.lean) is a **structure taking** `FaltingsTheorem1`, `CanonicalGreenData`, `ResidueNormData`, and `DetLineComparison` as fields, not a constructor of these from the original curve.
- **T02 OPEN:** Identify the analytical Green solution's area form with Faltings's canonical Bergman probability measure; obtain the intrinsic residual/cotangent fibre norm and smooth chart gluing, rather than choosing `CanonicalGreenData.mean` and `ResidueNormData` by fiat. Reuse upstream original Green/Cartier point modules from `codex/faltings-branch`.
- **T03 OPEN:** Prove the *original* exact point-insertion determinant isometries, commuting squares/order-independence, and Abel–Jacobi/theta descent against the actual original determinant complex, not scalar framed recurrences or `DetLineComparison.comparison` as a field. See independent [Theorem1OriginalGreenFrameInsertion.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/52ea8aaab812ec4c5eb456ea3da058504e61c852/RequestProject/Faltings/Calculus/Theorem1OriginalGreenFrameInsertion.lean).

## Track 2. Theorem 2: canonical unit-ball volume — 4 entries

- **T04 OPEN (highest-priority first leaf):** Define `V(L)` as the **measured L² unit ball in the actual finite-dimensional complex vector space** `H^0(X,L)`, with volume form induced by the Faltings metric on `det H^0` (when `H^1=0`) and canonical Arakelov measure. Prove measurability, positivity, finiteness, and normalization. Currently `DeterminantIdentity.volume : Real`, `VolumeBound.FaltingsTheorem2.ballVol : MetrizedBundle Div -> Real`, and `Section3VolumeReverse.volume : Nat -> Real` are **uninterpreted inputs**. Genuine Haar ball-packing in [DivisorZetaHaarBallPacking.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/52ea8aaab812ec4c5eb456ea3da058504e61c852/RequestProject/Faltings/Calculus/DivisorZetaHaarBallPacking.lean) is an **unrelated finite-dimensional counting lemma**, not this `V(L)`.
- **T05 OPEN:** Derive Faltings pp.398–399 *reciprocal-volume* identity from the actual determinant point-insertion isometries and the `r!` orthonormality/Andreief integral, with exact factors and uniform positive `v(P)` lower bound. Current `greenIntegral : Real` has no analytic realization.
- **T06 OPEN:** Construct/normalize mollifiers and prove the spectral Green positive-exponent `sup prod G <= exp(epsilon*r^2)`, including the logarithmic singularity convolution argument on pp.399–400; `SmoothingEstimate.estimate` is an **assumption** and is not even connected to the present `GreenProductEstimate`.
- **T07 OPEN:** Establish the actual **uniformity in all L of degree d**, the high-degree `H^1=0` reduction, and the correct `for all epsilon > 0, exists d0` final lower bound. An epsilon-N lemma for an arbitrary `volume : Nat -> Real` is not this endpoint.

## Track 3. Theorem 3: arithmetic Riemann–Roch — 4 entries

- **T08 OPEN (partial formal closure):** [ArithmeticRiemannRoch_Reachability.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Calculus/ArithmeticRiemannRoch_Reachability.lean) correctly removes the unqualified `hreach` field for a **formal divisor group**; it still takes `RRReachabilityInputs` (`sectData`, `compData`, `infData`), and uses an arbitrary finite-prime predicate `IsHoriz`. Attach the formal group and moves to the genuine original surface, including generic-fibre/base-change invariance.
- **T09 OPEN:** Original horizontal section insertion `chi_pullback`, residue/Green factor, section adjunction and actual Euler characteristic comparison. [GeometricInsertionIdentities.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Calculus/GeometricInsertionIdentities.lean) proves an LES finite-vector-space calculation but `SectionInsertionRealization` still stores `ipair_eq`, `chi_increment`, `geometric_adjunction` as inputs.
- **T10 OPEN with cross-branch candidates:** Vertical component's original geometric restriction/cycle-length/residue-degree, component RR, **singular adjunction**, and finite `H^0/H^1`. Muse [ResidueFieldScalars.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Calculus/ResidueFieldScalars.lean) still takes `FibreH01FinitenessHyp`. The other Faltings branch (snapshot 52ea8aaab812) has checked full-fibre Euler/cancellation and individual-component finite-H0/H1 developments; these are **not yet the exact original-component realization required here**. Reuse first; don't rebuild.
- **T11 OPEN:** Actual archimedean real-coefficient scaling and principal/product-formula invariance of the same `chi`, `pair`, and original metric throughout the three moves; some formal move algebra is proved, its source data is not constructed.

## Track 4. Theorem 4: Hodge index / theta height — 3 entries

- **T12 OPEN:** Identify [JacobianReal.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/JacobianReal.lean)'s abstract divisor-class `Pic0` with the genuine Jacobian's `K`-points and their Mordell–Weil/height data; `CurveDivisorData` itself assumes valuations, finite supports and sum-zero.
- **T13 OPEN:** Actual theta **line bundle on the Jacobian**, quasi-periodicity/descent, principal polarization, `det(Rp_*(...)) ≅ O(-Theta)`, and `hThetaDegree`. [ThetaDivisorReal.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/ThetaDivisorReal.lean) constructs a Gaussian bound and a zero locus on **C^g**, but `riemannTheta` takes `Summable` as input and the torus/theta degree is narrative, not proved. [NeronTateReal.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/NeronTateReal.lean) genuinely proves Tate's limit/quadraticity from `WeilHeightData`; it explicitly takes the remaining theta degree comparison.
- **T14 OPEN:** The newer [HodgeIndex_ThmDE.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Calculus/HodgeIndex_ThmDE.lean) improves on the old arithmetic tautology: it proves a **conditional intrinsic negative-index statement**. `Thm4dHyp` still includes actual MW negative-definite subspace, the 'extraNeg' line, positive direction and ambient dimension. Realize these for the original Arakelov intersection space.

## Track 5. Theorem 5: canonical positivity — 3 entries

- **T15 BLOCKED BY T04–T07:** Derive the genuine RR/Minkowski *effectivity* corollary from Faltings's **lower** unit-ball volume bound, rather than assuming `hRREff`.
- **T16 OPEN:** Original effective divisor decomposition after field extension and vertical component adjunction/nonnegativity, to discharge `EffectiveDecomp`, `hEffBound` and `SectionData5`.
- **T17 OPEN:** Strict positivity currently depends on `hBig` in [Theorem5Positivity.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Theorem5Positivity.lean); construct the necessary **arithmetic** bigness/degree lower bound from the actual surface. Relative ampleness alone is not an instantiated numerical theorem here.

## Track 6. Theorems 6–7 (1984): Noether / genus one — 4 entries

- **T18 OPEN:** Construct the **same global geometric Mumford section** on the actual integral surface and compute its exact original boundary orders, not merely an abstract `WeierstrassNoetherInput.hOrders`. [NoetherModuliRealization.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/NoetherModuliRealization.lean) derives an integral lattice identity *from* supplied section orders; it does not build the global original family.
- **T19 OPEN:** `ArchimedeanMumfordIsometry.isometry` is a named input. Prove the archimedean determinant/Deligne/Quillen/Faltings metric comparison with actual constants, not assume the desired isometry.
- **T20 OPEN:** `NoetherDegreeIdentifications.hLambda/hKappa/hBoundary` are named original-geometric identifications. Prove them for the *same* metrized lines and original `chi(O)`, `(omega,omega)`, `delta` without circularly assuming the final numerical formula.
- **T21 OPEN:** Genus-one geometric identification of discriminant/Hodge line, original n-gon fibres, volume/delta normalizations, and the exact p.419 specialization. Local Weierstrass weight-12 algebra by itself is not the global arithmetic elliptic theorem.

## Track 7. Theorems 8–9: original divisor zeta — 6 entries

- **T22 OPEN / C04:** Construct the actual positive divisor index **modulo (-2)-curves** with the correct positivity convention and establish the summation's invariance under the quotient.
- **T23 OPEN:** Build `DivisorOrbitCorrespondence.reindex` on original arithmetic divisors and actual nonzero section orbits modulo global units. [DivisorZetaOrbitConvergence.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Calculus/DivisorZetaOrbitConvergence.lean) assumes the equivalence, `weight_eq`, `orbitSummable` and `classSumSummable` as structure fields; from them, sigma-reindexing is correctly proved.
- **T24 OPEN:** Establish `ClassMellinData.hMellin` and `hTailReg` for the **same original Green-weighted, unit-reduced non-diagonal H0 lattices**, not simply a model Epstein series. Its downstream positive pole theorem is legitimately conditional.
- **T25 OPEN:** Discharge actual class-lattice Hodge/Jensen coercivity, dyadic shell counts, class-independent packing, and global Tannery `hEnvelope`/`hUniform` **for the original divisor classes**. Existing abstract packing/Tannery mechanics should be reused.
- **T26 OPEN:** Build the source `h0dim` and prove abscissa `hs0_eq` / large-degree RR specialization from the actual `H0` dimension and the correct quotient; currently [DivisorZetaOrbitConvergence.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Calculus/DivisorZetaOrbitConvergence.lean) requires these in `theorem8_of_orbitData`.
- **T27 OPEN:** Original covering/projective geometry: induced subseries, larger-domain convergence, domination, correct covering degrees and genus comparison. `CoveringZetaData` assumes these and proves only the final density/numerical consequences.

## Track 8. Faltings 2021 degeneration — 4 entries

- **T28 OPEN (with graph partials):** Construct the graph Green/period input from the actual degenerating complex family. [GraphGreen.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Degenerating/GraphGreen.lean) takes `GraphGreenData`; finite combinatorial Poisson producers elsewhere are reusable but not the whole analytic geometric identification.
- **T29 OPEN:** Prove `Theorem7Data.bound`: the uniform asymptotic `abs(delta(C_s) - thm7RHS(s)) <= C` for the original family, not an arbitrary `deltaOf`.
- **T30 OPEN:** Prove `LogLogDominated` from the *actual* degenerating period matrix/determinant, preserving the `-6 log|det Y|` term. [DefectBridge.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/0896948a176f85eb1eaad41213b9b25ca93dccf8/RequestProject/Faltings/Degenerating/DefectBridge.lean) only provides conditional rearrangements.
- **T31 OPEN:** Identify the actual 2021 Faltings delta with the DRR/Deligne/Faltings metric-defect ledger, including the normalization constant. `FiberDeltaBridge` follows from an unproved fibrewise `rel_F` identification; the exact global Faltings correction remains open.

## Actual closures since the previous audit (do NOT regress)

1. **Reachability:** the abstract `hreach` obstruction is discharged on formal Arakelov divisors *provided* per-prime geometric move data.
2. **Hodge 4d:** negative-index reasoning is now real, rather than only a rewrite of a defined number; its original geometric input is conditional.
3. **Neron–Tate:** Tate's limit, quadraticity and nonnegativity are proved **from** a named Weil-height package; identification with the original theta height remains.
4. **Noether:** the lattice identity is derived from Weierstrass section-order input using Mumford machinery; archimedean isometry and degree identifications are still arguments.
5. **Zeta:** sigma reindexing/complex summability/pole assembly are proved from named orbit, Mellin, uniformity and abscissa inputs. Do not misstate this as an unconditional series theorem.
6. **2021:** fibre-delta and loglog bookkeeping conditional reductions are improved; Theorem 7's uniform asymptotic remains assumed.
7. **Other Faltings branch:** original finite local algebra lengths, weighted full-fibre Euler, common-frame positive cancellation, native ideal/kernel agreement have checked **restricted** endpoints; inspect the dated [2026-10-16 ledger](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/52ea8aaab812ec4c5eb456ea3da058504e61c852/docs/FALTINGS_ACTIVE_BISECTION_AND_GAP_LIST_2026-10-12.md) for newest accepted receipts before merging or repeating.

## Strict acceptance gate

- Define the **original** objects (not arbitrary functions of reals) and instantiate all theorem-parameter structures **with proved geometric constructors**.
- For Theorem 2, first restore `V >= exp(-epsilon*d^2)`, nonnegative mollifier, correct reciprocal Green integral and positive-exponent supremum; separately prove **actual volume is defined**.
- For zeta, construct the actual quotient and prevent duplication of exceptional components.
- Trace all claimed final theorem constants and hypotheses against the **printed source statements** before work on proof tactics.
- Add dedicated `#print axioms` receipts for **the new terminal theorems**; current `RequestProject/Faltings/Audit.lean` largely lists earlier graph/Green assertions. The focused workflow excludes `muse-branch` from its push triggers, and no Actions runs were found for this head. A contributor-reported build is not independently verified by this audit.
- No theorem/paper should be labelled COMPLETE until every source-geometric input is discharged **for the original object** and a current-endpoint Lean/kernel receipt passes. Track focused local build success and mathematical source closure separately.
