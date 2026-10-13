## 2026-10-13 iteration 2: source-level unconditional original local S6 norm atlas equality

**Read the full source map and updated reverse gap table:** [MUMFORD_REVERSE_BISECTION_ITERATION2_2026-10-13.md](MUMFORD_REVERSE_BISECTION_ITERATION2_2026-10-13.md).

This iteration authored a concrete theorem-backward chain on **the literal original S6 Q2/Q1 and P/B determinant fractional-ideal tensor lines**:

1. `OriginalS6CanonicalTensorFraction`: whole `R`-linear tensor-dual evaluation `I ⊗ Dual(J) → K`, with generator-independence proved from genuine principal-span membership.
2. `OriginalS6ActualTensorFractionAtlas`: construct both original S6 source and target K-evaluations and prove full Rv-linear atlas independence of those evaluation maps (not merely scalar equality).
3. `OriginalS6PositiveNormWholeKCoordinate`: a real normalized-generator identity for an integral positive norm determines its **whole-map** K-coordinate ratio; this reuses the native cyclic tensor-dual generator theorem.
4. `OriginalS6ActualPositiveFrameNormalization`: attach original G1.8 **actual geometric finite-flat norm** to the genuine fixed original Q2, Q1 and Cartier-B ideal frames via the existing original principal-map conjugacy.
5. `OriginalS6ActualPositiveNormKCoordinate`: derive `ev_target(Norm_v,a z)=rho_v(a)*ev_source(z)` for **all** original source tensors, with `rho_v=deltaP²/(deltaT deltaB)` in fixed original S6 K-reference coordinates.
6. `OriginalS6ActualPositiveNormAtlasIndependence`: prove target evaluation injectivity from the true principal ideal frame and fraction-field injection; combine actual map-level K-coordinate, H13 `rho_v(a)=rho_v(b)` and evaluation atlas independence to author `originalS6HeightOnePositiveNorm_allAtlases`. **No `hSource`/`hTarget` premises.**

**STATUS: all six modules remain SOURCE candidates, not kernel verified.** Static source inspections found balanced raw delimiters and no explicit `sorry`, `admit` or new `axiom` declaration. No Lean/Lake/CI/Axiom-audit executed; the previous branch's historical uncompiled H11–H13 dependencies still need checking. This is not a proof certification.

**NEXT BISECTION:** the now narrower G1.10 obligation is **cross-prime** original generic-norm coherence: the local K-ratio `rho_v` has only been shown independent of omega *atlas at fixed v*, not independent of height-one prime `v`. Construct the single original generic K-linear finite-flat norm, identify each localized restriction with it, and glue a global original O_K-line isomorphism. Then G1.11 actual intrinsic Deligne pairing/divisor-choice independence, intrinsic lci cotangent determinant and embedding independence, one canonical Mumford-13 section and vertical orders, and original GAGA/Quillen/Noether comparison remain open.

---

# Mumford reverse-bisection gap register — 2026-10-13

**Repository:** `ChangweiZhou/arithmetic-cohomology`. **Only work branch:** `codex/mumford-branch`.
**Audit baseline:** `6c6558f8db5a07193694d6d87f5d7a553a871f32`. No changes to main or the separate DRR branch.

## Certification vocabulary

- **CHECKED** = a narrow producer or audit was actually accepted by Lean in a prior run, as specifically recorded in its own report.
- **SOURCE** = Lean theorem text exists but was never compiled, so its elaboration and proof are **not verified**.
- **OPEN** = a required original-geometric or map-level theorem has no unconditional proof producer.
- Existing algebraic consumers with an `hOrders`, `hMetric`, `hSource`, or `hTarget` premise are **conditional** even if compiled. These hypotheses must not be used to re-label the geometric producer as proved.
- There is no Lean/Lake executable in the available workspace for this takeover. GitHub accepted the new source files, **not** their kernel proofs. No CI/Actions was run.

## Reverse dependency bisection: 5 -> 4 -> 3 -> 2 -> 1

| Reverse gate | Real theorem dependency | Reusable original source | Status at takeover |
|---|---|---|---|
| **5. Analytic DRR/Noether** | SAME canonical Mumford isomorphism must be Quillen–Deligne isometric at each infinite embedding, including the exact Green/singular normalization | `DRR/Noether/MumfordSectionBridge.lean` proves degree ledger *with infinite-place defects* and specializes to an equality **under hMetric** | **OPEN**, not an arithmetic-degree theorem from original geometry |
| **4. Exact GAGA/Serre** | original global dualizing carrier; H0 algebraization; actual algebraic Serre residue trace = oriented analytic integral including sign and `2i`; H1 bijection; determinant and harmonic/Quillen norm transport | `Archimedean/GagaActualSerreFunctional`, `GagaLiteralSerreTrace`, `GagaSerreTranspose`, `GagaDeterminantTransport`, complex-fibre harmonic/heat source | **PARTIAL**; the same-map comparison is open |
| **3. Canonical Mumford section** | geometric generic `mu_K` on the original determinant/Deligne lines, correct exponent-12/13 convention and canonical scalar, orders of **that section** equal actual nodal/conductor `delta_v` | `Mumford/CriticalPathLocalGlobal.lean`, `CriticalPathScalarRigidity.lean`, node defect calculations, original S4/S6 models | **OPEN**; integral descent is conditional on the orders |
| **2. Intrinsic global norm/Deligne** | globalize local finite-flat Cartier norm on original Q2/Q1 to P/B; identify with geometric norm/Deligne pairing; prove Cartier divisor presentation and choice independence | `Mumford/OriginalS6HeightOneActualNormConjugacy.lean`, `OriginalS6HeightOneFixedIdealAtlasDescent.lean` | **PARTIAL/SOURCE**, local-to-global gluing unproved |
| **1. Original local attachments** | full fixed-Q2/Q1-to-P/B norm map under omega atlas changes; integral intrinsic cotangent-complex/dualizing identification and independence of chosen embedding | H10 geometric norm naturality, H13 native H0 determinant scalars, CHECKED `RelativeCanonical.OriginalTwoOmegaComparison` narrow bridge | **PARTIAL**; two-omega narrow bridge checked, full receiver facades not checked |

### Gate 5 bisection (conclusion backwards)

`DRR.Noether.noether_degree_of_mumford_section_orders` does **not** discard the infinite-place defect. The actual final theorem is `noether_degree_of_mumford_section_isometry`, requiring the analytic equality for the **original** section `c`:
`log |c^{-1}|_w + log ||kappa||_w + log ||boundary||_w = 12 log ||lambda||_w`.
Thus the missing step is the geometric comparison with the original analytic Quillen/Deligne lines, **not** algebra in the number-field degree ledger. Do not define metrics by hand to force this identity.

### Gate 4 bisection

Separate (a) original global dualizing sheaf and H0 carrier, (b) literal analytic wedge/integral trace with correct normalizing constant, (c) Serre transpose/H1, (d) full determinant and metric. Much infrastructure exists, but a named GAGA carrier or a separately constructed analytic map is not an identification of original algebraic and harmonic determinant maps. No new GAGA endpoint has been asserted this iteration.

### Gate 3 bisection

`CriticalPathLocalGlobal.correctedMumfordTrivialization` takes the actual order function as an **input**. `CriticalPathScalarRigidity` shows that finite orders at every prime leave a base-unit ambiguity. The original generic canonical section, its own orders, and the archimedean normalization must be constructed, not substituted with a free scalar. Proper integral lci singular fibres require the determinant of the **cotangent complex**, not an unjustified globally injective naive conormal-to-Kähler sheaf sequence.

### Gate 2 bisection

The original local positive norm is already a concrete composite:
`originalPositiveNormS6SourceTransport.symm ; originalOmegaLocalPositiveNormExterior ; originalPositiveNormS6TargetTransport`
and its **entire** map equals `originalS6HeightOnePrincipalNormOnQuotients` by the source theorem `originalS6HeightOnePositiveNorm_conjugacy`.
The conditional H11 atlas-independence theorem demands separate source and target transport squares. Those remain OPEN. Once the local map is literal and atlas-independent, gluing over the original Dedekind base and divisor-choice/Deligne-pairing independence are still different gates, not consequences of the existence of a local equivalence.

## Gate 1: new leaf-level source amendments on 2026-10-13

**Iteration A — original K-reference cocycle defect.**
New file: `RequestProject/Mumford/OriginalS6AtlasReferenceDefectClosure.lean`; first commit `246335c246c56910e599e4102c5bb23b06efb301`.

- NEW `originalOmegaPositiveNormAtlasDefect_eq_one` uses the actual H13 `originalS6AtlasReferenceScalar_square` and proved nonvanishing of original Q2/B transition scalars to derive
  `D_v(a,b) = cP(a,b)^2/(cT(a,b)cB(a,b)) = 1`
  **literally in the original K**, rather than just `D_v` being a 1-cocycle or an R_v-unit.
- NEW `originalOmegaLocalPositiveNormScalar_change_eq_defect` connects the existing exact source `rho_v(a)=rho_v(b)D_v(a,b)` to the original defect object, keeping the exact normalized scalar.
- This is a SOURCE-level proof candidate. It does **not** prove the full map-level equality, only the one missing scalar boundary previously advertised as open in the H11 defect file.

**Iteration B — canonical rational dual coordinates.**
New file: `RequestProject/Mumford/OriginalS6CanonicalDualFraction.lean`; commits `fecfdd4140b3236e3db38ae74c6e96da023ce244`, narrow-import amendment `7f50715d526d81b05a170bc85faad7859b037923`.

- NEW `originalDualFraction I d f := algebraMap R K (f d) / (d : K)`, taking a true R-linear functional on a submodule `I <= K`, with **no chosen comparison map**.
- NEW `originalDualFraction_rescale` proves directly that this coordinate is invariant under `d -> c*d` for any `c` whose image in `K` is nonzero. The proof uses the real R-linearity of `f` and the original module structure on K.
- This is the necessary generator-independent dual coordinate for the original Q1 and B fractional ideals, **not** yet the finished tensor K-evaluation map or geometric-to-ideal naturality.

### Exact next leaf: canonical K-evaluation in SAME fixed original S6 ideals

There are two possible proofs of the missing G1.9 map equality. The existing H11 consumer takes **both** `hSource` and `hTarget` (full geometric-to-fixed ideal diagram equalities). Neither is established. A shorter direct route is to use the genuine principal-normal-form theorem plus a canonical generic coordinate and avoid those two diagram hypotheses as separate prerequisites.

Work with the **original** localized fractional ideal lines `I_T,I_P,I_B <= K` represented by original Q2, Q1, and original Cartier B. For a nonzero generator `d in I_P` and `f in Hom_R(I_P,R)`, the canonical dual K-coordinate is
`j_P(f) = f(d)/d`. If `d'=u*d` with `u in R^x`, then `f(d')/d' = uf(d)/(ud) = f(d)/d`. The committed leaf formalizes this cancellation for any nonzero base scalar.

The required two **actual**, **injective** generic coordinate maps should be:
- `j_source : I_T tensor_R Dual(I_P) -> K`, `t tensor f |-> t * j_P(f)`;
- `j_target : I_P tensor_R Dual(I_B) -> K`, `p tensor g |-> p * j_B(g)`.

Their normalized original principal generators are `d_T tensor d_P^vee` and `d_P tensor d_B^vee`. The existing **genuine** original principal norm sends first to second. Their images are `d_T/d_P` and `d_P/d_B`, respectively, so on the **whole** generic K-line the map is multiplication by
`rho_v = d_P^2 / (d_T*d_B)`.
This is forced by source `positiveMap_principalConjugacy`, not a freely chosen norm scalar.

Crucial next formal proof **not yet authored**:
`j_target (originalS6HeightOnePositiveNormOnQuotients C E a v z) =
   originalOmegaLocalPositiveNormScalar v C E a * j_source z`
for **all** `z` in the literal original Q2/Q1 line (not an auxiliary principal module). Use the already proved `originalS6HeightOnePositiveNorm_conjugacy` and the original `LinearEquiv.ofEq` ideal transports.

Then H13's source theorem `originalOmegaLocalPositiveNormScalar_allAtlases` and injectivity of `j_target` imply
`originalS6HeightOnePositiveNormOnQuotients C E a v =
 originalS6HeightOnePositiveNormOnQuotients C E b v`
as **actual R_v-linear maps**. This must be proven, not asserted from mere equality of `rho` alone. It is an alternative to filling the two H11 transport premises and avoids double work.

### Strict remaining leaf list after iterations A/B

| ID | Exact missing proof | State |
|---|---|---|
| L1 | The committed H13-based `D_v(a,b)=1` and dual-fraction invariance pass narrow Lean elaboration and ordinary axiom audit | **SOURCE, NOT CHECKED** |
| L2 | Construct two actual injective K-evaluations for original Q2/Q1 and P/B and show the original `LinearEquiv.ofEq` transports preserve them | **OPEN** |
| L3 | Prove above **whole-map** rationalization square, then unconditional atlas independence of actual norm on SAME original S6 ideals | **OPEN** |
| L4 | Glue original integral finite norm over all primes, match intrinsic Deligne pairing and Cartier divisor/presentation independence | **OPEN** |
| L5 | Intrinsic lci cotangent determinant/dualizing identification and independent original embedding transport (beyond same embedding/atlas) | **OPEN** |
| L6 | Construct ONE original canonical exponent-12/13 Mumford section; compute orders of THAT section at each finite prime; fix canonical unit | **OPEN** |
| L7 | Actual GAGA/Serre normalized trace and determinant line comparison of same carriers | **OPEN** |
| L8 | Quillen/Deligne isometry of SAME canonical map and arithmetic-degree Noether endpoint | **OPEN** |

### Source-only verification and next mandatory checks

No Lean/Lake executable, CI, Actions or `#print axioms` ran here. Two source files were added; no existing mathematical production proof was changed. To promote them from SOURCE to CHECKED, run focused narrow imports on **these exact files** before any broad facade:
```sh
lake env lean RequestProject/Mumford/OriginalS6AtlasReferenceDefectClosure.lean
lake env lean RequestProject/Mumford/OriginalS6CanonicalDualFraction.lean
```
Then audit only the produced theorems with `#print axioms` and check the original reference-basis H13 dependency. Do not count an accepted GitHub commit as a Lean proof.

**Do not declare G1.9, G1.10/11, generic Mumford, or DRR finished from these two leaf lemmas.**
