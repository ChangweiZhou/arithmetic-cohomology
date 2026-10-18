# Faltings: fresh reverse-bisection rescan — 2026-10-13

**Snapshot:** `ChangweiZhou/arithmetic-cohomology`, `codex/faltings-branch` at `65f4c78d551e89bd30d8441e118c676d30e0ac44` (2026-10-13 21:33:49 UTC). **Previous checkpoint:** `e098d238369b8b59c9916c1af471264b93dcd0c9` (iteration 108). Main remains `ebf5dd54181dd79c9b51484058c8e41057255f02` (2026-10-12). No branch merges are inferred.

This is a **proof-dependency inventory**, not a claim that Faltings's papers contain mathematical errors. The sequence 5 → 4 → 3 → 2 → 1 is the requested reverse work-priority convention; actual theorem dependencies are non-linear.

## Acceptance legend

- **R:** bounded Lean/kernel checking **reported in repository notes** for the named exact module, with ordinary `#print axioms` probes. This rescan did not execute Lean; no independent log/CI receipt is newly supplied here. Reproduce before treating as an independent acceptance.
- **U:** committed Lean source with no successful source-bound compiler/kernel evidence reviewed here; neither lack of `sorry` nor static import checks upgrade it.
- **C:** a conditional theorem/consumer assuming one or more of the very geometric inputs still missing. Its proof status is independent of its mathematical closure.
- **M:** essential mathematical producer or exact attachment absent in the inspected proof chain.
- **P(old):** earlier selected historical verified receipts described in `docs/FALTINGS_END_TO_END_GAP_TREE_2026-10-12.md`; not globally rechecked in this scan.

## Change detection — genuinely new since iteration 108

| Commit | File and declarations | Assessment |
|---|---|---|
| `1322b2d7e3ee` | `OriginalVerticalFibreStalkIdeal.lean`: `originalVerticalFibreIdeal_comap`, `originalVerticalFibreStalk_kernel_verticalIdeal` | **R:** checked-at-source per associated note. Base-change identity and native E-fibre stalk kernel *on E*, not yet the image of the original surface vertical stalk ideal. |
| `65f4c78d551e` | `ClosedImmersionAffineOpenStalkKernel.lean`: `closedImmersion_stalkMap_kernel_on_affineOpen`, `closedImmersion_stalkMap_kernel_idealOn_affineOpen` | **R:** extends the closed-immersion stalk kernel theorem to any genuine affine neighborhood U of a potentially nonaffine target. |
| `65f4c78d551e` | `IdealSheafAffinePullbackKernel.lean`: `closedPullback_app_kernel_on_affineOpen`, `idealSheaf_comap_ideal_on_affinePreimage` | **R:** identifies pullback ideal sections with extended original ideal sections on the actual affine preimage of U. |

All three new source files are retained on the Faltings branch and have ordinary axiom-audit source files in `Verification/`. The notes report standard axioms only; the branch-head GitHub check-status and PR workflow queries provided no CI checks. The audit source files do **not** by themselves record a successful run. No new changes in these two commits to the archimedean symmetric-square, Green, Noether, zeta or end-to-end RR modules.

## Updated reverse-order leaf tree

### 5. Arithmetic RR / terminal Faltings statements — open, vertical leaf narrower

**5.V — actual vertical horizontal-intersection subgraph (the immediate newly changed path):**

- **5.V.1 [R/P(old)]** Construct true height-one base prime, the original closed vertical fibre `X_v`, finite-flat horizontal divisor `E`, the actual meeting `E_v`, its finite support, and the original section quotient. Existing `ForwardVerticalFibreIdealSupport`, `OriginalVerticalFibreSectionKernel` and checked narrower source modules.
- **5.V.2 [R]** Exact native closed-immersion kernel on `E_v→E` and restricted vertical ideal sheaf: `OriginalVerticalFibreStalkKernel` / `OriginalVerticalFibreStalkIdeal` (bounded check claims retained, earlier 2026-10-13). The old iteration-99 `OriginalHorizontalVerticalStalkKernelBridge` is an overlapping broader **U** draft; do not re-prove a competing version.
- **5.V.3 [R]** For any genuine affine surface neighborhood `U` containing x, use `ClosedImmersionAffineOpenStalkKernel` to identify `(I_v)_x` with the image of `(I_v)(U)` under `germ_U,x` without requiring `C.X` affine.
- **5.V.4 [R]** For the real affine preimage `V=(E.ι)⁻¹U`, use `IdealSheafAffinePullbackKernel.idealSheaf_comap_ideal_on_affinePreimage` to identify `(I_v.comap E.ι)(V)` with `Ideal.map (E.ι.app U) (I_v(U))`.
- **5.V.5 [M — FIRST LEAF]** **Join the last two maps at the original surface and horizontal points** using `Scheme.Hom.germ_stalkMap_apply`, `Ideal.map_map` and `IdealSheafData.map_ideal` to prove, with NO hypothesis, `originalHorizontalVertical_stalkComapCompatibility C E v z`: `image(I_v(x) → O_{E,e}) = image((I_v.comap E.ι)(V) → O_{E,e})`. The old `OriginalHorizontalVerticalStalkComapCriterion` only proves this is equivalent to its previous `hKernel` premise; it does not establish it. Ensure exact affine-neighborhood change and original fibre-point equality, not a synthetic local ring.
- **5.V.6 [C/U]** Instantiate the existing real quotient equivalences `OriginalVerticalFibreStalkKernel` / `ForwardVerticalFibreStalkArtinian.originalHorizontalVertical_surfaceQuotientEquivFibreStalk` to identify the original SURFACE quotient `O_{X,x}/(I_E(x)+I_v(x)) ≃ O_{E_v,z}`. The first module is newly reported checked; the broad consumer and its import closure remain unvalidated.
- **5.V.7 [C/U→M]** Use the actual Artinian fibre stalk and original surface Noetherianity to eliminate conditional `hKernel`, obtain finite `Module.length`, preserve its `ℕ∞` value, and attach the correct finite residue cardinality/`log #κ(x)` weights. Earlier checked `ForwardResidueFieldDegree` is reusable; the final assembled original local contribution is not proved.
- **5.V.8 [M]** Upgrade local H×V numbers to the **genuine vertical arithmetic Euler-characteristic increment** `hVertical` on original irreducible components: component multiplicities and relations, finite-field curve RR, component adjunction, determinant/cohomology exactness. A finite-flat horizontal divisor fibre does not itself finish this step.

**5.R — original 1984 RR endpoint:**

- **5.R.1 [M]** `hHorizontal`: original single-insertion determinant exact sequence and actual Green quotient norm; depends on gap 4 and real arithmetic/horizontal-base-change comparison.
- **5.R.2 [M]** `hVertical`: 5.V.5–5.V.8 above, *plus* whole vertical component geometry.
- **5.R.3 [M]** `hInfinite`: determinant metric scaling with the original archimedean arithmetic pairing conventions.
- **5.R.4 [M]** `hDecompose`: write each original arithmetic divisor as a finite chain of genuine horizontal, vertical and infinite steps, respecting principal relations.
- **5.R.5 [C]** `RequestProject/Faltings/NoetherToRRReverse.lean : rr_of_three_local_insertion_rules_global` proves only the algebraic induction from explicit `hHorizontal`, `hVertical`, `hInfinite`, `hDecompose` hypotheses; it does **not** discharge them.

**5.T — wider paper endpoints (independent remaining subtrees):**

- **5.T.1 [C/M]** Theorem 2 volume/effectiveness: attach actual determinant/Haar unit-ball volume, Green/theta smoothing and small-energy bound, Minkowski on the true arithmetic lattice.
- **5.T.2 [C/M]** Theorems 4–5 Hodge/height/canonical positivity: genuine vertical component matrix and radical, theta/Néron–Tate comparison, actual adjunction and effectivity.
- **5.T.3 [C/M]** Theorems 6–7 Noether/elliptic: global original Mumford isomorphism and its section orders, integral boundary/node multiplicities, genuine Quillen/delta norm constants and genus-one discriminant/eta normalization. The newer Mumford, DRR and Jorgenson branch work is NOT merged here.
- **5.T.4 [C/M]** Theorem 8 arithmetic **divisor** Dirichlet-series pole: original effective-divisor ↔ integral-section/unit-orbit classification; fixed-class original Green series positive residue; non-diagonal Poisson/covolume; actual arithmetic-class quotient and uniform Hodge/Jensen bound. `DivisorZetaGlobalPoleFromPacking.global_positive_divisor_pole_of_uniform_section_packing` is a conditional envelope, not the pole for actual divisors.
- **5.T.5 [C/M]** Theorem 9 covering density: proper cover-image bad locus, sharp lattice saving, cover lift/projection formula and insertion of the genuine Theorem-8 estimates. Older residue-degree inequalities are strictly narrower.
- **5.T.6 [M, separate scope]** Faltings degeneration/semistable 2021 paper, if counted in the wider project: attach true global semistable family, its original Green and determinant normalizations, node gluing and global asymptotics. Do not conflate this with the 1984 paper's RR theorem.

### 4. Original Green / Hodge metric / determinant — source advances, endpoint open

- **4.1 [P(old)/U]** Genuine normalized Green scalar, reciprocity, positive smooth local Cartier weight and original dual O(p) sheaf point fibres are constructed. Iterations 79, 85, 90 and 95 add unvalidated uniqueness/isometric off-diagonal swap and coherence. They are not the complete smooth line-bundle metric.
- **4.2 [U-103/U-105]** The **actual original** Cartier equation has a simple zero, and new original-Green first-jet source gives `lim_{z→0,z≠0} G(p,z)/|z| = |t'(0)| H_p(0) > 0`. This is a strong local analytic leaf, not yet a certified metric isometry.
- **4.3 [M]** Identify this value with the ORIGINAL cotangent/adjunction-residue metric on the nonreduced diagonal, prove arbitrary-chart line-metric smooth atlas/coherence. Include actual change of normalized coordinate and nonzero jet.
- **4.4 [U/M]** Produce full order-one and order-two original exact insertion/filtration squares on `H^0/H^1` and integral arithmetic determinant lines, including collision; prove the *same* canonical insertion map and exact sign/volume/Green norm factor. Generic two-term filtration reductions and ordered-point sheaf rows do not establish the original square.
- **4.5 [M]** Construct the canonical normalized Bergman/Hodge area from the true holomorphic differential pairing, genus and basepoint-free evaluation (the current positive auxiliary density `A` is not yet the canonical one); theta/Abel–Jacobi descent, curvature and presentation independence.
- **4.6 [M, optional comparison]** Faltings–Quillen/spectral determinant metric equality with universal constants (DRR/Jorgenson/Wentworth donor branches). Distinguish it from the original recursive Faltings norm needed for RR.

### 3. Universal symmetric effective Cartier divisor — *finite* candidate, rank-two descent still open

- **3.1 [U]** The actual ordered universal `D₂=V(I₁ I₂)⊂X_ℂ×B` and its finite-flat rank-two map `D₂→B` already have retained source (`ComplexFibreOriginalOrderedUniversalFiniteFlatDegreeTwo`). Preserve its nonreduced collision, not only point support.
- **3.2 [U]** The original invariant quotient `q:B→Q` and relative total map `X_ℂ×B→X_ℂ×Q` exist at source; iteration 91 gives an actual cartesian relative-total square.
- **3.3 [U-96/U-100/U-106]** The schematic incidence image `Z=im_scheme(D₂→X_ℂ×Q)` is a genuine closed subscheme, with a source-level finite surjective map `Z→Q` and exact underlying point fibre `{e(s₁b),e(s₂b)}` over each `q(b)`. The latter counts POINTS; the diagonal may be a single nonreduced point.
- **3.4 [M — FIRST LEAF]** On each genuine symmetric quotient local chart, compute `ker(O_{X×Q}→h_* O_{D₂})` or the original image ideal, using the τ-invariant local algebra; compare its base change along `q` to `I₁ I₂`, not just the support. On a compatible smooth coordinate chart the anticipated equation is the unordered product `(t−t₁)(t−t₂)`, with proof of transition laws and collision multiplicity.
- **3.5 [M]** Show that local equation is a non-zero-divisor, so the actual image ideal is invertible/effective Cartier; prove `Z→Q` is **flat with locally free algebra rank exactly 2** even on the diagonal. Mere finiteness+surjectivity or one/two topological points does not imply either property.
- **3.6 [M]** Glue the universal degree-two subscheme, its two insertion filtrations and original determinant coherence; feed gap 4. The quotient map `q`'s own flatness/effective equivariant descent may be useful but is not proved by its current finiteness.

### 2. Arbitrary nonaffine scheme quotient — topological descent ready at source

- **2.1 [U-76/U-92/U-97/U-101/U-107]** Original quotient q is source-level finite, surjective and τ-orbit-fibred; inverse images of target affine opens descend **uniquely** to true opens W_i of Q, preserving order/intersection and covering Q. Restricted q_W is a genuine finite surjective morphism, τ-invariant; not a categorical coequalizer on its own.
- **2.2 [M — FIRST LEAF]** For an arbitrary invariant `f:B→Y`, on each descended target-affine open W_i, construct a genuine morphism `W_i→V_i`, including its structure-sheaf/local-ring map. It requires the full invariant sheaf equalizer on W_i (gap 1), not just topological orbit classification.
- **2.3 [C/U]** Show these restricted maps satisfy the real overlap cocycle; `ComplexFibreOriginalSymmetricNonaffineCocone` derives global Q→Y from local scheme factors/cancellation, **but those exact premises remain missing**.
- **2.4 [M]** Prove global scheme factorization `q≫g=f` and uniqueness for arbitrary schemes, as a genuine categorical invariant quotient. The earlier single-affine-target / image-in-one-affine constructions are narrower.

### 1. Invariant structure sheaf on the glued symmetric quotient — principal basis present, arbitrary-open gluing missing

- **1.1 [U]** On original affine curve U, the actual quotient chart `Q_U=Spec(S_U)` with `S_U=Γ(U×U,O)^τ` and original q_U is built using quadratic integrality and fixed coefficients.
- **1.2 [U-82/U-83/U-88/U-108]** For EVERY fixed principal denominator `s∈S_U`, the original geometric ring map `S_U[1/s]→Γ(D_{B_U}(s),O)` is identified with the fixed subring and given the actual **existence/uniqueness equalizer** on that principal open.
- **1.3 [U-93/U-98]** Whole-ring restriction naturality is source-written for refinements `D(st)⊆D(s)` and across genuine affine curve inclusions U⊆V. This is not yet certified by a focused compiler run.
- **1.4 [U-102]** The *global* quotient-chart overlaps are source-written as cartesian `Q_{U∩V} ≅ Q_U×_Q Q_V`, using the original locally-directed diagram. This identifies genuine scheme-open common refinements.
- **1.5 [M — FIRST LEAF]** Combine 1.2–1.4 into a natural, **arbitrary-open** isomorphism `O_Q(W) ≃ O_B(q⁻¹W)^τ` for ALL opens W of Q, respecting restrictions (and ideally local stalk maps). Use true sheaf equalizers and descent across the actual cartesian overlap atlas rather than recomputing ring invariants in an abstract model.
- **1.6 [M]** Apply 1.5 to arbitrary saturated target-open restrictions and construct the local factor/cancellation required by gap 2.

## Current bisection frontiers and critical order

| Lane | Next smallest missing proof | Direct source reuse | Verification before promoting |
|---|---|---|---|
| **Vertical arithmetic RR** | Prove `originalHorizontalVertical_stalkComapCompatibility` with NO parameter by composing actual affine-neighborhood comap and germ maps | New R: `ClosedImmersionAffineOpenStalkKernel`, `IdealSheafAffinePullbackKernel`, `OriginalVerticalFibreStalkIdeal`; U: `OriginalHorizontalVerticalStalkComapCriterion` | Focused compile this new join and the original finite-length consumer |
| **Symmetric sheaf** | Arbitrary-open gluing of fixed principal Γ equalizers | U: `...FixedPrincipalEqualizer`, `...FixedCrossChartNaturality`, `...GluedChartIntersection` | Check these three imported modules in dependency order |
| **Symmetric divisor** | Descended actual image ideal and local rank-two diagonal algebra | U: `...IncidenceImage`, `...IncidenceFinite`, `...IncidenceExactFibre`; original ordered finite-flat | Check both geometric branches and actual local Cartier ideal chart |
| **Green/determinant** | Residue/cotangent diagonal norm, plus real determinant insertion square | U: `...GreenDiagonalJetLimit`, `...GreenSwapCoherence`; old point-fibre/Serre producers | Check jet-limit module then native two-stage insertion |
| **RR terminal** | Horizontal, vertical, infinite variation and divisor generation | C: `rr_of_three_local_insertion_rules_global` | Never count C as terminal Faltings theorem |

**Acceptance / CI risk:** The two new post-108 commits report bounded checks of their narrow modules, but branch HEAD has no GitHub status checks/workflow runs. Most recent iterations 73–108 are uncompiled source candidates. `#print axioms` files exist but their mere presence does not prove execution. Nothing in this rescan upgrades source-only symmetric, Green, RR, Noether or zeta endpoints to certified theorem status. Exact new three-source dependency closure is not currently imported by the broad original surface-stalk consumer.

**Cross-branch note:** Current branch tips are `codex/drr-branch b08795ab...`, `codex/mumford-branch 38fc7f93...`, `jorgenson/branch d9cd5abd...`, `codex/wentworth-branch 0555fd02...`; their fresh determinant, Mumford and analytic developments are potential donors only. They were not merged into this Faltings snapshot or audited as Faltings endpoints.

**Recommended next narrow execution:** First finish 5.V.5, since the needed affine neighborhood lemmas now have repository-reported checks. In parallel validate 1.2–1.4 with small Lean imports before globalizing; source-only follow-on theorems must not be promoted merely because they state the target identity. The full paper still has several separate major terminal gaps.


## 2026-10-13 donor-first correction — main/DRR overlap

See [FALTINGS_INFRA_REUSE_AUDIT_2026-10-13.md](FALTINGS_INFRA_REUSE_AUDIT_2026-10-13.md) for exact declarations and branch versions. The old bisection frontier listed multiple generic Cartier double-ideal, determinant/exact-row and residue-weight subtasks as if they needed reimplementation. **These should be transferred/adapted from main/DRR, not reproved.** The remaining problem is the interface to original Faltings objects, the currently uncompiled donor source, and the genuine geometric descent. The former 140-iteration forecast is not evidence-based after deduplication.
