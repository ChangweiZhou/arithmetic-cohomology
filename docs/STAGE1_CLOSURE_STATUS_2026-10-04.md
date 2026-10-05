# Stage-1 closure status

**Status: Stage 1 is not complete.** Several independent pieces are open; see the list below the
table.

The table was re-read from source on `claude/mum-global-finite-cover-20261004`, which starts from
`b5a272e`, and on `origin/iteration-10-sparkie-s6-serre-lambda` at `b2bf2ef`.

"Class level" means an equality in `Pic 𝓞_K`. The frozen target (constitution, section 1 and
decision 4) needs isomorphisms of lines. **No line-level determinant of cohomology, Deligne
pairing or `c₂` line exists on any branch.**

## Endpoint table

| Endpoint | Theorem name | Branch / commit | Checked? | Remaining work |
|---|---|---|---|---|
| Determinant layer (Steinitz and λ classes, duals, model independence) | `ArithCoh.DRR.lambdaClass`, `ArithCoh.DRR.stClass_dual`, `ArithCoh.DRR.lambdaClass_dual`, `ArithCoh.DRR.modelLambdaClass_eq_cohomology` | `iteration-9-sparkie-drr-algebra`, `f6a3021`; merged into this branch | yes, class level (`DRR/AlgebraAudit.lean`) | line-level determinant of a perfect complex, with canonical isomorphisms |
| Finiteness of `H^q(X, L)` (C7) | `ArithCoh.ProjectiveFiniteness.arithmeticCurve_Hq_finite` | `b4dc037`; this branch | yes | — |
| Amplitude: `H^q(X, L) = 0` for `q ≥ 2` | `ArithCoh.SerreLambda.arithmetic_HR_subsingleton` | `da59cdc`; in this branch's base | yes | — |
| SERRE, class level | `ArithCoh.DRR.lambdaClass_eq_of_duality_qiso`, `ArithCoh.DRR.modelLambdaClass_serre` | `f6a3021`; this branch | yes, but **conditional** on a duality quasi-isomorphism | the geometric duality input (next row) |
| SERRE, canonical (S6) | S3B comparison and geometric Serre top homology (Sparkie's audits) | `iteration-10-sparkie-s6-serre-lambda`, `b2bf2ef` | partial, per Sparkie's focused receipts; not rebuilt here | geometric Ext transition/localisation bridge; canonical integral determinant-line comparison (`S6_CURRENT_SITUATION_2026-10-04.md`) |
| CUBE-H, horizontal divisors, both signs | `ArithCoh.DRR.Divisor.crossB_twistDownUnit`, `ArithCoh.DRR.Divisor.crossB_twistUpUnit_eq_normLine`, `ArithCoh.DRR.Divisor.curveNormLine_tensor` | `a2d3a91`, `406fc4d`; this branch | yes, class level (`DivisorAudit`) | line level |
| Insertion `λ(N) = λ(N(-D))·Det H⁰(D, N\|_D)` | `ArithCoh.DRR.Divisor.lambdaClass_insertion` | `ac72c17`; this branch | yes, class level | — |
| GML step 1: Serre A and B on `X` | `ArithCoh.DRR.Divisor.arithmeticCurve_eventually_globallyGenerated_H1_vanishing`, `ArithCoh.DRR.Divisor.arithmeticCurve_exists_common_twist` | `8f0ae26`; this branch | yes | — |
| GML steps 2–6 | — | — | **no** | uniform fibre restriction, bad-fibre avoidance, CRT primitivity, horizontal finite-flat divisor, assembly |
| CUBE-class (all `L`, `M`) | — | — | **no** | GML steps 2–6, then CUBE-H gives quadraticity of λ with cross-effect the pairing |
| VAR1 / VAR2 | `ArithCoh.relative_drr` (alias `relative_drr_from_quadraticity`) | `2777471` (`main`); this branch | yes, **abstract**: quadraticity and Serre symmetry are hypotheses | instantiate with CUBE-class and SERRE |
| MUM-0 (formal reduction) | `ArithCoh.Mumford.mum_zero`, `ArithCoh.Mumford.mumford_lambda_n` | `62914a2`; this branch | yes, abstract | — |
| MUM-local (node cotangent defect) | `ArithCoh.Mumford.nodeDefect_length`, `ArithCoh.Mumford.semistable_defect_length` | `06d4c99`, `4608546`; this branch | yes, for the local models | identify actual fibres with the local models; general lci `Δ` (`-Art`) to be proved or imported |
| MUM-global | — (bookkeeping only: `ArithCoh.Mumford.FiniteCover.mumDef_transport`, `ArithCoh.Mumford.FiniteCover.mumDef_benchmark_iff`) | this branch, this round | **no** | the finite-cover route reduces `MUM(X)` to the equivalent identity (★); see `MUM_FINITE_COVER_TRANSPORT_2026-10-04.md`. No route currently constructs it |
| Line-level infrastructure (λ line, pairing line, `c₂` line) | — | — | **no**: class level only, on every branch | needed to state the frozen DRR and MUM |
| DRR | — | — | **no** | VAR2 + MUM |

## Dependency graph

```
determinant (class ✓, line ✗)
  + SERRE (class: conditional ✓; canonical S6: partial)
  + CUBE  (CUBE-H ✓ class; GML step 1 ✓; GML 2–6 ✗ ⇒ CUBE-class ✗)
  → VAR2  (abstract deduction ✓; instantiation ✗)
  + MUM   (MUM-0 ✓ abstract; MUM-local ✓ local models; MUM-global ✗)
  → DRR   (✗)
```

Arrows backed by checked theorems:
- **Backed:** the abstract deductions `relative_drr` (VAR) and `mum_zero` (MUM-0).
- **Not backed:**
  - "CUBE → VAR2": CUBE-class is missing;
  - "SERRE → VAR2": the canonical, unconditional SERRE is missing;
  - "MUM": MUM-global is missing;
  - every line-level arrow.

## Where each piece lives

- **This branch** (`claude/mum-global-finite-cover-20261004`, from
  `claude/dazzling-hypatia-rr4nof` at `b5a272e`):
  - determinant classes and the class-level conditional SERRE (merged from iteration-9);
  - finiteness and amplitude;
  - CUBE-H and insertion;
  - GML step 1;
  - VAR and MUM-0 (abstract);
  - MUM-local;
  - the MUM-global finite-cover bookkeeping.
- **`iteration-10-sparkie-s6-serre-lambda` at `b2bf2ef`:** the canonical SERRE-λ work. It is in
  progress, and its own status document lists the remaining Ext bridge and the determinant-line
  comparison. This branch forked from it at `f8cd9e6`, and later Sparkie commits are not merged
  here.

## What is open

Sparkie's canonical SERRE-λ is **not** the only unfinished independent piece. Also open:
1. **MUM-global.** The finite-cover route reduces it to an equivalent statement (★) and does not
   construct it.
2. **GML steps 2–6, then CUBE-class.** This is Claude-side work, unblocked by GML step 1.
3. **Line-level infrastructure.** Determinant-of-cohomology, pairing and `c₂` lines.
4. **Instantiating VAR2.** This needs items 2 and 3 and canonical SERRE.

Per this round's instructions, GML steps 2–6 were not resumed, because the general MUM theorem is
not checked. They remain the next Claude-side item once the owner decides on MUM
(`MUM_FINITE_COVER_TRANSPORT_2026-10-04.md`, section 9).
