# Stage-1 closure status

**Status: Stage 1 is not complete.** Several independent pieces are open; see the list below the
table.

Sources for the table:
* `claude/mum-global-generic-section-20261004`, which continues `claude/mum-global-finite-cover-20261004`
  from `ba1c099`, which in turn starts from `b5a272e`;
* `origin/iteration-10-sparkie-s6-serre-lambda` at `1f175aa`, read from Sparkie's status document
  and not rebuilt here.

"Class level" means an equality in `Pic 𝓞_K`. The frozen target (constitution, section 1 and
decision 4) needs isomorphisms of lines.

A **lattice model of lines** now exists (`RequestProject/Mumford/GenericLine.lean`): invertible
`𝓞_K`-lattices in `K`-lines, with tensor powers, tensor products, duals and orders of rational
sections. **The geometric lines are not yet realised in it on any branch:** the determinant of
cohomology, the Deligne pairing and `⟨c₂(T_π)⟩`.

## Endpoint table

| Endpoint | Theorem name | Branch / commit | Checked? | Remaining work |
|---|---|---|---|---|
| Determinant layer (Steinitz and λ classes, duals, model independence) | `ArithCoh.DRR.lambdaClass`, `ArithCoh.DRR.stClass_dual`, `ArithCoh.DRR.lambdaClass_dual`, `ArithCoh.DRR.modelLambdaClass_eq_cohomology` | `iteration-9-sparkie-drr-algebra`, `f6a3021`; merged into this branch | yes, class level (`DRR/AlgebraAudit.lean`) | line-level determinant of a perfect complex, with canonical isomorphisms |
| Finiteness of `H^q(X, L)` (C7) | `ArithCoh.ProjectiveFiniteness.arithmeticCurve_Hq_finite` | `b4dc037`; this branch | yes | — |
| Amplitude: `H^q(X, L) = 0` for `q ≥ 2` | `ArithCoh.SerreLambda.arithmetic_HR_subsingleton` | `da59cdc`; in this branch's base | yes | — |
| SERRE, class level | `ArithCoh.DRR.lambdaClass_eq_of_duality_qiso`, `ArithCoh.DRR.modelLambdaClass_serre` | `f6a3021`; this branch | yes, but **conditional** on a duality quasi-isomorphism | the geometric duality input (next row) |
| SERRE, canonical (S6) | `ArithCoh.SerreLambda.arithmeticS3BSerreFiniteComparison_quasiIso` (actual global finite-model Serre comparison) | `iteration-10-sparkie-s6-serre-lambda`, `1f175aa` | partial, per Sparkie's focused receipts; not rebuilt here | codifferent trace square; canonical integral determinant-line map; finite-model coherence (`S6_FINITE_MODEL_SERRE_2026-10-05.md`) |
| CUBE-H, horizontal divisors, both signs | `ArithCoh.DRR.Divisor.crossB_twistDownUnit`, `ArithCoh.DRR.Divisor.crossB_twistUpUnit_eq_normLine`, `ArithCoh.DRR.Divisor.curveNormLine_tensor` | `a2d3a91`, `406fc4d`; this branch | yes, class level (`DivisorAudit`) | line level |
| Insertion `λ(N) = λ(N(-D))·Det H⁰(D, N\|_D)` | `ArithCoh.DRR.Divisor.lambdaClass_insertion` | `ac72c17`; this branch | yes, class level | — |
| GML step 1: Serre A and B on `X` | `ArithCoh.DRR.Divisor.arithmeticCurve_eventually_globallyGenerated_H1_vanishing`, `ArithCoh.DRR.Divisor.arithmeticCurve_exists_common_twist` | `8f0ae26`; this branch | yes | — |
| GML steps 2–6 | — | — | **no** | uniform fibre restriction, bad-fibre avoidance, CRT primitivity, horizontal finite-flat divisor, assembly |
| CUBE-class (all `L`, `M`) | — | — | **no** | GML steps 2–6, then CUBE-H gives quadraticity of λ with cross-effect the pairing |
| VAR1 / VAR2 | `ArithCoh.relative_drr` (alias `relative_drr_from_quadraticity`) | `2777471` (`main`); this branch | yes, **abstract**: quadraticity and Serre symmetry are hypotheses | instantiate with CUBE-class and SERRE |
| MUM-0 (formal reduction) | `ArithCoh.Mumford.mum_zero`, `ArithCoh.Mumford.mumford_lambda_n` | `62914a2`; this branch | yes, abstract | — |
| MUM-local (node cotangent defect) | `ArithCoh.Mumford.nodeDefect_length`, `ArithCoh.Mumford.semistable_defect_length` | `06d4c99`, `4608546`; this branch | yes, for the local models | identify actual fibres with the local models; general lci `Δ` (`-Art`) to be proved or imported |
| MUM-global: root descent | `ArithCoh.Mumford.nthPower_lattice_eq_one_implies_lattice_eq_one`, `ArithCoh.Mumford.tensorPower_generator_descends`, `ArithCoh.Mumford.rationalSection_integral_of_tensorPower_integral`, `ArithCoh.Mumford.exists_unit_eq_of_pow_eq_unit` | this branch, `c46085b` | **yes** (`GenericSectionAudit.lean`) | — |
| MUM-global: generic-section descent | `ArithCoh.Mumford.mumford_generic_section_descent`, `ArithCoh.Mumford.mumfordLatticeEquiv`, `ArithCoh.Mumford.mumfordTrivialization`, `ArithCoh.Mumford.integral_iff_spanSingleton_eq_one` | this branch, `c46085b` | **yes, from explicit hypotheses**: outputs an actual `𝓞_K`-linear isomorphism | its hypotheses: (E-A) EFiM's integral `N`-th power, (E-C) EFiM's comparison with Deligne, (E-G) Deligne's smooth isomorphism `μ_K`, (L) the lines as lattices. None is formalized. See `MUM_GENERIC_SECTION_DESCENT_2026-10-04.md`, section 9. |
| MUM-global: finite-cover route | `ArithCoh.Mumford.FiniteCover.mumDef_transport`, `ArithCoh.Mumford.FiniteCover.mumDef_benchmark_iff` | `f595789` | yes, bookkeeping | closed negatively in round 1: circular in degree `≥ 3` (`MUM_FINITE_COVER_TRANSPORT_2026-10-04.md`) |
| Line-level infrastructure | lattice model: `ArithCoh.Mumford.IsLineLattice`, `powLattice`, `tensorLattice`, `dualLattice`, `sectionOrd`, `divisorLine`, `isLineLattice_of_isLattice`, `isLineLattice_detIdeal` | this branch, `c46085b` | lattice model: yes. Geometric lines: **no** | λ line (Sparkie S6, obligation 2), Deligne pairing line, `⟨c₂(T_π)⟩` line, canonical generic identifications |
| DRR | — | — | **no** | VAR2 + MUM |

## Dependency graph

```
determinant (class ✓, lattice model ✓, geometric λ line ✗)
  + SERRE (class: conditional ✓; canonical S6: partial)
  + CUBE  (CUBE-H ✓ class; GML step 1 ✓; GML 2–6 ✗ ⇒ CUBE-class ✗)
  → VAR2  (abstract deduction ✓; instantiation ✗)
  + MUM   (MUM-0 ✓ abstract; MUM-local ✓ local models;
           MUM-global: root descent ✓, generic-section descent ✓ from hypotheses,
                       inputs E-A, E-C, E-G, L ✗)
  → DRR   (✗)
```

Arrows backed by checked theorems:
- **Backed:**
  - the abstract deductions `relative_drr` (VAR) and `mum_zero` (MUM-0);
  - "integral `N`-th power + generic section ⇒ integral isomorphism"
    (`mumford_generic_section_descent`).
- **Not backed:**
  - "CUBE → VAR2": CUBE-class is missing;
  - "SERRE → VAR2": the canonical, unconditional SERRE is missing;
  - "MUM": the four inputs E-A, E-C, E-G, L of the generic-section descent are not formalized;
  - every geometric line-level arrow.

## Where each piece lives

- **This branch** (`claude/mum-global-generic-section-20261004`):
  - everything of `claude/mum-global-finite-cover-20261004`: determinant classes and the class-level
    conditional SERRE (merged from iteration-9), finiteness and amplitude, CUBE-H and insertion, GML
    step 1, VAR and MUM-0 (abstract), MUM-local, and the finite-cover bookkeeping;
  - the generic-section descent: `RootDescent.lean`, `GenericLine.lean`, `GlobalMumford.lean`,
    `GenericSectionAudit.lean`.
- **`iteration-10-sparkie-s6-serre-lambda` at `1f175aa`:** the canonical SERRE-λ work. It is in
  progress; its own status document lists the codifferent trace square, the canonical integral
  determinant-line map and finite-model coherence as remaining. This branch forked from it at
  `f8cd9e6`, and later Sparkie commits are not merged here.

## What is open

Sparkie's canonical SERRE-λ is **not** the only unfinished independent piece. Also open:
1. **MUM-global.** The descent from an integral `N`-th power to the first power is checked. Open are
   exactly its inputs:
   - (E-A) EFiM's integral power theorem for `π`, with `⟨c₂(T_π)⟩`;
   - (E-C) EFiM's comparison with Deligne, which uses the units of `ℳ_{g,n}/ℤ`. It concerns smooth
     curves only.
   - (E-G) Deligne's smooth isomorphism. It concerns smooth curves only.
   - (L) the lines as lattices.

   The exit condition reached is PARTIAL SUCCESS. The generic smooth normalisation (E-C, E-G) is
   **not** the only unformalized input: (E-A) is also external.
2. **GML steps 2–6, then CUBE-class.** This is Claude-side work, unblocked by GML step 1.
3. **Line-level infrastructure.** Realise the determinant of cohomology, the pairing and the `c₂`
   lines in the lattice model. The λ line is Sparkie's S6 obligation 2.
4. **Instantiating VAR2.** This needs items 2 and 3 and canonical SERRE.

Per the round's instructions, GML steps 2–6 were not resumed, because MUM is not constructed. They
remain the next Claude-side item once the owner decides how the inputs E-A, E-C and E-G are to be
supplied.
