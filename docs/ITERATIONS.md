# Arithmetic cohomology: checked iterations

The long-term goal is the manuscript's Stages I, II and III. A completed local
build is not a semantic comparator pass and does not discharge theorem hypotheses.
The delivered archive contained no comparator harness. The subsequently requested
checker is the official Lean comparator (see `COMPARATOR.md`); exact independent
challenge statements and a supported hardened runner are still being prepared.
The immediate mathematical target is specified in `ROUND4E_SPEC.md`.
The manuscript also refers to `arithmetic_cohomology_checks.py` and its JSON output;
those files were not included in this archive.

## Baseline: Aristotle Round 4D

The source snapshot is preserved by its import commit and the SHA-256 manifest in
`aristotle-source-manifest.json`. The original reports and `AXIOM_AUDIT.txt` are
upstream evidence, not a substitute for a fresh run. Dependencies remain pinned to
Lean 4.28.0 and Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

### What the supplied statements establish

- A finite-projective, base-ring-linear model framework, actual derived sheaf
  cohomology in degrees 0 and 1, and model-independent compact-cone duality
- The projective-line family over rings of integers, with the codifferent and
  complementary **discrete** sheaf-cohomology target
- Finite lattice, theta, positivity, strictness and local calculations, with the
  hypotheses and scope documented in their Lean statements

### What is still required for end-to-end claims

- **Stage I / C7:** derive `Module.Finite (𝓞 K) (HR φ L j)` for `j = 0, 1`
  from the stated proper-curve and line-bundle geometry. Passing those modules in
  as hypotheses does not solve C7. Properness currently supplies separatedness;
  relative dimension one is not used in the current principal endpoint
- **Stage I / geometric duality:** identify the reversed codifferent-dual model
  with a model for the actual dualizing-line twist on general curves. Abstract
  two-term duality alone does not do this
- **Stage I / DRR:** build the determinant/Picard-groupoid and metrized comparison
  inputs. `relative_drr` and `absolute_drr_degree` currently prove algebraic or
  numerical deductions from quadraticity, Serre symmetry and Mumford input;
  they are not independent constructions of those geometric inputs
- **Stage II:** connect each promised partial Yuan–Zhang feature to the actual
  geometric objects and retain its exact hypotheses. The manuscript expressly
  does not claim the entire adelic theory or the sharp effective inequality
- **Stage III:** construct the genuine localization map and fixed Hodge/harmonic
  filtration, then prove the integral lifting/strictness and ambient supported
  size estimates. Existing D.18–D.19 sufficient inequalities assume the relevant
  geometric inputs; assigning an induced filtration does not prove the comparison

## Iteration order and exit gates

1. **Intake and reproducibility.** Preserve source provenance; rebuild every
   project module at pinned dependencies; regenerate the listed axiom audit;
   validate all reported receipts; inventory exact comparator inputs
2. **Round 4E-A: explicit finiteness boundary and projective-line calibration.**
   Expose the base-ring-linear finite/free calculations for actual `HR` on `P¹`,
   with O(0), O(-1), O(-2), O(2), O(-4) checks. Show that finite projective model
   existence really implies cohomology finiteness. This is a calibration slice,
   **not** the general proper-cohomology theorem
3. **Round 4E-B: proper-cohomology finiteness.** Choose a proved geometric route
   (projective finiteness followed by the needed proper reduction, or another
   justified route), formalize it, and discharge both C7 hypotheses without
   replacing actual sheaf cohomology by a custom definition
4. **Round 5: general relative duality.** Construct the dualizing object and the
   comparison to the reversed dual, including torsion, naturality and metric
   compatibility. Retain projective-line and nontrivial model-change regressions
5. **Stage I determinant and metric closure.** Connect the theory to DRR at the
   requested geometric level. Audit every F.01–F.03 input and label external
   assumptions separately until discharged
6. **Stage II geometric features.** Advance one manuscript register item at a
   time, with concrete examples and exact endpoint/dependency receipts
7. **Stage III localization.** Construct first, then prove quantitative filtered
   comparison and ambient bounds on that construction. Preserve the existing
   no-go and shear counterexamples as negative tests

Each checked iteration records the exact source commit, toolchain/lockfile,
commands, return codes, theorem types, axiom sets and unresolved obligations.
Run the user's unmodified comparator against the exact checked commit once its
contract is available. No iteration is labelled comparator-passing before that run.

## Non-negotiable verification rules

- No `sorry`, `admit`, user axioms, `unsafe`, `implemented_by`, `native_decide`, or
  disabled kernel checking in project proof sources
- Keep torsion and `𝓞_K`-linearity; do not substitute rank counts for isomorphisms
- Do not weaken statements, move needed conclusions into structure fields, or
  change test expectations to obtain a passing label
- Ordinary Lean axioms `propext`, `Classical.choice`, `Quot.sound` are the explicit
  allowed axiom set for audited endpoints
- Fresh build, explicit axiom receipts and semantic comparator are separate gates
