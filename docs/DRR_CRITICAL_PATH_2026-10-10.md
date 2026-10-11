# Deligne–Riemann–Roch: minimal critical path (10 October 2026)

**Project:** `ChangweiZhou/arithmetic-cohomology`.  
**Working branch:** `claude/drr-gap-attack-20261010` — never push these drafts directly to `main`.  
**Reassessment baseline:** accepted `main@94ca3108e50525d8c93d544478836eb3783c6dc5`.  
**Status standard:** a source declaration, a successfully typechecked theorem, and a geometric hypothesis discharged for the actual arithmetic surface are **three different facts**.

## 0. The frozen target, not a weakened replacement

For a regular, projective, flat arithmetic surface `π : X → Spec 𝓞_K` with the necessary lci/dualizing data, and **each** invertible sheaf `L`, prove a *canonical metrized-line isomorphism* with compatible base change and Koszul signs:

```text
λπ(L)^12  ≃  O(Δπ) ⊗ ⟨ωπ, ωπ⟩ ⊗ ⟨L, L ⊗ ωπ⁻¹⟩^6.
```

The discriminant term and exponent **+6** are frozen in
`docs/DRR_STAGE1_CONSTITUTION.md`. For smooth families `Δπ = 0`.
A Picard-class identity, a conditional isomorphism, a formula only for
horizontal twists, or a one-generator Quillen metric model is **not**
the final theorem. In particular a rationalized Picard equality
over `Spec 𝓞_K` is too weak.

The following intermediate milestone IS worth finishing first:

```text
MUM-int: λπ(O_X)^12 ≃ O(Δπ) ⊗ ⟨ωπ, ωπ⟩
```

as an **actual integral line isomorphism**, not merely a class equation
or a hypothesis called `MumfordIso`.

## 1. Dependency DAG

```mermaid
flowchart TD
  A["Accepted: S4/S6 determinant, geometric Serre,
CUBE along horizontal twists, relativeRR_up/down"] --> B
  B["CP1: construct actual generic Mumford comparison section μ_K
on determinant/Deligne generic fibres"] --> D
  C["CP2: compute ord_v(μ_K) = δ_v for every finite prime;
prove correct Δ multiplicities and gluing"] --> D
  D["CP3: actual integral corrected Mumford isomorphism;
local orders ⇒ global generator"] --> F
  E["CP4: VAR1/VAR2 for arbitrary invertible L,
canonical pairing, signs and base-change coherence"] --> F
  F["CP5: canonical integral algebraic DRR for every L"] --> I
  G["CP6: actual determinant-line GAGA and Quillen metric;
Bott–Chern anomaly, spectral constants"] --> I
  I["FINAL: genuine canonical metrized DRR isometry"]
```

CP1–CP3 are the next **single primary workstream**.
CP4 and CP6 can reuse existing audited modules but should not trigger
new broad infrastructure while CP1–CP3 are unresolved.

## 2. Accepted substrate — do not rebuild

| Accepted or established source | What it actually supplies | What it does NOT supply |
| --- | --- | --- |
| `DRR.HorizontalIteration.RelativeRR` | `relativeRR_up/down` for actual repeated horizontal Cartier twists with geometric Serre/adjunction | All line bundles, absolute Mumford normalization, metrized isometry |
| `DRR.HorizontalIteration.AbsoluteReduction` | Absolute formulas **given** `λ(O)^12 = κ Δ` in `Pic 𝓞_K` | A proof of that normalization |
| `DRR.Divisor.CurveCrossEffect`, `DRR.PairingMaps` | Actual geometric norm/cross-effect calculations and pairing map coherence in covered cases | General arbitrary-line CUBE/VAR with all gluing |
| `SerreLambda.CommonCechFiniteModel`, S4/S6 and `DRR.ModuleDet` | Actual finite-model cohomology comparisons, determinant classes and quasi-isomorphism calculus | Canonical global Mumford line comparison |
| `Mumford.GenericLine`, `Mumford.GlobalMumford`, `Mumford.RootDescent` | Integral fractional-line theory; finite-prime order test; generic-section descent; node-correction bookkeeping | The geometric generic Mumford section μ_K and its actual valuations |
| `Mumford.NodeCotangentDefect`, `Mumford.SemistableBookkeeping` | Actual local nodal cotangent defect and parts of discriminant bookkeeping | Full semistable global gluing and arbitrary lci conductor identification |
| `Archimedean.GagaSerreTranspose` | **Kernel-checked** inverse-transpose formula for the actual H¹ GAGA map, conditional on perfect Serre pairings/naturality and dual H⁰ comparison | Unconditional GAGA |
| accepted heat/zeta/Wentworth modules | Extensive genuine spectral calculations | Metric identification on actual cohomological determinant and Bott–Chern/Deligne isometry |

Evidence: [GAGA transpose CI 38094868830](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38094868830) passed **8,289 Lean jobs**, and each of the three audited endpoints has exactly
`[propext, Classical.choice, Quot.sound]`.

Historical `docs/DRR/GAP_MAP_2026-10-10.md` and
`DRR_MUMFORD_ROUTE_AUDIT.md` remain useful **source audits**,
not authority to assume their desired statements.

## 3. CP1–CP3: local-to-global integral Mumford — primary route

### CP1. Construct the original generic section (real geometric producer)

Starting with the original curve and actual finite determinant models,
construct the **canonical generic Mumford section** `μ_K` (correct
orientation, functoriality and sign) of the generic fibre of

```text
  M' = λ(O_X)^12 ⊗ ⟨ω_X, ω_X⟩⁻¹.
```

No field named `hMumford`, no arbitrary generic-fibre vector-space
equivalence, and no dictionary field that already says the theorem.
It must be the original geometric map, not a comparison between
unrelated arbitrarily chosen models.

**Exit:** a Lean definition of the generic map with nonvanishing,
source/target identities and naturality (subject only to the
original curve hypotheses). This is **open**. Specialized elliptic or
hyperelliptic fixtures are regressions, not a general proof.

### CP2. Compute the actual finite local orders of that same section

Prove for *every* height-one prime `v`:

```text
  sectionOrd μ_K at v = δ_v.
```

For regular semistable nodes, reuse
`Mumford.NodeCotangentDefect` and
`Mumford.SemistableBookkeeping`, including thickness, residue degree,
gluing and the **same normalization** used at CP1.
The local node calculation alone does not establish this global
comparison. For the frozen general lci target, the correction must be
identified with the actual localised cotangent/Todd defect, with
multiplicities; semistable-only proofs do not close general DRR.

**Exit:** one theorem about the *actual CP1 section* and the *actual
CP2 discriminant*, not a constructor of an abstract
`MumfordLocalOrderData` field asserting the equation.
This is **open**.

### CP3. Recover the integral canonical comparison with NO extra
global or 2-primary hypothesis

The existing `Mumford.GlobalMumford.sectionOrd_mumford_correction`
proves `ord_v(μ_corrected)=ord_v(μ_K)-δ_v`.
`Mumford.GenericLine.eq_span_iff_forall_sectionOrd_eq_zero` then
upgrades all-zero orders to an *actual integral generator*.

New branch source:
`RequestProject/Mumford/CriticalPathLocalGlobal.lean`

This file constructs:

- `correctedMumfordLine` and its explicit original generic section;
- the literal order relation and corrected integral-lattice criterion;
- `correctedMumfordTrivialization`, an **R-linear equivalence** to R,
  which uses the chosen section, not just a Picard-class equality.

A seven-endpoint kernel audit is in
`RequestProject/Mumford/CriticalPathLocalGlobalAudit.lean`;
the focused job is
[DRR critical-path Mumford local/global CI](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/workflows/drr-critical-mumford-local-global.yml).

**Exit:** Lean success plus a real geometric instantiation of CP1+CP2
for the frozen surface. At present the general theorem source is
committed and **CI unconfirmed**; CP1 and CP2 are not proved.

#### Bounded fallback: generic powered comparison

If direct local-order geometry is blocked, the already accepted
`Mumford.GlobalMumford.mumford_generic_section_descent`
requires **one** genuine `N>0` integral powered map whose generic
restriction equals `u·μ_K^{⊗N}` for an actual unit `u∈𝓞_Kˣ`.
It then produces the original integral map.
Do not concurrently build general `OddMumfordDatum`,
`MumfordTwoPrimary` and all moduli-space infrastructure as
uncoordinated parallel alternatives. Choose this fallback only
after identifying why CP2 cannot be completed directly.

## 4. CP4–CP5: full arbitrary-line integral DRR

CP4 must use the *original locally rank-one sheaves* and the same
chosen determinants and pairings; it is **not** the abstract
`Lattice/DeligneRR` shadow.

Define `q(L)=λ(L)⊗λ(O)⁻¹` and the genuine determinant
cross-effect `b(L,M)`. Establish the actual line-level,
base-change-coherent CUBE and Serre symmetry needed to prove

```text
VAR1: q(L)^2 ≃ ⟨L, L⊗ω⁻¹⟩
VAR2: λ(L)^12 ≃ λ(O)^12 ⊗ ⟨L, L⊗ω⁻¹⟩^6
```

for every invertible `L`, not only those generated by an iterated
horizontal divisor. Preserve Koszul symmetry and model-independence.

Then CP3 and VAR2 give the frozen algebraic DRR.

**Exit:** one unconditional Lean theorem providing the actual canonical
integral isomorphism for every `L`, including the original
discriminant correction, with its coherence obligations discharged.
This remains **open**.

## 5. CP6: only the analytic and GAGA fragment needed for isometry

Once CP5 supplies the *actual* algebraic comparison, identify the
specific integral S6 determinant line with the holomorphic/Dolbeault
cohomological determinant of that curve. Reuse the compiled
`GagaSerreTranspose` and existing finite H⁰/H¹/spectral modules;
prove the remaining geometric pairing trace compatibility and
dual-H⁰ algebraization only for the coefficients actually present
in DRR.

Attach **the true Quillen norm** to this determinant; do not
substitute the model one-generator metric or a free anomaly scalar.
Establish the required Bott–Chern formula and the
Deligne/Faltings/Wentworth/2π constant in the frozen conventions.

**Exit:** the exact CP5 canonical comparison has norm one with the
specified metrics and base-change rules. This remains **open**.

## 6. Explicit stop/defer list

Not on the critical path unless a specific producer proves indispensable:

- full Serre GAGA for every coherent sheaf or all cohomological degrees;
- a general equivalence of fraction-field models for every finite
  module (use `K` consistently along the actual determinant route;
  settle only the specific S4 instance if unavoidable);
- general Mumford moduli, generic virtual-category/line-distribution
  infrastructure or all-dimensional Riemann–Roch;
- broad new analytic/zeta/Wentworth parameter families unrelated
  to the exact Quillen metric attached in CP6;
- Parshin/Prym/genus-three/BMY experiments and special curves as
  substitutes for the general statement;
- additional conditional `*Data` wrappers whose fields restate
  the missing Mumford, comparison or isometry theorem.

Keep already committed proof files, but stop enlarging them without
an incoming edge to CP1–CP6.

## 7. Integrity and execution rule

Each iteration must report one of:

1. **Verified theorem:** exact commit, Lean build receipt, and
   transitive axiom audit with only `propext`, `Classical.choice`,
   `Quot.sound`.
2. **Source candidate:** exact branch/commit and focused CI run, with
   unproved requirements listed individually.
3. **Mathematical obstruction:** the precise failed lemma, any
   counterexample, and why a revised route is required.

Use `sorry`/`admit`/`axiom`/`unsafe`/tautological target-data
nowhere. Do not infer validity from absent proof escapes; compiler
success and actual geometric instantiation are both required.

**Next strictly ordered work:** (i) compile
`CriticalPathLocalGlobalAudit`; (ii) identify and formalize CP1
generic μ_K using only accepted determinant/Deligne sources;
(iii) prove CP2 local orders from nodal/cotangent geometry; only then
( iv) instantiate CP3 and move to arbitrary-L variation.


## 8. Focused CP1 iteration: exact geometric λ(O) → λ(ω) factor

**New source (current working branch)**:
`RequestProject/Mumford/CriticalPathUnitSerre.lean`;
`RequestProject/Mumford/CriticalPathUnitSerreAudit.lean`.

This is a genuine producer substep, not a new Mumford-data interface.
The project already has:

```lean
SerreLambda.SERRE_lambda C O hO :
    arithmeticLambdaLine C O hO ≃ₗ[𝓞 K]
      arithmeticLambdaLine C (arithmeticSerreTarget C O hO) _

HorizontalIteration.serreUnitIso C :
    arithmeticSerreTarget C O hO ≅ (omegaLine C).sheaf

SerreLambda.arithmeticLambdaIsoMap C ... (serreUnitIso C)
```

Their *literal composition* yields
`CriticalPath.unitSerreLambdaEquiv C`:

```text
  arithmeticLambdaLine(C, O_X) ≃ₗ[O_K] arithmeticLambdaLine(C, ω_X).
```

The first map comes from the actual chosen-embedding geometric residue
trace and S4/S6 determinant model; the second is induced by the actual
sheaf adjunction iso. It is **integral, not only a class equality**.
It discharges the Hodge/dualizing identification actually needed
when specifying the CP1 generic Mumford comparison's source.

**It is not the generic Mumford μ_K.** Neither the
`TensorDeterminantCharacter.tensorDeterminantRatioEquiv` (a correct,
basis-independent finite-dimensional tensor-kernel map) nor this Serre
line map yields a canonical isomorphism from
`λ(O_X)^{⊗12}` to `⟨ω_X,ω_X⟩`. That requires the **specific**
geometric determinant-to-Deligne pairing normalization on the smooth
generic fibre. We must construct it rather than compose unspecified
isomorphisms of 1-dimensional vector spaces or import an unexplained
`MumfordIso`.

The real CP1 completion test is therefore:

1. On the smooth generic fibre, construct a nonzero canonical section
   of `λ(O)^{⊗12} ⊗ ⟨ω,ω⟩^∨`, using the actual cohomology
   determinant and actual norm-defined Deligne pairing (not a
   freely chosen `K`-linear equivalence);
2. show invariance under the S4/S6 model, covering and
   rational-section choices with exactly the Koszul sign convention,
   and compatibility with the `SERRE_lambda` normalization;
3. verify the generic map is compatible with base change and is the
   *same* μ whose order is computed in CP2.

The new `CriticalPathUnitSerreAudit` has a dedicated
[focused CI](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/workflows/drr-critical-unit-serre.yml).
Its typechecking outcome must be checked; source existence is
not a kernel receipt.

## 9. Local-to-global CI diagnostics and repair

[First CP3 run](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38098013585)
failed at `CriticalPathLocalGlobal.lean:70`: Lean could not infer
the scalar field in `correctedMumfordSection μ ≠ 0`; subsequent
unknown-identifier errors were consequences. A first repair specified
the scalar at `tmul_ne_zero_of_ne_zero`, but the
[next run](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38098318434)
identified the same ambiguity **in the theorem's type**.
The corrected source now explicitly writes
`correctedMumfordSection (K := K) μ` throughout the
dependent statements. Verification continues at
[run 38098456036](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38098456036).
Do not mark CP3 kernel-verified without that receipt.

## 10. Additional accepted substrate correction

`RequestProject.DRR.HorizontalCube.RelativeRR` already contains
`relativeRR_of_horizontalPresentation`,
`relativeRR_tensor_of_horizontalPresentation`,
`relativeRR_word` and `relativeRR_word_background`.
Thus CP4 does **not** need to rebuild finite signed horizontal
presentations or relative CUBE; the remaining CP4 problem is
the general arbitrary invertible sheaf outside the currently
established horizontal-presentation class, including the required
canonical line maps and coherence. Use this sharper frontier
in every subsequent roadmap update.
