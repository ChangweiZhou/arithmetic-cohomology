# GAGA and Mumford absolute-DRR bridge — 2026-10-10

## Reconciliation and exact-source verification (iteration 3)

**Main reuse:** the working branch was merged with accepted `main@7a165ed5267`
at `2ff50760517`, preserving all new source and audits, while taking the
newer compiler-verified versions of
`RequestProject/Archimedean/GagaFiniteRankBridge.lean` and
`RequestProject/DRR/MumfordAbsoluteBridge.lean`. The *working branch*
was updated; `main` was not changed by this iteration.

**Verified subset:** `main@e8c6db2846b` contains the accepted GAGA/Mumford
proof repairs, with exact-source certificate
`docs/Integration/DRR_ZETA_WENTWORTH_GAGA_MERGE_2026-10-10.verification.json`:
9,154 Lake jobs passed, 40 audited declarations, axioms only
`propext`, `Classical.choice`, `Quot.sound`. Its GAGA theorem is the
actual-map **finite-rank criterion conditional on rank equality**.
Its Mumford theorem is the **Picard normalization conditional on the
moduli-to-curve dictionary and global Mumford powered/odd inputs**.

**New source not yet accepted:** `GagaSerreDualityBridge`,
`GagaDeterminantTransport`, `MumfordCechBridge` and
`MumfordCechQuasiIsoBridge`. These files are committed but require
successful Lean CI and standard-axiom receipts. Their intended mathematical
inputs are stated explicitly; they cannot be used as unconditional GAGA,
integral Mumford or Quillen isometry theorems.

**Targeted correction:** `MumfordCechBridge` now opens the accepted
`DRR.Divisor` namespace, following the verified Mumford absolute bridge's
repair. It is a source-level correction pending a compiler receipt.

**Next genuine geometry:** prove the algebraic/analytic Serre perfect-pairing
naturality square; construct the finite-model-to-geometric Hodge
quasi-isomorphism and prove the Picard comparison; establish global Mumford
powered and odd-exponent data. Those steps are not discharged by any of the
conditional wrappers.

---

**Branch:** `claude/drr-gap-attack-20261010` (do not apply directly to `main`).
**Status:** source committed; no successful Lean build receipt at the time of this
note. GitHub Actions run 38091864040 failed on both its initial attempt and a
retry. The latest job reports `runner_id=0`, an empty `runner_name`,
no job steps, and unavailable logs (`BlobNotFound`). This is a failure
**before a usable Lean check**, not a Lean typechecking receipt.

## 1. External source audit before implementation

We searched published Lean/mathlib implementations of Serre GAGA,
comparison of coherent sheaf cohomology, Knudsen–Mumford determinant
functors, and the moduli Mumford isomorphism.

* Mathlib already supplies the essential finite-dimensional upgrade:
  `LinearEquiv.ofInjectiveOfFinrankEq` and
  `LinearEquiv.coe_ofInjectiveOfFinrankEq`. Documentation:
  https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/FiniteDimensional/Basic.html
* The `CBirkbeck/EGAI` project is still scaffolding, not a drop-in
  proof of Serre GAGA:
  https://github.com/CBirkbeck/EGAI
* No existing, compatible complete GAGA/Mumford isomorphism
  implementation was identified by this search. An absence of search
  results does not prove an implementation does not exist.

Prefer the repository's **actual** analytic construction rather than a
separate model of GAGA:
`ComplexFibreAlgebraicAnalyticCohomologyScalars` provides the complex
linear evaluation map; `ComplexFibreAlgebraicAnalyticH0` proves
H0 injectivity; `ComplexFibreFiniteHolomorphicH0` and
`ComplexFibreDolbeaultFiniteH1` prove analytic finiteness.

## 2. New formalized interface: the actual GAGA map

File: `RequestProject/Archimedean/GagaFiniteRankBridge.lean`

* `gagaH0LinearEquivOfFinrank`: given `LocallyRankOne L` and the
  actual finite chart/metric witnesses, the pre-existing evaluation
  map becomes a linear equivalence if the intrinsic algebraic and
  holomorphic **H0 finranks agree**. Injectivity and target finiteness
  are *proved inputs* in imported modules. The map is not chosen by a basis.
* `gagaH0LinearEquivOfFinrank_apply`: equality with the original
  `m5GagaComparisonMap`.
* `gagaH0_surjective_of_finrank`: the same as an explicit surjectivity
  theorem for the original map.
* `gagaH1LinearEquivOfFinrank`: given **both** an independent H1
  injectivity theorem and equal H1 finranks, the actual H1 map is an
  equivalence. H1 analytic finiteness is already proved elsewhere.
* `gagaH1LinearEquivOfFinrank_apply`: preserves the original map.
* `gagaComparisonDataOfFinranks`: constructs the existing
  `GagaComparisonData` from H0/H1 dimension identities and actual
  H1 injectivity. H0 and H1 surjectivity are derived, not assumed.

**Still open:** prove the H0/H1 dimension equalities for actual
coherent sheaf cohomology from geometric Riemann–Roch/Serre duality
without circular use of DRR; independently prove H1 injectivity.
GAGA equivs are not available unconditionally. Nothing here asserts
archimedean norm or determinant comparisons.

## 3. New formalized interface: Mumford normalization to absolute DRR

File: `RequestProject/DRR/MumfordAbsoluteBridge.lean`

* `picard_normalization_of_system_triviality`: in the actual
  `CommRing.Pic R` group, a trivial
  `hodge^12 * deligne⁻¹ * discriminant⁻¹` system implies
  `hodge^12 = deligne * discriminant` exactly (no rationalization).
* `curve_normalization_of_system_triviality`: transfers this to
  `(unitLine C).lambda C ^12 = kappa * delta`, using three
  explicit family-to-curve **identification equations**.
* `curve_normalization_of_global_mumford`: uses the original
  `Moduli.MumfordGlue.global_mumford_comparison` and its actual
  `MumfordDictionary`, `MumfordTwoPrimary` and
  `OddMumfordDatum` premises. It no longer re-asks for the desired
  arithmetic Picard relation.
* `absoluteRR_up_of_global_mumford` and
  `absoluteRR_down_of_global_mumford`: compose that relation
  with the existing, geometrically proved horizontal-twist
  `HorizontalIteration.absoluteRR_up_of_mumford` and
  `absoluteRR_down_of_mumford` respectively.

**Still open:** the actual geometric `MumfordDictionary` from
Mumford moduli bundles to arithmetic curve classes, plus
`MumfordTwoPrimary`, `OddMumfordDatum`, and a canonical
global Mumford section. In particular, the system-level
`Trivialization` is pointwise by definition and does not yet carry
base-change naturality. This file does not fill that gap.

No metric isometry, Quillen torsion formula, or integral
canonical line isomorphism is derived by Picard-class algebra.
The DRR exponent of the horizontal term is **+6**; the discriminant
has sign **+1**.

## 4. Verification and regression gates

* Axiom-print module: `RequestProject/DRR/GagaMumfordBridgeAudit.lean`.
* Workflow: `.github/workflows/drr-gaga-mumford-bridge.yml`
  compiles that exact module via
  `lake build --no-cache RequestProject.DRR.GagaMumfordBridgeAudit`
  and rejects `sorry` and `admit` in the new proof files.
* To verify in a clean local checkout on the working branch:
  ```bash
  lake exe cache get
  lake build --no-cache RequestProject.DRR.GagaMumfordBridgeAudit
  lake env lean RequestProject/DRR/GagaMumfordBridgeAudit.lean
  ```
* **No success has been recorded yet.** Both the initial Actions attempt and a retry failed without allocating
  a runner (`runner_id=0`, `steps=[]`); the job log was missing
  (`BlobNotFound`). This does not diagnose the Lean source.
  A successful typecheck is required before any theorem is labeled
  "machine-verified" in a final status report.

## 5. Dependency-safe next obligations

1. Prove actual H0 equality-of-finranks from a *noncircular* curve
   Riemann–Roch/duality chain.
2. Construct H1 injectivity separately, then prove its finrank equality
   to instantiate `gagaComparisonDataOfFinranks`.
3. For an actual stable arithmetic family, construct the three
   moduli-to-Picard identifications and the powered Mumford data,
   including the odd-exponent generator with integral units.
4. Only after the canonical line identification is constructed should
   the Quillen/Faltings metric comparison be connected to the arithmetic
   isometry stream.

**Audit principle:** no `axiom`, `sorry`, or invented basis is used
to claim either deep theorem; any unproved condition is visible in
a theorem parameter and remains on the dependency ledger.


## 6. Iteration 2: Serre-dual GAGA and concrete Hodge determinant (2026-10-10)

New Lean modules:
* `RequestProject/Archimedean/GagaSerreDualityBridge.lean`
* `RequestProject/DRR/MumfordCechBridge.lean`

### 6.1 Degree-one GAGA without a free H¹ hypothesis

The generic lemma `serrePairing_naturality_h1_bijective` considers actual
linear maps `f0 : A0 →ₗ[ℂ] B0` and `f1 : A1 →ₗ[ℂ] B1`, two perfect
Serre duality maps

```text
algPair : A1 ≃ₗ[ℂ] Dual ℂ A0
anPair  : B1 ≃ₗ[ℂ] Dual ℂ B0
```

and the single pairing naturality square

```text
algPair x a = anPair (f1 x) (f0 a).
```

If `f0` is surjective, the lemma proves `f1` bijective using the
linear-algebra argument directly, without `FiniteDimensional` for H¹:
- Injectivity: `f1 x = f1 y` forces `algPair x = algPair y`
  by naturality, hence `x = y`.
- Surjectivity: for `y : B1`, define
  `x = algPair.symm ((anPair y).comp f0)`. The pairings of
  `f1 x` and `y` agree on the **entire** `B0` because `f0`
  is onto; injectivity of `anPair` gives `f1 x = y`.

`SerreGagaPairingData C σ hSmooth L Ldual` instantiates the pairings
on real sheaf cohomology, with `Ldual` intended to be
`ω ⊗ L⁻¹` and **with the actual existing evaluation-derived maps**.

`gagaH1_bijective_of_serre` obtains the required H⁰ surjectivity
for `Ldual` from `gagaH0_surjective_of_finrank`: the latter reuses
the existing injectivity of algebraic evaluation and analytic
finite-dimensionality. Thus H¹ algebraization reduces to geometric
H⁰ rank equality for the dual coefficient, existence of both
perfect Serre pairings, and the naturality square; **no independent
H¹ rank equality or H¹ injectivity remains**.

`gagaComparisonDataOfSerre` finally supplies the legacy GAGA
interface from H⁰ rank comparisons for `L` and `Ldual` and
Serre pairing naturality.

**Open geometry:** construct the actual algebraic Serre trace pairing
and its analytic Hodge/Dolbeault counterpart, and prove that algebraic
evaluation commutes with cup product/trace. Neither perfectness nor
naturality is supplied by this file. Independently prove H⁰ rank
equalities without appealing to the desired full DRR conclusion.

### 6.2 The Hodge class comes from an actual Čech model

`MumfordCechBridge.curve_hodge_identification_of_cech` uses
`Moduli.hodgeSystem_bundle_dedekind` to prove that the moduli Hodge
class specializes to `detComplexClass (inp.cech F)` on
`Spec(𝓞 K)`. The sole model-comparison assumption is now the exact
equality

```text
detComplexClass (inp.cech F) =
  (unitLine C.toProjectiveFlatRelativeCurve).lambda
    C.toProjectiveFlatRelativeCurve
```

rather than an unexplained equality between Hodge and DRR classes.
`curve_normalization_of_cech_global_mumford` uses this alongside
the existing `global_mumford_comparison` and distinct geometric
Deligne/discriminant identifications. The up/down theorems compose it
with the pre-existing horizontal absolute DRR formulas.

**Open geometry:** construct the quasi-isomorphism comparing the
two-term Čech complex in `Moduli.DetCohomologyInput` to the actual
arithmetic S6 sheaf-cohomology model and show determinant-class
naturality. The powered Mumford and odd-exponent data, the
moduli-to-lattice dictionary, and the canonical line/metric comparison
are separate. Picard-class identities do not give an isometry.

### 6.3 CI and verification

The import-closure axiom audit now includes eight additional
`#print axioms` declarations and the exact CI workflow includes
all four new Lean proof modules. The earlier no-runner failure is
no longer the only evidence: [focused GitHub Actions
run 38092474564](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38092474564)
has actually allocated a runner and reached the Lean build step.

**At the time of this note, no successful build or axiom receipt has
yet been confirmed for iteration 2.** A running build is not a proof.


### 6.4 Actual cohomological determinant-line transport

The newly added `RequestProject/Archimedean/GagaDeterminantTransport.lean`
imports the EXISTING `RequestProject/FiniteHermitian/DeterminantMap`
instead of manufacturing a trivialization of each determinant line as
`ℂ`.

A single `GagaSerreDeterminantInput` packages the visible H⁰ rank
comparisons, locally rank-one coefficients, finite frame/metric
witnesses and `SerreGagaPairingData` (which **still requires**
two geometric perfectness results and the naturality square).

From those premises:
- `h0Equiv` and `h1Equiv` recover the actual evaluation-derived
  cohomology comparisons.
- `h0DolbeaultEquiv` and `h1DolbeaultEquiv` compose them with the
  ALREADY CONSTRUCTED complex-linear Dolbeault/sheaf isomorphisms.
- `gagaHolomorphicDeterminantEquiv` uses actual exterior powers and
  the inverse-dual degree-one factor
  `DetLine n m V W = (⋀^n V) ⊗ (⋀^m W)∨`.
- `gagaDolbeaultDeterminantEquiv` lands in the original Dolbeault
  H⁰/H¹ determinant line used by the archimedean stream.
- `gagaDolbeaultDeterminant_factorization` asserts the EXACT
  determinant-map commutative square by reusing the prior
  `FiniteHermitian.detLineMap_trans` theorem.

No metric or integral lattice is constructed in this file. The
strictly stronger, geometrically meaningful remaining targets are:
(1) instantiate the Serre pairings and their naturality;
(2) derive algebraic/analytic H⁰ dimension equality without using
DRR as input; (3) identify the integral determinant and its
Quillen metric with the actual algebraic-to-Dolbeault determinant
map. In particular, the older
`GagaComparison.AnalyticDetLine = ℂ` abstraction is **not** treated
as proof of this cohomological line identification.

**A successful Lean build for this additional file has not been
recorded at the time of writing.**


### 6.5 Refinement: require an actual two-term quasi-isomorphism

`RequestProject/DRR/MumfordCechQuasiIsoBridge.lean` now reuses
`Moduli.detComplexClass_of_qiso`, already proved in the repository.

For an actual model `M : Moduli.TwoTermComplex (𝓞 K)`, the input

```text
hqiso : (inp.cech F).qisoData M
```

is the bundled witness of genuine degree-zero and degree-one
chain maps, a projective target term, and a quasi-isomorphism of the
original two-term complexes. From this, we *derive*

```text
(hodgeSystem P inp).bundle F = detComplexClass M.
```

Only the genuinely different S4/S6 bridge
`detComplexClass M = (unitLine C).lambda C` remains separately named.
`curve_normalization_of_cech_quasi_iso` then feeds this class to
the existing conditional global Mumford comparison, with Deligne and
discriminant classes and their independent geometric inputs still
explicit.

Thus the source Čech comparison is now a **map-level quasi-isomorphism
obligation**, not a naked determinant-class equality. There is no
assertion that such a map has already been constructed for the stable
family.

At time of writing, this new module is **not yet CI-verified**.


## 7. Exact source-level handoff after iteration 2

The next **nonduplicative** Hodge-model task should combine the
already present declarations:

```text
Moduli.detComplexClass_of_qiso
    [moduli Cech two-term model ↔ an actual S4/S6 finite two-term model]
DRR.Divisor.modelLambdaClass_eq_sheafLambdaClass
    [S4 finite model ↔ actual sheaf-cohomology determinant]
DRR.HorizontalIteration.CurveLine.lambda
    [actual curveLambda of the structure sheaf]
```

The square-bracketed map-producing steps above are **not supplied** by
this bridge: the `Moduli.TwoTermComplex` model and S4
`FiniteProjectiveModel` are distinct object types, and the adapters,
term maps, quasi-isomorphism proofs, and chosen-frame independence
must be built explicitly. In particular one cannot simply use
`change` to identify the moduli determinant with `curveLambda`.
After that model comparison, instantiate the exact
`curve_normalization_of_cech_quasi_iso` theorem.

For GAGA, the corresponding concrete source diagram is:

```text
H¹_alg(L) → H¹_an(L)                [actual evaluation/Ext map]
   ↓ algebraic Serre pairing           ↓ analytic Serre pairing
Hom(H⁰_alg(Ldual), ℂ) ← Hom(H⁰_an(Ldual), ℂ)
                       [dual of actual H⁰ comparison]
```

Proving the pairings perfect and the square commutative is distinct
from proving H⁰ GAGA for `Ldual`; the new `gagaH1_bijective_of_serre`
then supplies H¹ bijectivity with no free H¹ assumption.

### CI split

Two independent focused checks are available on the working branch:
* [original GAGA/Mumford absolute bridge](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38092474564)
* [actual GAGA determinant and Mumford Čech quasi-isomorphism](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38093149484)

They each require successful compilation and printed kernel axioms
before acceptance. The runner allocation itself is not a certificate.


## 8. Iteration 3: actual S4 geometric determinant, no opaque Hodge class

New source and focused audit:

- `RequestProject/DRR/MumfordS4Determinant.lean`
- `RequestProject/DRR/MumfordS4ModuliModel.lean`
- `RequestProject/DRR/MumfordS4ModelAudit.lean`
- `.github/workflows/drr-mumford-s4-model.yml`

### 8.1 Genuine geometric-model determinant theorem

`MumfordS4Determinant.commonCech_modelLambda_eq_curveLambda`
takes the EXISTING projective-flat arithmetic curve `C`, a genuine locally
rank-one sheaf `L`, and any accepted S4 finite projective model `M` of
`SerreLambda.commonCechTruncation C L`.

It uses four PREEXISTING ACTUAL comparison maps and no new geometric
hypothesis:

1. `M.H0_equiv` and `M.H1_equiv`, induced by the genuine S4 model
   quasi-isomorphism with the ambient Čech truncation;
2. `SerreLambda.commonCechTruncationH0 C L` and
   `commonCechTruncationH1 C L hL`, induced by the original closed-immersion
   pushforward and sheaf-cohomology comparisons.

The two composites identify the **full** S4 kernel and cokernel with
`HR (baseHom C.f) L 0/1`. Applying the accepted
`DRR.modDet_congr`, `modelLambdaClass_eq_modelCohomology` and the
existing definition of `DRR.Divisor.curveLambda` yields:

```text
DRR.modelLambdaClass K M = DRR.Divisor.curveLambda C L hL
```

This is a genuine theorem attempt with no `hModel`, GAGA, Mumford or
Quillen hypothesis. The specialized theorem applies it to
`SerreLambda.commonCechFiniteModel C L hL`, whose existence was already
proved.

### 8.2 Exactly where the moduli normalization still differs

`MumfordS4ModuliModel.ofFiniteProjectiveModel` makes the **same** S4
projective modules and differential into the *actual*
`Moduli.TwoTermComplex`; `ofFiniteProjectiveModel_d` verifies literal
differential identity, without replacing it by a mock model.

`detComplexClass_ofFiniteProjectiveModel` identifies the resulting
moduli determinant with `DRR.modelLambdaClass (FractionRing R) M`.
`commonCech_moduli_det_eq_sheafDet` uses the same S4 kernel/cokernel
maps to express that determinant in terms of actual geometric H⁰/H¹,
including torsion.

**Exact residual mismatch:** `Moduli.detComplexClass` is defined using
`FractionRing (𝓞 K)`, whereas `DRR.Divisor.curveLambda` uses `K`.
Mathlib's `FractionRing.algEquiv (𝓞 K) K` provides the canonical
`𝓞 K`-algebra equivalence, but the present project does not yet prove
that its `stClass/modDet` Picard representations are invariant under
this change of fractional-field model. That is a **separate class
transport theorem**, not definitional equality.

The other independent gap is the actual chain map (with a quasi-isomorphism
proof) from the arbitrarily supplied `Moduli.DetCohomologyInput.cech F`
to the explicitly constructed S4 model. The existing
`Moduli.DetCohomologyInput` structure has a `cech` term but no
required witness that this term computes derived pushforward, so a
proof from that structure *alone* would be invalid. A coherent geometric
realization field or direct construction from the actual stable family
is required; do not assert the comparison from authority.

### 8.3 Verification boundary

[Focused S4 Actions run](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38094561843)
builds `RequestProject.DRR.MumfordS4ModelAudit` and prints kernel axioms.
A runner has begun compilation, but **no green result has been inspected**
at the time of this report. The two earlier pending GAGA/Mumford runs
remain separate. Source absence of `sorry` does not imply kernel
acceptance.

**No canonical Mumford line identification, base-change naturality,
Deligne metric, global Mumford normalization or Quillen isometry has
been deduced by this S4 class comparison.**


## 9. Iteration 4: canonical Serre inverse-transpose description of GAGA H¹

Files:
- `RequestProject/Archimedean/GagaSerreTranspose.lean`
- `RequestProject/Archimedean/GagaSerreTransposeAudit.lean`
- `.github/workflows/drr-gaga-serre-transpose.yml`

The GAGA/Serre stream previously derived H¹ bijectivity from
(a) H⁰ algebraization for the Serre dual coefficient and
(b) two independent perfect Serre pairings with naturality.
The new abstract `serreDualTransfer` constructs the **actual**
inverse-transpose

```text
A1 --algSerre--> Dual(A0)
   --(f0.symm.dualMap)--> Dual(B0)
   --anSerre.symm--> B1,
```

for `f0 : A0 ≃ₗ[ℂ] B0`, instead of choosing an arbitrary
equivalence of H¹ spaces.

`serreDualTransfer_toLinearMap` proves that ANY existing degree-one
map `f1 : A1 →ₗ[ℂ] B1` satisfying the literal Serre pairing
naturality square equals this constructed map. The proof uses
surjectivity of `f0` only through its inverse and the
`LinearEquiv.dualMap` already available in Mathlib.

`gagaH1_eq_serreDualTransfer` specializes this to the actual
algebraic-to-holomorphic evaluation/Ext-derived degree-one map and
the actual rank-derived degree-zero map for `Ldual`. Therefore it
identifies the *map*, not just the H¹ dimensions, with the canonical
inverse transpose under the two Serre pairings.

**The perfect algebraic and analytic Serre pairing data and their
cup/trace naturality remain genuine geometric hypotheses** in
`SerreGagaPairingData`. They are not derived from this map-level
linearity identity. Likewise the H⁰ rank equality remains to be
proved independently without circular use of DRR.

[Focused inverse-transpose CI](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38094868830)
was created with the exact new import closure and axiom audit.
No successful kernel receipt has been confirmed at the time of this note.


## 10. Iteration 5: construct the S4 comparison and structure-sheaf normalization

New proof modules:

- `RequestProject/DRR/MumfordS4Comparison.lean`
- `RequestProject/DRR/MumfordS4Normalization.lean`
- `RequestProject/DRR/MumfordS4ComparisonAudit.lean`

### 10.1 Actual comparison quasi-isomorphism for independently chosen S4 models

The previously accepted S4 infrastructure supplies:

```lean
ArithCoh.projectiveModel_comparison M N :
  TwoTermHom M.d N.d
ArithCoh.projectiveModel_comparison_isQuasiIso M N :
  IsQuasiIso (projectiveModel_comparison M N)
```

The new theorem `actual_moduli_qiso_of_S4_models` transports these
**actual chain maps and proofs** with
`DRR.projectIsQuasiIso_to_DRR` to satisfy
`(ofFiniteProjectiveModel M).qisoData (ofFiniteProjectiveModel N)`.
No additional injectivity, surjectivity, or Picard class equality
is postulated. The existing
`Moduli.detComplexClass_of_qiso` then proves exact class
independence in the original `FractionRing R` convention.

This construction is deliberately scoped to **two projective models
of the same original S4 Čech complex**. It does not pretend that an
unrelated `Moduli.DetCohomologyInput.cech F` is already quasi-isomorphic
to that complex.

### 10.2 Structure-sheaf normalization with a concrete model

`MumfordS4Normalization.unitS4Model C` is precisely

```lean
SerreLambda.commonCechFiniteModel C.toProjectiveFlatRelativeCurve
  (HorizontalIteration.unitLine C.toProjectiveFlatRelativeCurve).sheaf
  (HorizontalIteration.unitLine C.toProjectiveFlatRelativeCurve).rankOne
```

and carries the original S4 finite projective resolution's
quasi-isomorphism to arithmetic curve cohomology.

`unitS4Model_class_eq_curveLambda` is a no-new-hypothesis consequence
of the actual S4 kernel/cokernel comparison established in iteration 4.

`unit_hodge_eq_curveLambda_of_S4` proves that the moduli Hodge
class equals the curve's actual `lambda(O)` **from** precisely:

1. `hqiso : (inp.cech F).qisoData
      (ofFiniteProjectiveModel (unitS4Model C))`,
   a genuine, checkable chain-level identification between the
   stable-family Čech model and the independent curve S4 model;
2. `hFraction : detComplexClass
       (ofFiniteProjectiveModel (unitS4Model C)) =
     DRR.modelLambdaClass K (unitS4Model C)`,
   the *specific* fraction-field convention transport.

`unit_absolute_mumford_normalization_of_S4` then feeds that derived
Hodge comparison into the pre-existing moduli global Mumford
comparison, retaining the independently named dictionary, two-primary
data, odd-exponent datum, Deligne pairing and discriminant classes.

In particular there is **no free `hHodge` input**, and the
Picard-class twelfth-power relation is not smuggled in via
`hFraction`: that hypothesis compares two constructions of the
SAME S4 finite-model determinant, independently of Deligne,
discriminant and Mumford data.

### 10.3 Verification and remaining geometry

The [focused S4 comparison and normalization workflow](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38095335464)
compiles `RequestProject.DRR.MumfordS4ComparisonAudit` including
all four additional concrete normalization declarations. The old
comparison-only run is superseded by this one.
No completed kernel receipt has yet been confirmed.

The genuinely open work remains:
- Construct the moduli family's actual Čech-to-S4 map and prove it
  quasi-isomorphic, *after* identifying the family with the actual
  arithmetic curve.
- Prove fraction-field invariance of `DRR.stClass` and
  `DRR.modDet` (canonically compare the `FractionRing (𝓞 K)`
  and `K` conventions).
- Prove or instantiate the global Mumford powered/odd data and the
  Deligne/discriminant geometric dictionary.
- Prove both Serre pairing perfectness and the cup/trace naturality
  square needed for the H¹ GAGA inverse-transpose formula.
- Only after these, address canonical integral/archimedean line maps,
  Quillen metric compatibility and the full arithmetic DRR.

No theorem in this iteration eliminates these unproved geometric
obligations or claims a completed DRR/isometry.


## 11. Iteration 6: fraction-field Picard transport and real kernel receipt

### 11.1 GAGA Serre-transpose CI now green (exact source)

[GitHub Actions run 38094868830](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38094868830)
completed successfully at commit `60e544acc726eba763ff3320330734421a74d43d`.
The job log reports **8,289 Lake jobs, build exit 0**. Its
`#print axioms` audit for

- `ArithCoh.Archimedean.serreDualTransfer`,
- `ArithCoh.Archimedean.serreDualTransfer_toLinearMap`, and
- `ArithCoh.Archimedean.gagaH1_eq_serreDualTransfer`

reports exactly `[propext, Classical.choice, Quot.sound]`.
The job's proof-escape grep step also passed.
`GagaSerreDualityBridge.lean` and
`GagaFiniteRankBridge.lean` compiled transitively in that run.
This is a genuine kernel compilation receipt for the **conditional**
Serre inverse-transpose comparison. It does *not* supply the
perfect algebraic/analytic pairings, naturality or dual-H0 algebraization.

### 11.2 Unconditional Picard invariance across ambient fraction fields

New Lean source:

- `RequestProject/DRR/FractionFieldPicardTransport.lean`;
- `RequestProject/DRR/FractionFieldSteinitzTransport.lean`;
- `RequestProject/DRR/FractionFieldTransportAudit.lean`;
- `.github/workflows/drr-fraction-field-picard.yml`.

In the repository's Steinitz model the class of a determinant lattice is
`Submodule.unitsToPic R K I`, where `I` is an invertible
`R`-submodule of the fraction field `K`. There is no reason to
prove that `K` and `FractionRing R` are definitionally equal.

For any genuine algebra equivalence `e : K ≃ₐ[R] L`,
`mapSubmoduleUnit` uses Mathlib's *multiplicative*
`Submodule.mapHom e.toAlgHom` to transport an invertible submodule
`I` to `e(I)`. The theorem
`unitsToPic_mapSubmoduleUnit` uses the actual restricted
`R`-linear equivalence `I ≃ₗ[R] e(I)` and the
`CommRing.Pic.mk_eq_mk_iff` characterization of Picard equality.
**This theorem has no hypotheses equating Picard classes or
postulating a determinant-field normalization.**

The subsequent `detClass_eq_of_detIdeal_principal_map` combines
that lemma with the project's existing
`unitsToPic_eq_of_eq_span_mul` to remove the nonzero scalar
`x : L` introduced by *independent generic-fibre basis choices*.
It consumes exactly:

```text
  detIdeal bL ΛL =
    Submodule.span R {x} *
      Submodule.map e.toLinearMap (detIdeal bK ΛK),
  x ≠ 0.
```

`stClass_eq_of_principal_detIdeal_transport` instantiates the
same statement for the two original lattice embeddings
`canLattice R K T` and `canLattice R L T`.
`lambdaClass_eq_of_stClass_field` and
`modDet_eq_of_presentation_stClass_field` transport two-term and
module determinants without any new presentation-independence lemma.
Finally `s4_detComplex_eq_modelLambda_of_principal_transports`
reduces the exact previous `hFraction` equality for an **actual S4
model** to two explicit principal determinant-ideal transport laws,
one per cochain term.

These are **committed source awaiting CI compilation**:
[focused Picard/Steinitz audit](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38096895196).
Do not promote to kernel-verified status until the log completes.

### 11.3 Structure-sheaf application and exact residual obstruction

`RequestProject/DRR/MumfordS4FractionBridge.lean` now defines
`canonicalFractionEquiv` using Mathlib's existing
`FractionRing.algEquiv (𝓞 K) K`. It packages the two literal
principal-factor conditions for the *actual*
`MumfordS4Normalization.unitS4Model C`, not arbitrary moduli
bundles. The Hodge class and conditional global Mumford normalization
are recovered by the previous geometric S4 comparison and the
new field-transport lemma.

The precise remaining fraction-field lemma is:

**For a finite `R`-module `T` and the canonical
`e : FractionRing R ≃ₐ[R] K`, the R-algebra-semilinear equivalence
`FractionRing R ⊗[R] T → K ⊗[R] T` sends the
canonical lattice onto the canonical lattice, and
the two chosen determinant bases differ by a nonzero scalar.
Consequently the displayed principal-factor equality holds.**

A viable route without rebuilding class-group theory:
- use `TensorProduct.congr` on the actual tensor modules to get the
  underlying R-linear equivalence, and check its semilinearity;
- transport the basis coefficients across `e` using the
  existing basis coefficient-change machinery;
- use the existing `detIdeal_map_equiv`/
  `detIdeal_basis_change` lemmas to account for the unique
  nonzero principal scalar.

This semilinear lattice/coordinate compatibility is **not proved in
iteration 6**, and cannot be waived by applying
`FractionRing.algEquiv` directly to a `Pic R` class.

A separate [S4 fraction normalization audit](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38097026150)
is in progress. It still requires independent geometric moduli
Čech-to-S4 quasi-isomorphism, two-primary/odd Mumford data and the
Deligne/discriminant dictionary. No claim of full GAGA, global Mumford
isomorphism, Quillen isometry or arithmetic DRR follows.



## 12. Iteration 6b: actual canonical lattice map; S4 compiler remediation

The first full S4 determinant audit
[run 38094561843](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38094561843)
completed with **failure** at precisely
`RequestProject/DRR/MumfordS4Determinant.lean:44`:
`Unknown identifier LocallyRankOne`. The other reported errors
were missing `hL` references caused by the undeclared dependent
parameter. The log did **not** report a mathematical proof
counterexample or a failure of the S4 determinant identity.

The working branch repair
[commit 80caffa](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/80caffa48a7506bcfe1eee204c0f6dd1fcb6a075)
opens `ArithCoh.RelativeCanonical` in the three affected S4
modules, matching the already accepted
`DRR.Divisor.CurveCrossEffect` namespace convention.
The corrected full S4
[run 38097182163](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38097182163)
and S4 comparison
[run 38097182189](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38097182189)
are pending fresh Lean receipts. Do not label them green.

### 12.1 Concrete original canonical Steinitz lattice

New source `RequestProject/DRR/FractionFieldCanonicalLattice.lean`
imports the existing `DRR.Steinitz` and Mathlib's
`LinearEquiv.rTensor` and `LinearEquiv.ofSubmodules` APIs.
It proves the actual `R`-linear field-change tensor map

```text
genericTensorEquiv T (e : K ≃ₐ[R] L) :
  K ⊗[R] T ≃ₗ[R] L ⊗[R] T
```

takes every pure tensor `k ⊗ t` to `e(k) ⊗ t`. The theorem
`genericTensorEquiv_canLattice` establishes the literal submodule
equality

```text
  (canLattice R K T).map (genericTensorEquiv T e).toLinearMap
    = canLattice R L T.
```

The proof uses the original `canLattice` definition as the image of
`t ↦ 1 ⊗ t`, not a chosen basis or a hypothetical isomorphism.
`canonicalLatticeEquiv` restricts this exact tensor comparison to
the two actual canonical lattice submodules.

This is the original-module (torsion-compatible) lattice part of the
fraction-field problem. It does **not** by itself compare determinant
ideals because the tensor map is semilinear for the two different
scalar fields and chosen bases need to be transported. The remaining
equation is the difference of the two basis determinants by a
principal invertible scalar; it must be derived from the semilinear
coefficient calculation, not inserted as a bare Picard-class
equality.

The [focused canonical-lattice audit](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38097298364)
was scheduled, not yet green at the time of this report.

### 12.2 Accepted and unaccepted scope

- **Accepted:** GAGA Serre inverse-transpose comparison under stated
  perfect-pairing/line-naturality and dual H⁰ rank inputs:
  8,289 Lake jobs and exact three-endpoint standard-axiom receipt
  [run 38094868830](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38094868830).
- **New but unverified:** ambient field Picard unit transport,
  principal determinant-ideal reduction, genuine canonical lattice
  tensor transport, concrete S4 Mumford normalization, and all
  dependent endpoints.
- **Not yet proved:** the semilinear determinant comparison,
  an original moduli-family Čech-to-S4 quasi-isomorphism,
  the required global integral Mumford data, independent
  Deligne/discriminant geometric identification and the
  archimedean isometry.

The source does not use `sorry` or define new axioms, but static
inspection alone is not acceptance. No unconditional full
GAGA/Mumford arithmetic DRR is claimed.
