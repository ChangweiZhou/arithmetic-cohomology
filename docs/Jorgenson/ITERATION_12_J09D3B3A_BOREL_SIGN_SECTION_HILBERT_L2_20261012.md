# Jorgenson — Iteration 12: genuine original Borel spin-sign sections and geometric Hilbert L² unitary

**Date:** October 12, 2026, America/New_York.  
**Repository:** `ChangweiZhou/arithmetic-cohomology`.  
**Original branch only:** `jorgenson/branch`.  
**Starting head:** `ab51a5c6da382020592490d883406abe255d4a51`.  
**Source-edit head before this report:** `47b087d312da0d484db621b675e6c2605ed2c43e`.  
**Constraint honored:** NO Lean/Lake compilation, tests, GitHub Actions/CI or new branch.

**Certification discipline:** All eight new Lean files below are **UNCOMPILED SOURCE CANDIDATES**. Their exact theorem names, proof texts and commits exist on the requested branch. A lexical/static audit and pinned Mathlib import-path checks are NOT Lean elaboration, mathematical proof certification or kernel receipts. The results described in this report are source-level claimed theorems, not certified theorems.

## Reverse bisection and mathematical result

```
True Jorgenson elliptic spin Quillen/Serre normalization a(1)=0 [J09e/J10 OPEN]
  <- original associated-line CLOSED spin dbar adjoint/metric [J09d3b3b OPEN]
     <- genuine original-base sign-associated measurable
        section L2 ↔ EXISTING physical odd-cover L2 UNITARY    [ITERATION 12 SOURCE]
         <- old physical deck = direct physical deck
            via independent AE covering coordinate comparison  [ITERATION 12 SOURCE]
         <- L2 unitary: paired Borel flip-odd ↔ physical odd  [ITERATION 12 SOURCE]
         <- true associated-line section L2 as CLOSED
            odd Lp submodule over B×Bool with physical area     [ITERATION 12 SOURCE]
         <- every odd L2 class has a pointwise BOREL section
            representative of ACTUAL original sign line E     [ITERATION 12 SOURCE]
         <- original base Hermitian fibre norm integral
            equals two-sheet L2 norm                        [ITERATION 12 SOURCE]
         <- Borel two-sheet measured equivalence
            (B×Bool) ≃ᵐ X with true area Hilbert unitary     [ITERATION 12 SOURCE]
         <- exact finite-cover disintegration:
            σ_*μ_B=2 μ_X|S, S a Borel half-sheet            [ITERATION 12 SOURCE]
         <- explicit Borel gauge σ and deck sign ±1 for
            original x/y/diagonal physical covering          [ITERATION 12 SOURCE]
     <- genuine C² physical odd dbar graph closure            [ITERATION 11 SOURCE]
     <- original elliptic holomorphic manifold/line/sheaf     [J09d2c6b OPEN]
  <- genus-two compact plumbing and global recurrence         [J11–J17 OPEN]
```

**Main mathematical advancement at source level:** The previous iteration constructed the actual geometric physical-cover deck-odd C² first-order dbar graph closure. This iteration stages the matching **genuine measurable Hermitian sign-line section Hilbert space**, its pointwise Borel section representatives, and a **complex-linear isometric equivalence with the PREVIOUSLY EXISTING original physical-cover deck-odd Hilbert L²**, rather than defining a desired isometry/Quillen determinant as an independent theorem premise.

## A. Explicit measurable gauge for the ACTUAL x/y/diagonal covering

New `ForwardSpinAssociatedBorelGauge.lean` starts from the previously constructed true original double cover
`pi_c : X_c=ℂ/Λ_c -> B=ℂ/(ℤ+τℤ)` and its original primitive-period coordinate maps:

```
x        : (u,v) -> (2u,v)
y        : (u,v) -> (u,2v)
diagonal : (u,v) -> (2u+v,v)
```

A global continuous lift cannot exist for a connected nontrivial two-sheet cover. Using Mathlib's genuine measurable `AddCircle.measurableEquivIco`, the file defines an explicit BOREL half-section of the circumference-one circle by
`half(u)=[rep_[0,1)(u)/2]`, with a proof of `2*half(u)=u`. Thus a truly measurable original-cover coordinate lift is

```
σ_x(u,v)    = (half(u),v)
σ_y(u,v)    = (u,half(v))
σ_diag(u,v) = (half(u-v),v)
```

and after the separately built original complex quotient homeomorphisms a BOREL original physical-cover right inverse `σ_c:B->X_c`, with the proved literal identity `pi_c(σ_c(y))=y`. Its true physical-deck sign
`χ_c(x)=+1` on the selected first sheet, `-1` on the deck-translated second sheet, is proved measurable, modulus one and satisfies `χ_c(Deck x)=-χ_c(x)`. No global arbitrary `Classical.choose` lift is used in the measurable proof.

## B. Pointwise Borel sections of the ACTUAL associated sign line

New `ForwardSpinAssociatedBorelSections.lean` constructs from a measurable original elliptic-base coefficient `g:B→ℂ` the ACTUAL sign-associated geometric line section

```
s_g(y) = [σ_c(y),g(y)] ∈ E_c,
E_c=(X_c×ℂ)/((x,v)~(Deck x,-v)).
```

Its projection to the original base, measurability as an actual quotient-total-space-valued map and intrinsic Hermitian norm `‖s_g(y)‖=‖g(y)‖` are source proved. It constructs the pointwise genuine original-cover odd equivariant function

```
f_g(x) = χ_c(x)*g(pi_c(x)),
f_g(Deck x)=-f_g(x).
```

The old ORIGINAL associated-section descent map is proved equal to this gauge section. The Borel pointwise odd-function correspondence has a two-sided source-level `Equiv` between measurable coefficients and measurable physical deck-odd functions; its inverse is `f→f∘σ_c`, which is legitimate for pointwise Borel functions.

The actual Euclidean norm identity and previous area pushforward give, for every measurable coefficient, the normalized norm-square integral identity and the factor **TWO** for the UNNORMALIZED physical Euclidean area. These are not target eta or Quillen definitions.

## C. The selected Borel sheet has HALF area, not ZERO area

New `ForwardSpinAssociatedBorelHalfArea.lean` corrects and formalizes the subtle finite-cover measure issue. The Borel selected sheet
`S={x∈X_c : x=σ_c(pi_c(x))}` is measurable. The independently constructed TRUE physical deck homeomorphism has actual period translation `x→x+δ_c`, preserves normalized original Euclidean covering area `μ_X`, exchanges `S` and `S^c` and fixes `pi_c`.

Thus for every Borel original base set `A⊆B` its two preimage pieces have equal measure. Combined with the independently established cover-to-base normalized Euclidean area pushforward:

```
  2 μ_X(S∩pi^-1(A)) = μ_B(A).
```

In particular `μ_X(S)=1/2`, NOT zero. More strongly, the explicit Borel gauge has the exact measure pushforward

```
  (σ_c)_*μ_B = 2 * μ_X|_S.
```

This proves the selected-sheet map is nonsingular on measure classes. Evaluating an L² equivalence class along this **proven measurable selector** can now be made well-defined up to almost-everywhere equality, unlike evaluating at an arbitrary unproved set-theoretic choice. The finite-cover measure factor is grounded in the original geometric deck symmetry.

## D. True measured two-sheet pair and physical-cover Hilbert unitary

New `ForwardSpinAssociatedBorelTwoSheetL2.lean` constructs an ACTUAL measurable equivalence

```
Φ_c : B×Bool ≃ᵐ X_c,
Φ_c(y,false)=σ_c(y),
Φ_c(y,true)=σ_c(y)+δ_c.
```

The inverse is the original base projection plus the unique Borel sheet flag. Bijectivity is proved using the old exact physical two-sheet fibre theorem and `δ_c≠0`; BOTH directions are Borel measurable. A source-only repair removed a circular proof reference by constructing the genuine SET equivalence independently before packaging its measurable equivalence.

The two-sheet measure `μ_pair` is the pullback of the independently constructed physical normalized Euclidean area through `Φ_c`, not an arbitrary imposed probability. The source constructs `MeasurePreserving Φ_c` and invokes the already existing generic `measureEquivL2` to get a complex-linear Hilbert unitary

```
L²(X_c, μ_X) ≃ₗᵢ[ℂ] L²(B×Bool, μ_pair).
```

On original geometric points, the actual physical deck map becomes exactly Boolean sheet-flip `(y,flag)→(y,!flag)`.

## E. Genuine measurable sign-line L² Hilbert carrier

New `ForwardSpinAssociatedBorelSectionL2.lean` proves Boolean sheet-flip is a MEASURE-PRESERVING map for that real geometrically derived two-sheet measure, by conjugating the TRUE physical deck area-preserving homeomorphism through the Borel equivalence. It constructs the resulting complex-linear L² sheet-flip unitary.

The original sign-line measurable section Hilbert space is then the CLOSED COMPLEX SUBMODULE

```
L²_sign(B,E_c)
   := {f∈L²(B×Bool,μ_pair) : f(y,!sheet)=-f(y,sheet) a.e.}.
```

This is an a.e.-section carrier for the ACTUAL geometric associated sign relation, not a target determinant or Fourier parity sequence. Closedness is deduced from continuity of the real measurable sheet-flip unitary. The same file proves that `μ_pair` projects to the independently normalized ORIGINAL base Euclidean-area measure under `(y,flag)→y`—a key part of its intrinsic Hermitian L² interpretation.

## F. Actual unitary to geometric physical deck-odd L²

New `ForwardSpinAssociatedBorelL2Unitary.lean` constructs the direct physical-complex quotient deck composition operator on real physical L² from the independently proved original physical area-preserving deck homeomorphism, rather than from a Fourier multiplier. Using the actual a.e. L² representative formulas and `Φ_c(y,!flag)=Deck(Φ_c(y,flag))`, it proves a source-level operator intertwining

```
U_c ◦ DeckPhysicalDirect_L² =
    FlipPair_L² ◦ U_c.
```

Consequently the geometrically derived two-sheet Hilbert unitary RESTRICTS to a surjective complex-linear isometry from real physical direct-deck odd L² onto the measured original associated-sign section L².

New `ForwardSpinAssociatedOriginalDeckL2Comparison.lean` closes an important **integration gap with the existing Jorgenson work**: it proves by a.e. physical quotient representatives that the new direct deck L² composition agrees with the OLD physical-cover deck L² unitary constructed through the actual original period-to-Fourier-torus homeomorphism. The direct and old physical odd L² submodules are then source-theorem-equal. The final source object is

```
originalSpinAssociatedSectionL2EquivOriginalPhysicalOdd
    : originalCoverPhysicalOddL2 c a b hb
      ≃ₗᵢ[ℂ] originalSpinAssociatedBorelSectionL2 c a b hb.
```

This source unitarily identifies the **PREVIOUSLY EXISTING ORIGINAL PHYSICAL ODD HILBERT SPACE** with the new original-base associated sign-section Hilbert model.

## G. Every odd L² equivalence class has an ACTUAL Borel geometric section

New `ForwardSpinAssociatedBorelL2Representatives.lean` prevents a common false step: an arbitrary representative of an L² odd CLASS need only obey the deck/sign relation almost everywhere, not everywhere. Starting from ANY class in the new measured sign-section Hilbert submodule, the source constructs a measurable pointwise representative

```
oddify(f)(y,flag) :=
    [ f(y,flag)-f(y,!flag) ] / 2.
```

The original L² sheet-flip oddness and the actual a.e. composition lemmas show `oddify(f)=f` almost everywhere; by algebra `oddify(f)` is EXACTLY deck-odd pointwise. The Borel scalar coefficient
`g_f(y)=oddify(f)(y,false)` is measurable, and its actual signed two-sheet function equals `oddify(f)` POINTWISE. Consequently every original sign-section Hilbert class has a BOREL representative in the genuine associated geometric line:

```
s_f(y)=[σ_c(y),g_f(y)].
```

The same file proves for arbitrary measurable coefficients:

```
∫_(B×Bool) ‖(g(y),-g(y))‖² dμ_pair
  = ∫_B ‖g(y)‖² dμ_B
  = ∫_B ‖s_g(y)‖² dμ_B.
```

This ties the actual Hilbert subspace norm to the independently constructed original line's true Hermitian fibre norm integrated over the original geometric base—not just to a pair-space surrogate.

## Eight newly committed Lean modules

1. `ForwardSpinAssociatedBorelGauge.lean`
2. `ForwardSpinAssociatedBorelSections.lean`
3. `ForwardSpinAssociatedBorelHalfArea.lean`
4. `ForwardSpinAssociatedBorelTwoSheetL2.lean`
5. `ForwardSpinAssociatedBorelSectionL2.lean`
6. `ForwardSpinAssociatedBorelL2Unitary.lean`
7. `ForwardSpinAssociatedBorelL2Representatives.lean`
8. `ForwardSpinAssociatedOriginalDeckL2Comparison.lean`

**Static source-only audit:** 128 new source declarations across eight files, no explicit `sorry`, `admit`, newly declared `axiom`, duplicate fully qualified new declaration names, unbalanced brackets or unclosed comments. Two nonexistent pinned Mathlib import paths—`Mathlib.MeasureTheory.Measure.Basic` and `Mathlib.MeasureTheory.Constructions.Prod.Basic`—were removed in original-branch source edits. All remaining 12 distinct Mathlib imports exist at pinned `v4.28.0`. A Borel equivalence definition was repaired to avoid a circular self-reference. The half-measure vs null-measure interpretation was corrected in source comments. **There has been NO Lean elaboration, build or kernel checking.** New source may contain tactic/API/type errors not detectable by static inspection.

## Remaining mathematical gaps after iteration 12

| Gap | Precise original mathematical producer | Status |
| --- | --- | --- |
| J09d3b3a1 | Explicit Borel global physical x/y/diagonal cover gauge, true geometric deck sign and first/second-sheet identification; measurable actual sign-associated sections and pointwise Borel odd correspondence | **UNCOMPILED SOURCE CANDIDATES constructed** |
| J09d3b3a2 | Exact Borel fundamental-sheet area `μ_X(S)=1/2`, finite-cover disintegration and `σ_*μ_B=2 μ_X|S` from true original physical deck area symmetry | **UNCOMPILED SOURCE CANDIDATES constructed** |
| J09d3b3a3 | True Borel measured `B×Bool≃ᵐX_c`, original Euclidean-area Hilbert L² unitary, closed a.e. sign-associated section subspace, actual Borel section representatives and intrinsic Hermitian norm integral | **UNCOMPILED SOURCE CANDIDATES constructed** |
| J09d3b3a4 | Actual L² physical deck/Borel sheet-flip intertwining; compatibility of new direct physical deck L² with OLD original geometric physical deck L²; isometry `originalCoverPhysicalOddL2 ≃ₗᵢ[ℂ] originalSpinAssociatedBorelSectionL2` | **UNCOMPILED SOURCE CANDIDATES constructed** |
| **J09d3b3b1** | Transport the **independently constructed original physical geometric odd C² Dolbeault closed graph** (Iteration 11) through the new ORIGINAL associated-spin section L² unitary. Prove that the resulting closed partial operator is genuinely the closed spin-line geometric dbar with the appropriate base local C¹/C²/Sobolev section core, not merely a unitary-conjugated Fourier operator. | **OPEN — FIRST CRITICAL ANALYTIC CUT** |
| **J09d3b3b2** | Construct its true complex Hilbert adjoint and prove `4*dbar* dbar` agrees with the separately established old physical-cover closed odd scalar Laplacian; track Hodge/Kähler factor, physical/base Euclidean-area norms, spectrum and zero-mode convention. | **OPEN** |
| **J09d2c6b** | Global genuine Mathlib complex `ChartedSpace`/`IsManifold` of original elliptic quotient; holomorphic structure on old associated sign vector bundle and smooth/holomorphic/Sobolev W¹,² section domains. | **OPEN** |
| J09e/J10 | Canonical spin cohomology and Serre duality determinant-line frame, Quillen zero-mode/metric constant and genuine genus-one `a(1)=0` | **OPEN** |
| J11–J14 | Actual proper compact genus-two degeneration, integral symplectic marking, periods/theta characteristics, matched original scalar/spin spectral plumbing asymptotics | **OPEN** |
| J15–J17 | Global canonical Quillen/Faltings curvature/metric comparison, genus-zero determinant and genuine one-node recurrence/final bosonization-DRR comparison | **OPEN** |

## Next iteration protocol

1. Fetch current `jorgenson/branch` and cumulative `REMAINING_GAPS_LIVE.md`. No new branch and NO Lean/Lake/CI/Actions/tests.
2. **J09d3b3b1:** take `originalSpinAssociatedSectionL2EquivOriginalPhysicalOdd` from `ForwardSpinAssociatedOriginalDeckL2Comparison.lean` and the ACTUAL physical-cover raw odd C² Dolbeault graph closure equality `originalSpinPhysicalOddGeometricC2Graph_closure_eq_closedFourier` from Iteration 11. Transport BOTH graph components under this specific ORIGINAL geometric measured-section Hilbert unitary. Build an independent original associated-line local coefficient `dbar` definition on genuine C²/continuously differentiable sections and prove graph equality, retaining the original normalized/unnormalized area constants.
3. **J09d3b3b2:** construct the Hilbert adjoint as a genuine unbounded adjoint of the closed first-order original sign-line dbar, prove `4*dbar* dbar` equals old original physical-cover deck-odd scalar C² closed Laplacian and attach the spectral determinant comparison to that geometric operator. Account for zero modes and complex/Kähler normalization.
4. In parallel continue **J09d2c6b** genuine original complex-torus holomorphic manifold/associated flat line/Sobolev sections. Only when actual operator and canonical Hermitian norms are compared proceed to **J09e/J10** original Quillen/Serre constant and genus-one `a(1)=0`; retain separate J11–J17 global/compact gaps.
5. Append the cumulative gap ledger at the END of every iteration. Source-only static audits DO NOT certify Lean proofs; do not overclaim.
