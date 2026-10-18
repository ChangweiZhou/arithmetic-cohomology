# Mumford / DRR takeover: critical path and original-divisor finite-norm integration

**Date:** 2026-10-12  
**Working branch:** existing `codex/mumford-branch` in `ChangweiZhou/arithmetic-cohomology`.  
**Execution constraint:** NO Lean compilation, Lake, CI/Actions run, or executed axiom audit.  
**Verification status:** The new Lean declarations described below are **source candidates**, not kernel-checked. No new branch and no edits to the DRR or main branches.

## 1. Frozen final theorem and signs

For an original projective flat lci arithmetic curve \(\pi:X\to S=\operatorname{Spec}\mathcal O_K\), set
\(\lambda(L)=\det R\pi_*L\), \(\omega=\omega_{X/S}\), and
\(\kappa=\langle\omega,\omega\rangle\).
The original integral Mumford normalization required by the DRR base case is the **canonical line map**
\[
  \lambda(\mathcal O_X)^{\otimes12}
    \;\xrightarrow{\;\sim\;}\;
  \kappa\otimes\mathcal O_S(\Delta).
\]
On the smooth generic fibre it is equivalent, under the actual integral Serre identification \(\lambda(\omega)\simeq\lambda(\mathcal O_X)\), to the **exponent-13** Mumford comparison
\[
   \lambda(\omega^2) \;\simeq\; \lambda(\mathcal O_X)^{\otimes13}.
\]
With a discriminant present the equivalent integral formula is
\(\lambda(\omega^2)\simeq\lambda(\mathcal O_X)^{\otimes13}\otimes\mathcal O_S(-\Delta)\).
There must be ONE comparison section, canonical with respect to choices and functorial in the original curve. A Picard-class equality, an arbitrary scalar, or a power of a putative map is not a substitute.

The target arithmetic DRR further requires the original \(\lambda(L)\), Deligne pairings, the discriminant correction, and the actual Quillen/Deligne metrization of the SAME comparison map, not just classes.

## 2. What was actually reusable before the takeover

1. `Mumford.CriticalPathUnitSerre.unitSerreLambdaEquiv` identifies original integral \(\lambda(\mathcal O_X)\) and \(\lambda(\omega)\) via the original S6 Serre trace.
2. `DRR.MumfordCanonicalDivisorRatio.originalCanonicalDivisorRatio` constructs from ONE effective canonical Cartier divisor \((E,h_{\rm Canon})\) the genuine candidate integral line equivalence
   \[
      \lambda(\mathcal O_X)\otimes\lambda(\omega^2)^\vee
        \;\simeq\; Q_2^\vee\otimes Q_1,\qquad
      Q_1=\det H^0(E,\omega|_E),\
      Q_2=\det H^0(E,\omega^2|_E).
   \]
   The source uses the real nonacyclic S6 Cartier insertions, their full H1 and torsion, and the actual integral Serre map. `MumfordCanonicalDivisorSquare` derives \(\omega^2(-E)\simeq\omega\) from the same \(h_{\rm Canon}\). At Picard-class level the sign regression gives \([Q_2][Q_1]^{-1}\).
3. `DRR.Divisor.NormLineTensor.curveNormLine_tensor` already knows global finite-flat norm **class** multiplicativity. `DRR.Divisor.chartMulEquiv` constructs actual finite-divisor chart **section multiplication**. `Mumford.FiniteNormSquare.localFiniteNormSquare` constructs a normalized local **determinant map**, independent of its algebra basis. These modules were previously unconnected at the needed original output-section level.
4. `Mumford.CriticalPathLocalGlobal.correctedMumfordTrivialization` correctly constructs an integral trivialization CONDITIONAL ON \(\operatorname{ord}_v\mu=\delta_v\) for one pre-existing nonzero section. `DRR.Noether.MumfordIntegralNodeDescent` retains the original generic scalar and all finite and infinite defects. Neither manufactures the section nor proves its orders or isometry.
5. The original embedded conormal, top-Ext adjunction and H0/H1 Serre candidates have advanced substantially, but the current branch documents remaining independence from ambient embedding, intrinsic dualizing-complex/trace identification, and analytic/GAGA trace normalization. Treat all newly authored, uncompiled files honestly.

## 3. The new actual finite-divisor map-level work

**A.** `RequestProject/Mumford/FiniteNormGeometricMultiplication.lean` provides:

- `localNormSquareAlongMultiplication`: for a **finite algebra over a local ring**, invertible \(B\)-modules \(P,Q\), and an actual \(B\)-linear multiplication equivalence \(m:P\otimes_BQ\simeq T\),
  \[
    \det_R T\otimes_R\det_R B
      \;\xrightarrow{\sim}\;
    \det_R P\otimes_R\det_R Q.
  \]
  The map is literally exterior transport along \(m^{-1}\), then the existing normalized finite norm square. It is not an opaque determinant comparison.
- `localNormSquareAlongMultiplication_basis_independent`: the **integral map** is unchanged when the \(R\)-basis of \(B\) changes.
- `localNormSquareAlongMultiplication_generator`: the top wedge of the multiplication-transported original tensor frame goes to the tensor of input top wedges with coefficient **one**.
- `actualChartNormSquare`: specializes \(m\) to the **actual** `DRR.Divisor.chartMulEquiv` on the affine divisor, using the genuinely multiplied cocycle `productChartCocycle`, and proves basis independence.

**B.** `RequestProject/Mumford/FiniteNormGeometricNaturality.lean` proves `exteriorMapEquiv_trans` and `localNormSquareAlongMultiplication_natural`. The latter states the commutative determinant diagram for a commutative diagram of the **underlying B-linear multiplication isomorphisms** \(m,m',u,v,w\). This is the exact overlap-coherence condition required when the original line-bundle presentations change; it does **not** assume the norm determinant diagram as data.

**C.** `RequestProject/Mumford/FiniteNormOriginalRatio.lean` performs the **categorical dual cancellation** of the local determinant square. Its `ratioFromNormSquare` uses only the actual square, tensor associativity/commutativity, the existing `PairingMaps.quotient`, and intrinsic evaluation of an invertible determinant line; it does not invent a norm map. `localOriginalPositiveNormRatio` specializes this to the local finite (B/R) and proves basis-independence. `actualChartPositiveNormRatio` specializes further to the original chart coefficient-module multiplication `chartMulEquiv`, constructing the POSITIVE local `Q2 ⊗ Q1^vee ≃ Q1 ⊗ (det B)^vee` map on actual affine divisor charts.

Paired `FiniteNormGeometricMultiplicationAudit.lean`, `FiniteNormGeometricNaturalityAudit.lean`, and `FiniteNormOriginalRatioAudit.lean` files contain unexecuted `#check`/`#print axioms` directives. They are NOT passing verification receipts.

**Why this is on the Mumford critical path:** On an actual canonical Cartier divisor let \(B=H^0(E,\mathcal O_E)\), \(P=H^0(E,\omega|_E)\) and \(T=H^0(E,\omega^2|_E)\). Geometric finite-flat multiplication gives \(P\otimes_B P\simeq T\). Hence locally
\[
   Q_2\otimes\det B\simeq Q_1^{\otimes2},\qquad
   Q_2\otimes Q_1^\vee\simeq
       Q_1\otimes(\det B)^\vee
       =N_{E/S}(\omega|_E).
\]
The new modules construct **both** displayed equivalences on **local original chart-section modules**, with normalization, functoriality under compatible multiplication maps, and auxiliary-basis independence. This is NOT YET a global isomorphism on the original S6 `omegaSquaredDivisorQuotient` and `omegaDivisorQuotient` modules. The needed H0/Čech determinant transport and Dedekind descent are still Gate I; do not claim a global map as proved.

## 4. Remaining shortest dependency path

### Gate I — ORIGINAL quotient-line norm, not a second formal dictionary

- Take the original `curveAcyclicQuotientData` for \(\omega\) and \(\omega^2\) on the SAME geometric divisor \(E\). Use the existing `H0LinearEquiv`, finite Čech H0 comparison and `curveInsertionQuotientData` to identify the actual S6 integral quotient lattices with \(\det_R\Gamma(E,\omega)\) and \(\det_R\Gamma(E,\omega^2)\), including torsion-sensitive determinant conventions.
- Localize the original finite-flat divisor algebra \(\Gamma(E,\mathcal O_E)\) at primes of \(\mathcal O_K\). Obtain local finite free algebra bases from finite flatness; apply the new actual-chart map and its naturality on overlaps, then descend to a **single global \(\mathcal O_K\)-linear norm isomorphism**. Prove independence of the finite frame and compatibility with base change.
- Perform the normalized dual/evaluation cancellation to get **exactly**
  \(Q_2\otimes Q_1^\vee\simeq N_{E/S}(\omega|_E)\), hence identify the existing original S6 `originalCanonicalDivisorRatio` with the inverse of the **intrinsic** Deligne pairing on that \(E\). The sign is positive in the \(Q_2/Q_1\) orientation, negative for its dual. Do not replace this map by the already known Picard-class equality.

### Gate II — the genuinely NONTAUTOLOGICAL Mumford-13 comparison

The canonical-divisor cross-effect (even after Gate I) proves a line-valued realization of \(\langle\omega,\omega\rangle\); **it does not imply** \(\lambda(\omega^2)\simeq\lambda(\mathcal O)^{13}\). Construct the additional canonical Mumford comparison on the actual determinant complexes (via the geometric Mumford determinant calculation and its true functorial coherence). Prove independence of the choice of differential and effective divisor, including transitions between rational canonical divisors with poles, and descent where no global effective presentation exists. Fix the \(\pm1\)/unit normalization by original geometry, not by a free parameter.

### Gate III — the SAME section's integral orders

Use the actual nodal cotangent/dualizing calculations and the discriminant line of the original surface to prove
\(\operatorname{ord}_v(\mu)=\delta_v\) for **the same** canonical generic section from Gate II at every finite prime. Treat thickness, residue field degrees, singular lci correction and cross-chart gluing. Only then invoke `correctedMumfordTrivialization` and the absolute `RelativeRR` horizontal iteration; remove no hidden torsion/2-primary assumptions.

### Gate IV — the SAME map's metric and arithmetic-degree comparison

Complete intrinsic Grothendieck duality/trace and embedding independence, original algebraic-to-analytic H0/H1 and Serre cup/residue/oriented-integral compatibility (including signs/\(2i\) factors), and transport the original determinants to Quillen metrics and the actual Deligne/Green metric. Prove the Mumford comparison is an isometry with its required arithmetic normalization; then specialize the existing Noether ledger, setting the **proved** infinite defect to zero, to obtain the arithmetic-degree identity.

## 5. Integrity/next iteration

The current changes discharge a real LOCAL determinant/coefficient-multiplication interface and its formal naturality **as source candidates**. They do not close Gates I–IV. They are intentionally in narrow, new imports, outside the broad DRR compilation graph. No new axiom, sorry, arbitrary Mumford isomorphism, standalone Picard assumption, or claimed norm metric was inserted.

When permission to compile is eventually granted, run narrowly scoped source-bound kernel checks and ordinary recursive axiom audits **before** treating the new proof files as checked. Under the present instruction no such verification was attempted, and no Actions minutes were spent.


## 6. 2026-10-12 iteration: original omega frame-square and divisor pullback

**Source commits:** `afb355d6`, `1aa82406`, `7b2b5789`, `709da72d`, `a235f92a`, `091464a7`.
All new Lean files are **uncompiled source candidates**, and no CI/Actions/axiom audit was executed.

The new modules (kept narrow and outside the main DRR import graph) are:

- `RequestProject/Mumford/OriginalOmegaFrameSquareCoherence.lean`: for two *actual* frame families A,B of the SAME original sheaf on one cover, derives
  `gA_ij · u_j|ij = u_i|ij · gB_ij` from one genuine sheaf section, then derives the tensor-square equality and product of coordinates with factor `u_i²`.
- `OriginalOmegaSameCoverNormCoherence.lean`: instantiates this on the two actual omega frames `a.A` and `a.B` of the original arithmetic curve, and derives the reciprocal unit coefficient from those two frames.
- `OriginalOmegaFrameSectionTransport.lean`: constructs a real chart-section equivalence from the original `lineFrameIso` maps, with the exact coordinate law and its squared product.
- `OriginalOmegaFrameGaugeGroupoid.lean`: proves identity, three-frame composition, inverse units and squared composition from the same genuine sheaf-frame maps.
- `OriginalOmegaDivisorGaugePullback.lean`: uses `Scheme.Hom.app` and the existing `app_resO` to pull the original gauge, its cocycle, squares and inverse units to any geometric target.
- `OriginalS6OmegaDivisorFrameSquare.lean`: specializes to the ACTUAL finite Cartier divisor `E`; swapping the same original omega atlas frames gives the square cocycle and product-coordinate law on original finite-divisor sections, while the original S6 `omegaDivisorQuotient` and `omegaSquaredDivisorQuotient` determinant lattices remain identical.

**New precise partial result:** For one original finite frame atlas and its reversed frame presentation, multiplication of actual finite-divisor chart-section coordinates has the forced local scalar `u_i²`, and the square cocycle is the pullback of the original omega frame cocycle. This eliminates a *local normalization ambiguity* but does not by itself prove global descent.

**Gate I remains open in three distinct ways.** (1) The local coordinate relation must be upgraded to the full `B`-linear commuting square between the *original* `originalOmegaChartMultiplication` maps and `originalOmegaAtlasSectionChange`/squared change, including two unrelated covers via a common refinement. (2) The local positive exterior norm ratio `FiniteNormOriginalRatio.localOriginalPositiveNormRatio` must be identified with original S6 Q2/Q1 **as integral line maps** on all localizations, using `FiniteExteriorDeterminantLattice` and descent; retaining equal fractional ideals is insufficient. (3) The resulting normalized global positive norm line must be proved to agree with the intrinsic Deligne pairing under the SAME original canonical Cartier divisor and shown independent of the divisor presentation. Only after that does the non-tautological Mumford-13 section / vertical order work become available.

**Proof-integrity statement:** no complete global Mumford map, order formula for its canonical section, nor metric identity is claimed. New files were checked only for presence and absence of explicit `sorry`/`admit`/`axiom` declarations in the source, not by the Lean kernel.


## 7. 2026-10-12 continuation: real section-tuple and S6 multiplication square

**Further source commits:** `ffbda7f1`, `c6c4b500`, `7a0284fe`, `952aed66`, `6316dc78`. All are UNCOMPILED; none is a Lean kernel verification receipt.

The previous same-cover coordinate equality was sharpened to an equality of the actual geometric `B`-linear multiplication maps on **whole compatible section modules**, with `B = Γ(E,𝒪_E)` for the same original finite-flat Cartier divisor.

1. `OriginalOmegaDivisorChartMultiplicationSquare.lean`: `chartGaugeLinearMap` is constructed by multiplying the true compatible-tuples of `ChartSec` by the frame-gauge coefficient, proving the new tuple still satisfies the REAL cocycle condition. `pullbackFrameChartGauge_mul` establishes the whole-section diagram using the prior original pulled-back gauge and the existing `Geom.chartSecMul`.
2. `OriginalOmegaDivisorChartGaugeEquiv.lean`: establishes that the whole-section gauge maps and their tensor-square counterparts are genuine `Γ(Y,W)`-linear **equivalences**; their explicit inverses are induced by reversing the original sheaf frames, not chosen arbitrary maps.
3. `OriginalS6OmegaDivisorProductCocycle.lean`: `originalOmegaSquaredCocycle_eq_product` identifies the original `ω²|E` chart cocycle with the square of the actual pulled-back `ω|E` cocycle, and `originalOmegaChartMultiplication_tmul` records the existing normalized section multiplication on decomposable tensors.
4. `OriginalS6OmegaDivisorMultiplicationNaturality.lean`: specializes the whole-section diagram to the actual original nonacyclic S6 `omegaDivisorQuotient` and `omegaSquaredDivisorQuotient` chart-section coefficient models. The output is `originalOmegaS6FrameChange_multiplication_square`, the FULL `B`-linear commuting square between `originalOmegaChartMultiplication` under reversal of two real frames on the same cover.
5. `OriginalS6OmegaDivisorNormNaturalityInput.lean`: `originalOmegaS6FrameChange_norm_hMult` converts that actual forward square to the exact inverse-map equation required by the existing `FiniteNormSquare.localNormSquareAlongMultiplication_natural`, with no new abstract norm comparison premise.

**Revised Gate I frontier:** The fixed-cover original frame-change `hMult` is now supplied as an explicit source-level theorem candidate; it is NOT YET a kernel-verified theorem. Need (i) cross-cover naturality using actual common refinements of the original `ω` sheaf, (ii) localization of the actual finite-flat divisor B and its actual quotient-section modules to finite free modules over height-one local bases, (iii) normalized identification of those local exterior determinant lines with the original global S6 integral determinant lattices `Q1,Q2`, and (iv) global sheaf/line descent to the intrinsic norm-defined Deligne pairing. Do not interpret a Picard class, fractional ideal equality or this fixed-cover section-level diagram as the global Mumford-13 isomorphism.

**DRR frontier stays separate:** construct the non-tautological canonical Mumford-13 generic section from the original determinant complexes, prove its discriminant orders on ALL actual vertical fibres, obtain the global integral line isomorphism, and prove the original Quillen/Deligne metric normalization and arithmetic-degree identity.


## 8. 2026-10-12 cross-cover step: genuine original omega common refinement and Cech models

**Commits:** `04f0310b`, `372e9e83`, `597e47f2`, `93ac2c03`, `d6eced83`.
**Execution:** NO Lean compilation, Lake, Actions, or executed axiom audit. These are source-level proof candidates, not new kernel verification receipts.

### New nonduplicative geometric inputs

- `OriginalOmegaTwoAtlasRefinement.lean`: from two arbitrary, potentially unrelated original finite affine omega atlases `a,b`, creates the actual common intersection cover `W_(i,j)=a.U_i ∩ b.U_j` and TWO true restricted omega-frame families. Cover equality follows from the two original covers, and affineness uses the project's existing `isAffineOpen_inf_of_isSeparated`—not a new axiom. It derives the forced original omega frame-gauge cocycle and its tensor-square counterpart on the mixed refinement.
- `OriginalS6OmegaTwoAtlasNormNaturality.lean`: packages the two distinct ORIGINAL omega frame systems on this common cover in one true `AffineCommonFrames`; reuses the previously proved original S6 `B`-linear multiplication square and its correctly oriented `hMult` for the SAME original Cartier divisor. This is a refinement-level diagram, not by itself independence of the initial charts.
- `OriginalS6OmegaTwoAtlasRefinementComparison.lean`: constructs actual original omega|E and omega²|E sheaf comparisons `chart(a) → chart(mixed_a) → chart(mixed_b) → chart(b)`, then proves BOTH equal the pre-existing direct original sheaf atlas comparisons. It also proves the unmodified original S6 quotient determinant lattices `Q1,Q2` are shared by the original/refined chart data. Equality of fractional lattices is not yet a normalized norm-map equality.

### Existing native Cech tools explicitly reused

- `OriginalS6OmegaTwoAtlasCechRefinement.lean`: uses `ClosedImmersion.arithmeticCurve_isSeparated` to derive affineness of the common refinement from the original projective embedding, constructs two actual `Curves.FiniteAffineCover` objects and their common cover, restricts the original omega frames, and uses the **existing** `Curves.cechRefine` and `cover_refine_isQuasiIso` to construct two actual original `omega` Cech quasi-isomorphisms to the SAME common complex.
- `OriginalS6OmegaTwoAtlasCechModelTransport.lean`: applies the **existing** `Curves.GeomModel.refine` to each original finite-free Cech model; `arithCohomology_refine_independent` then gives their actual H0/H1/H2 comparison equivalences on the common refinement, without deleting the H1 torsion.

### Critical gap now isolated

The abstract and actual-model cohomological *refinement* comparison is no longer an unsupported premise **as source-level candidates**. Nevertheless, Gate I is **not finished**: prove naturality of the outer original-to-refinement **multiplication** maps (not only of the underlying sheaf changes), identify the actual R-linear normalized determinants of these native Cech quasi-isomorphisms with the ORIGINAL arithmetic S6 `Q1,Q2` determinant-line maps, pass through localization of finite projective B-module sections and the native local exterior-norm producer, then globalize to a functorial integral norm/Deligne-pairing equivalence. Direct equality of underlying integral lattice coordinates is not enough; graded determinant signs, torsion, base change and dependence on canonical divisor presentations remain important.

Only after that can the genuinely NONTAUTOLOGICAL global Mumford-13 section, the SAME section's orders at the vertical bad fibres and its Quillen/Deligne norm comparison be claimed. None is claimed by this iteration.


## 9. 2026-10-12 iteration: native original S6 atlas determinant recovered and specialized

**Source commits:** `a882f682`, `c0a27225`, `7b870070`, `a2dcb2f2`, `91af37ec`. All NEW files are uncompiled source candidates; no Lean/Lake/Actions/axiom audit executed.

### Important dependency correction

The earlier gap ledger treated *general cross-cover integral determinant transport* as missing. That was inaccurate as a description of the **existing** repo. The following existing native declarations already construct it from the true `O_K`-linear geometric Cech restriction and integral cone determinant, with explicit signed/graded normalization:

- `SerreLambda.curveCoverModelComparison`, `curveCoverModelDeterminant`, `curveCoverModelDeterminant_comp`, `curveCoverModelDeterminant_id` (`RequestProject/SerreLambda/CurveCoverModelComparison.lean`). These compare finite projective complexes on independently chosen affine covers and prove the actual line-map composition/identity by the geometric refinement homotopy.
- `SerreLambda.coverToCommonCechModel`, `curveAnchorModelDeterminant_eq`, `coverToCommonCechModel_sourceDeterminant` and `coverToCommonCechModel_determinant` (`CurveCoverGeometricModels.lean`). These identify that cover comparison with the original chosen S4/S6 common-Cech determinant model (including the original signed alternating/ordered convention).
- `SerreLambda.curveCoverModelLift` and `curveCoverModelLift_witness` (`CurveCoverModelLift.lean`). They construct a model on any target cover by **retaining P0, P1 and d literally**, while constructing the actual geometric augmentation by a projective lift.
- `Curves.cechRefineR`, `cechRefineR_isQuasiIso` (`BaseLinear/SchemeAction.lean`). These provide the actual original-base-ring `O_K`-linear Cech refinement, not only the earlier `Z`-linear comparison.
- `SerreLambda.quasicoherentCechRefineR_isQuasiIso` (`QuasicoherentCoverDeterminant.lean`) supplies refinement independence on original affine covers without assuming the omega sheaf has a chosen trivialization on the projective anchor cover.

These tools remove the need to invent a second geometric determinant formalism. Do NOT confuse them with an already completed norm/Deligne pairing comparison or a Mumford isomorphism.

### New original-family integration

- `OriginalS6OmegaTwoAtlasOKRefinement.lean`: specializes the native `cechRefineR` to the two original omega atlases and their actual common intersection refinement, proves both map to the identical original `O_K`-linear Cech complex by genuine quasi-isomorphisms and recovers the old `Z` restrictions on the nose.
- `OriginalS6CanonicalCoverDeterminant.lean`: constructs `originalS6AtlasDeterminant` from an arbitrary `O_K` finite projective Cech model to the original `arithmeticLambdaLine C L hL`, using the literal `curveAnchorOrderedModel` of the chosen S6 `commonCechFiniteModel`. `originalS6AtlasDeterminant_natural` is the existing three-cover determinant composition specialized to that original S6 line, and `originalS6AtlasDeterminant_eq_originalS4` attaches its scalar and grading to the native original S4 comparison. The same construction applies to `omega` and `omegaSquaredSheaf`.
- `OriginalS6CanonicalCoverLift.lean`: lifts the original S6 chosen finite model to any genuine cover with P0/P1/d literally unchanged; authors `originalS6AtlasLiftDeterminant_eq_refl` deriving the identity determinant normalization from the native geometric lift witness and determinant composition.
- `OriginalS6TwoCoverDeterminantIdentity.lean`: derives that the native cross-cover determinant comparison of those TWO retained original S6 models is the literal identity, for omega and omega² separately.
- `OriginalS6MumfordRatioCoverTransport.lean`: uses the constructed atlas determinant maps, original integral `unitSerreLambdaEquiv`, and `originalCanonicalDivisorRatio C E hCanon` to construct a real original S6 canonical-divisor ratio on arbitrary finite-projective omega/omega² atlas models, landing in precisely the ORIGINAL `Q2^vee tensor Q1` quotient determinant line. This does not postulate a geometric norm map or Mumford section.

### Updated critical frontier

**Cross-cover S6 determinant comparison:** existing native theorem family supplies the full algebraic machinery; its specialization and exact identity normalization on the original omega/omega² lines have now been *authored as new source-level candidate adapters*. This is much narrower than previously recorded.

**Still truly missing in Gate I:** (1) attach the local positive finite-norm exterior map over all height-one localizations to these original S6 quotient determinant-line maps as actual integral maps, not just equality of fractional ideals; (2) prove the real multiplication-naturality of outer refinement arrows on the original Cartier-divisor chart-section modules, including global cover comparison and base change; (3) descend to the intrinsic geometric norm-defined Deligne pairing and prove independence of the canonical divisor presentation and all 2-primary/integral signs.

**Still truly missing in Mumford/DRR:** the NONTAUTOLOGICAL canonical exponent-13 generic Mumford comparison on the original determinant complexes, finite vertical orders for THAT SAME section, its global integral corrected isomorphism, and its precise Quillen/Deligne isometry and arithmetic-degree identity. The canonical divisor cross-effect alone does not give exponent-13; do not make that circular inference.

**Verification boundary:** no newly written Lean proof in this section has been compiled or kernel checked at the user's explicit direction. Neither a source-level named theorem nor an absence of `sorry` is a certification receipt.


## 10. 2026-10-12 iteration: positive *map-level* norm in the original local determinant ideals

**Source commits:** `b299f2e9`, `82c2d86f`, `0ccfdff4`, `4a2ba54b`, `c2d13968`, `7e6359c3`.
**Execution:** no Lean/Lake compilation, CI/Actions, or axiom audit. The new files are SOURCE CANDIDATES, not kernel certification receipts.

### Material proof candidates authored (not just proposed arrows)

1. `RequestProject/Mumford/LocalPositiveNormDeterminantIdeal.lean`
   - Composes the true finite-local-algebra positive norm map `localOriginalPositiveNormRatio` (for genuine `m : P ⊗_B P ≃ₗ[B] T`) with three native `finiteExteriorDeterminantLattice` maps.
   - Constructs an **R-linear equivalence of the actual determinant-IDEAL modules**, with correct dual directions,
     `det_R(T) ⊗ det_R(P)^dual ≃ det_R(P) ⊗ det_R(B)^dual`, where `det_R(M) := detIdeal cM (canLattice R K M)`.
   - Authors a proof of independence from all three auxiliary integral bases and the original finite B-algebra basis, holding the three ORIGINAL generic-fibre reference bases fixed; P's freeness over B follows from the pre-existing semilocal theorem.
   - Unlike earlier `FiniteNormOriginalRatio`, the target and source are now in the original determinant IDEAL construction used to define the S6 data. **The base is still local.**

2. `RequestProject/Mumford/LocalPositiveNormS6DeterminantData.lean`
   - Specializes the actual local determinant-ideal map to the native `IntegralDeterminantData.ofBasis` lattices, using the **existing literal** `lattice_eq` fields. This is a real O-local linear equivalence, not a Picard equation, with basis independence inherited from the prior map.
   - The finite-module assumptions are explicit and legitimate (derived for the actual original divisor modules by item 3), instead of relying on typeclass inference from invertibility alone.

3. `RequestProject/Mumford/OriginalS6DivisorFiniteProjectiveNormModules.lean`
   - For the **actual original** arithmetic relative Cartier divisor E, defines B = Γ(E,𝒪_E), P = Γ(E,ω|_E) in its original S6 chart coordinates, and T = Γ(E,ω²|_E) in the SAME frame atlas.
   - Derives `Module.Finite (𝓞 K)` and `Module.Projective (𝓞 K)` for B, P, T using native finite-flat H0 and actual H0-to-chart equivalences; derives `Module.Invertible B P` and `Module.Invertible B T` via the genuine affine chart-frame producer.
   - Retains `m : P ⊗_B P ≃ₗ[B] T` as the already constructed original chart multiplication; also derives finite-projectivity of the actual balanced tensor module using `m`, instead of assuming a global free basis.
   - No false assertion that Dedekind-projective B/P/T are globally free.

4. `RequestProject/Mumford/OriginalS6DivisorPositiveNormClass.lean`
   - Specializes the pre-existing `curveNormLine_eq_normClass` to the SAME actual original S6 omega / omega-squared coefficient modules, checks `Det(T) Det(B) = Det(P)^2` using genuine chart multiplication, and compares with the intrinsic finite-flat norm class and native Steinitz classes.
   - This verifies the POSITIVE sign of the **intrinsic norm class**; it deliberately does **not** substitute Picard equality for the still missing global map-level norm comparison.

### Exact remaining Gate I work

The remaining missing arrow is now the **global localization/descent of that particular local actual line map**:
- at each height-one point of `Spec (𝓞 K)`, form the true local B/P/T coefficient modules by base change from the finite-projective global geometric modules, derive their local freeness, and construct their true localized multiplication map;
- compare each local `IntegralDeterminantData` basis and `detIdeal` with the localization of the GLOBAL ORIGINAL S6 quotient data `originalOmegaQuotientChartData` (Q1) and `originalOmegaSquaredQuotientChartData` (Q2), retaining the exact generic scalar and sign;
- prove local maps agree under original atlas changes **and on overlaps** using the existing `originalOmegaS6FrameChange_norm_hMult`, actual common refinement, and the native `localNormSquareAlongMultiplication_natural` (including the positive dual-cancellation mates);
- descend these maps to a single functorial global integral equivalence `Q2 ⊗ Q1^dual ≃ N_{E/S}(omega|_E)`, and identify the right-hand line with the intrinsic geometrically defined norm-Deligne pairing. Prove choice independence for canonical-divisor presentations.

None of the subsequent non-tautological global exponent-13 Mumford section, its original vertical/discriminant orders, or Quillen/Deligne metric normalization is closed by this iteration.


## 11. 2026-10-12 height-one localization iteration — living gap ledger established

**Current remaining gaps:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md`. This stable file is the authoritative CURRENT frontier and MUST be updated on each subsequent Mumford iteration; this historical document keeps completed iteration details.

**Source-only commits:** `1eed2de6`, `98f4942c`, `4832041c`, `9479b3ad`, `decf0cd3`, `aeed8e2f`, `01f4c6b0`.

1. `OriginalS6DivisorHeightOneLocalModules.lean`: from the genuine original finite projective global Cartier-divisor B/P/T modules, authors height-one R_v-localized **finite free** structures and actual local bases. Constructs the original H0-to-chart localization equivalences by genuine tensor base change.
2. `OriginalS6DivisorHeightOneMultiplication.lean`: uses the native `PairingMaps.extendedInsertion` and original geometric omega multiplication to construct **B_v-linear** multiplication on the real localized B_v-modules and its normalized pure-tensor formula. Invertibility comes from the original B-module and base change, not a local norm map assumption; the local positive exterior norm map is instantiated for this product.
3. `OriginalS6DivisorHeightOnePositiveNorm.lean`: derives a local B_v-frame for omega, aligned R_v bases for B_v/P'_v/T'_v using the genuine multiplication, generic Frac(R_v) bases, and authors the positive local map in native S6 `IntegralDeterminantData` conventions; it is NOT the localization of original GLOBAL Q1/Q2 without further proof.
4. `OriginalS6DivisorHeightOneFractionField.lean`: constructs an **O_K-algebra equivalence** `Frac((O_K)_v) ≃ K` using the *existing* fraction-field universal property, with normalization on each original O_K coefficient, avoiding a generic-scalar choice.
5. `OriginalS6DivisorHeightOneGenericTensor.lean`: constructs the **actual O_K-linear module map**
   `Frac(R_v) ⊗_R_v (R_v ⊗_O_K M) ≃ K ⊗_O_K M`
   by cancellation and original O_K-field transport. Specializes it to the literal original S6 omega/omega² quotient H0 generic fibres and connects the actual localized Cartier coefficient modules through the existing geometric H0-to-chart equivalences.
6. `OriginalS6DivisorHeightOneH0Generators.lean`: authors precise *generator* normalization for both original omega|E and omega²|E H0 sections:
   `(1 ⊗ (1 ⊗ h))` transported through the actual localized H0-to-Cartier map gives exactly `1 ⊗ h` in the ORIGINAL global S6 K-generic module.

**Remaining mathematical obstruction:** Extend that generator normalization to the actual R_v-canonical lattice and its top exterior using ORIGINAL chosen S6 generic bases; compare the induced determinant IDEAL with the base localization of the true global Q1/Q2 lattices (not just a Picard class); prove the resulting local positive norm map agrees across primes and different geometric omega atlases; descend to the global integral norm-defined Deligne pairing and prove canonical-divisor choice independence. The non-tautological Mumford-13 section, its vertical orders, and Quillen/Deligne metric and arithmetic-degree comparison remain open.

**Proof certification:** NO Lean compilation, Lake or Actions, and NO axiom audit were run. All newly authored modules are source candidates. Status labels in `docs/MUMFORD_REMAINING_GAPS_CURRENT.md` are intentionally not `verified` or `closed` for these candidates.


## 12. 2026-10-12 G1.8 actual local Cartier determinant ideals in original global S6 coordinates

**Authoritative current ledger:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md` (checkpoint H2). Update it at every iteration.

**New source candidates, all uncompiled:**

1. `OriginalS6DeterminantScalarExtension.lean`: attaches the existing `detIdeal_scalarExtension` to the *original* `IntegralDeterminantData.lattice_eq`. Proves exact S-span of original determinant ideal on the same K-generic module, and map-level transport with the ORIGINAL basis and the *explicit* normalized determinantScalar when changed.
2. `OriginalS6DivisorQuotientDeterminantSpan.lean`: specializes the same identity to the original global geometric divisor quotient Q1=det H0(E,omega|E) and Q2=det H0(E,omega²|E), keeping the actual original chosen S6 generic bases fixed and the positive Q2⊗Q1^dual orientation explicit.
3. `OriginalS6HeightOneCanonicalLatticeMap.lean`: proves by tensor induction that the complete R_v-canonical lattice is generated by the images of the same original sections `1⊗(1⊗m)`, and that a normalized true R_v-linear equivalence sends the entire lattice to the span of the original canonical lattice (not just individual generators).
4. `OriginalS6HeightOneSLinearGenericLattice.lean`: uses pinned Mathlib `FractionRing.algEquiv (R_v) K` to construct a direct R_v-linear local generic tensor equivalence, with a theorem fixing each generator and the entire lattice, plus omega/omega² original H0 specializations. This avoids relying solely on an O_K-linear semilinear field comparison.
5. `OriginalS6HeightOneDeterminantIdealBridge.lean`: obtains explicit height-one local module action and scalar-tower laws and composes the complete-lattice map with the original S6 determinant-ideal formula, deriving Q1/Q2 local determinant-ideal equations on the ACTUAL global H0 source.
6. `OriginalS6HeightOneActualSectionLattice.lean`: uses the *actual* original `H0ToLocalAlgebraSections` to move from base-changed H0 to the real local finite Cartier coefficient P'_v/T'_v; proves equality of their whole canonical lattice images with the original S6 canonical spans.
7. `OriginalS6HeightOneActualDeterminantIdeals.lean`: obtains the exact source-level statements `originalOmegaActualQ1DetIdeal_heightOne` and `originalOmegaSquaredActualQ2DetIdeal_heightOne` for the geometric original local coefficient modules, in unchanged original S6 reference bases and unchanged original global determinant ideal lattices.

**Source commits:** `326e9235`, `b1850f98`, `d0062be6`, `36ce5258`, `b7ba8a10`, `0f509872`, `9817b382`, `3a5e4c1f`. `0f509872` exported the genuine local module/tower comparison declarations for downstream reuse.

**Mathematical status:** The original local whole-lattice/determinant-ideal localization equalities are now AUTHORED as candidate Lean theorems. They are not verified by the kernel. The **actual positive norm map** `originalOmegaLocalS6PositiveNorm` still uses locally chosen Frac(R_v)-basis coordinates and MUST be compared to these K-reference ideal lines via an explicit semilinear determinant-scalar formula; verify that the scalar ratio is independent of local choices and that the original multiplication section-square normalization is retained. Only then start genuine overlap compatibility and R_v-local-to-global descent, and finally the non-tautological Mumford-13 and Quillen/Deligne identity.

**No compilation, Lake, GitHub Actions, or axiom audit was executed. No new branch was created.**


## 13. 2026-10-12 G1.8 semilinear determinant scalar and real positive norm generator

**Living remaining-gap ledger:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md`, checkpoint H3. Update that file on EVERY Mumford iteration; do not let this append-only audit substitute for an accurate current G1.8–G3 status.

**New source-only mathematical work (no Lean/Lake/Actions/axiom audit):**

- `OriginalS6SemilinearReferenceDeterminant.lean` (`3784368b`, repair `95d0e17a`): establishes actual field-equivariant determinant formula on genuine `Basis.mapCoeffs` vectors, with normalized determinantScalar and principal determinant-ideal change in arbitrary fixed K-reference basis.
- `OriginalS6HeightOneSemilinearGenericEquiv.lean` (`abb6e006`): proves true Fv-to-K semilinearity of the previously constructed *geometric* local tensor/H0 comparison, then upgrades it to a genuine K-linear equivalence by transporting the K-action along the canonical field equivalence. The map is not arbitrarily chosen.
- `OriginalS6HeightOneReferenceBases.lean` (`a2fb6f89`): maps the true original Cartier Bv/Pv/Tv integral bases, first by base change to Fv, then by field-coefficient equivalence and the actual H0 generic map, into the fixed ORIGINAL S6 K-vector spaces.
- `OriginalS6HeightOneNormReferenceScalars.lean` (`c11c7dc2`, repair `8528dd6f`): measures the local-vs-original K-basis change by the NATIVE `determinantScalar`, explicitly reindexes finite basis indices so signs are visible, proves `δ_B,δ_P,δ_T ≠ 0`, and derives the exact positive norm-coordinate factor `ρ_v=δ_P²/(δ_T δ_B)` and the equation `(δ_T/δ_P) ρ_v=δ_P/δ_B`.
- `OriginalS6HeightOneNormalizedIdealGenerators.lean` (`9bd6ccfa`): proves the S-canonical local lattice transported from the ACTUAL integral frame has unit determinant ideal in that transported basis; uses this and the previous original S6 exact lattice equation to derive `span_S(p.lattice)=span_S{δ(p,b)}`, retaining the original global p.basis (not merely the Picard class).
- `OriginalS6HeightOneActualReferenceGenerators.lean` (`b2c3a6ab`): produces `span_(R_v)(Q1)=span_(R_v){δ_P}`, `span_(R_v)(Q2)=span_(R_v){δ_T}`, and `span_(R_v)(det B)=span_(R_v){δ_B}` on the true original curve, original Cartier E, and genuine local coefficients, with positive Q2/Q1 and P/B line types.
- `FiniteNormPositiveRatioGenerator.lean` (`02ad065c`): proves the positive quotient-line mate `ratioFromNormSquare` sends `x⊗f_Y` to `y⊗f_Z` when the true multiplication square sends `x⊗z` to `y⊗y` and the dual original basis functionals are normalized. Applies it to native `localOriginalPositiveNormRatio` on actual geometric finite-algebra exterior vectors, with coefficient exactly ONE.
- `OriginalS6HeightOneActualPositiveNormGenerator.lean` (`5912c726`): specializes this coefficient-one POSITIVE NORM LINEAR MAP statement to the same ACTUAL original Cartier height-one Bv/Pv/Tv and multiplication used to construct the normalized δ_B/P/T scalars.

**Remaining G1.8 mathematical gap is now specifically the *conjugacy of the actual positive norm map* with the field/linear reference transports, including exterior and contravariant dual functoriality:**
the source-local true map is unit normalized, and the original basis conversion factor is precisely `δ_P²/(δ_T δ_B)`, but the two facts must be combined in a commuting diagram of **actual integral tensor/dual line equivalences**. This diagram must retain reindexing signs, confirm compatibility with genuine original atlas change under localization, then descend to an integral global `Q2 ⊗ Q1^vee → N(omega|E)` line equivalence. No global norm/Deligne comparison, Mumford-13 section, vertical order or Quillen metric is claimed.

**Verification:** source files were pushed directly to `codex/mumford-branch` using `[skip ci]`; no Lean kernel check, Lake compilation, GitHub Actions, or axiom audit. No new branch.


## 14. 2026-10-12 G1.8 actual integral positive norm map conjugacy

**Current living frontier:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md`, checkpoint H4, which MUST be updated on every subsequent Mumford iteration.

**New mathematical source modules, all on EXISTING `codex/mumford-branch`:**

- `FiniteNormPositiveCoordinateConjugacy.lean` (`644885c5`, focused source repair `b4ee7da2`): proves an R-linear map on `R ⊗_R Dual_R(R)` is determined by the genuine `1 ⊗ id` generator, and converts a geometric norm generator identity into equality of whole linear maps in determinant/contravariant dual-frame coordinates.
- `FiniteNormPositiveGeometricConjugacy.lean` (`b875bbad`): specializes the full map equality to the original `FiniteNormSquare.localOriginalPositiveNormRatio b m` formed from the ACTUAL B-linear multiplication and the SAME local R-bases.
- `FiniteNormPositivePrincipalConjugacy.lean` (`1ca5670b`): builds true linear equivalences from nonzero δT,δP,δB to the principal determinant ideal modules, including the dual sign/orientation, and proves actual positive norm whole-map conjugacy to the principal ideal normalized form.
- `OriginalS6HeightOneActualNormConjugacy.lean` (`899fff33`, repairs `169f11d2`, `b9a77e9c`): attaches those actual source/target transports to the PRECISE original global S6 `Q2⊗Q1^vee` and `Q1⊗det(B)^vee` localized ideal modules, via the previously derived exact δ-spans. **Defines** `originalS6HeightOnePositiveNormOnQuotients` as a conjugate of the PRE-EXISTING TRUE geometric height-one norm `originalOmegaLocalPositiveNormExterior`; separately derives equality with the original principal-coordinate line map on every element.
- `OriginalS6HeightOneActualNormGenerator.lean` (`37140880`): applies that whole-map equality to the true generator of the ORIGINAL S6 Q2/Q1 local ideal line, proves it maps to the actual P/B normalized generator, and keeps the previously determined generic K-coordinate factor `rho_v=δP²/(δT δB)`.

**Important mathematical distinction:** the newly authored G1.8 endpoint is a complete *source-level* equality of R_v-linear integral line maps (actual geometric positive norm conjugate versus original principal-ideal coordinate comparison), not just the earlier `ρ_v` numeric identity or class equality. The proof uses invertible local rank-one coordinate modules and contravariant dual normalization. But NO new file has been Lean-kernel-checked; without compilation these remain *candidates*, not independently verified Lean theorems. The original full DRR/Mumford isomorphism is NOT proved by this local map.

**NEXT MISSING G1.9:** Change-of-atlas and height-one descent of the same norm map. Derive actual localized B_v multiplication-natural squares for two genuine different original omega frame atlases, use the native `localNormSquareAlongMultiplication_natural`, prove the induced positive quotient/dual map commutes under original sheaf changes (including frame/permutation scalars), descend the now defined exact integral local Q2/Q1 map over the original Dedekind base, identify it with the intrinsic geometric norm-Deligne line, and prove canonical divisor presentation independence. Then tackle the non-tautological Mumford-13 section and its vertical orders and metric/arithmetic-degree comparison.

**Execution:** No Lean compilation, no Lake, no GitHub Actions, no axiom audit; all commits include `[skip ci]`; no new branch was created.


## 15. 2026-10-12 G1.9 true localized mixed-refinement norm naturality

**Living CURRENT frontier:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md`, H5; the living file is updated EACH iteration. This historical ledger is cumulative but not a replacement for tracking unresolved gaps.

**Existing branch:** `codex/mumford-branch`. No Lean compilation, Lake, CI/Actions, new branch, or axiom audit.

**New uncompiled source candidates and mathematical endpoints:**

- `OriginalS6HeightOneMultiplicationNaturality.lean` (`e3aadc94`): proves a generic scalar extension lemma for a *genuinely commuting* original B-linear multiplication square using `DRR.PairingMaps.extendedInsertion_tmul` on actual tensors; instantiates that lemma on original dualizing Cartier P,T and true height-one B_v; then instantiates at the real common pairwise intersection cover of two unrelated original affine omega atlases. It is not a postulated hMult or Picard equality.
- `OriginalS6HeightOneNormSquareNaturality.lean` (`f0ff96e7`): derives native inverse hMult from the previous FORWARD original B_v multiplication square, then invokes existing `FiniteNormSquare.localNormSquareAlongMultiplication_natural` on actual locally free Cartier coefficient modules to derive equality of whole exterior determinant maps, including two-atlas mixed refinement.
- `FiniteNormPositiveRatioNaturality.lean` (`d10a39bf`, small correction `8d2be878`): proves a positive tensor/dual quotient naturality lemma from the true norm square. The calculation retains the contravariant omega factor `u.symm.dualMap` and original finite-algebra determinant inverse, and upgrades a correct generator identity to a WHOLE integral R-linear map equality using `tensorDualSelf_linearMap_ext`.
- `OriginalS6HeightOnePositiveNormNaturality.lean` (`ad09bc11`): instantiates this positive quotient-line naturality on the original geometric B_v/P'_v/T'_v frames and original omega multiplication, including for the two genuinely distinct omega atlases on their mixed common refinement.
- `OriginalS6HeightOneAtlasChangeGroupoid.lean` (`0b9225ff`, corrections `989dbbc4`, `b54a77e1`): builds original B_v-linear *arbitrary-atlas* omega and omega² change arrows via base change of the actual original geometric sheaf-section isomorphisms, exact pure-tensor formulas and candidate triple-atlas cocycles. The section cocycle proof is explicitly based on `Scheme.Modules.Hom.comp_app` and the native `LinearEquiv.baseChange_trans`.
- `OriginalS6HeightOneAtlasRefinementFactorization.lean` (`a0f65a82`): applies those true local section maps to factor the change of an arbitrary original atlas a→b through the actual intersection frames m, swapped frames m', and the outer arrows a→m and m'→b, simultaneously for omega and omega².

**What remains truly open in G1.9:** (i) identify the genuine middle sheaf-defined change m→m' with the inverse of the genuine frame-gauge B_v map m'→m used by the prior positive norm square; (ii) prove the **outer** a→m and m'→b actual multiplication diagrams on the original sheaf charts, not merely equality of the underlying original S6 Q1/Q2 determinant ideals; (iii) assemble all positive quotient/dual maps through the three arrows as equality of the SAME original S6 local Q2/Q1 norm, with its fixed δ_T/δ_P/δ_B reference factors and no covert sign; (iv) prove triple-overlap coherence and global descent to an actual integral line equivalence over `O_K`. Then G1.10 global norm line; G1.11 Deligne/presentation; G2 non-tautological Mumford-13 and vertical orders; G3 Quillen metric/DRR arithmetic degree.

**Verification boundary:** No new theorem in this iteration is Lean kernel certified; all results above are source-level proof candidates. The user instructed no compilation.


## 16. 2026-10-12 G1.9 exact original intrinsic multiplication bisection and atlas transport cocycles

**Living gap ledger:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md` checkpoint H6, updated in this iteration and required every subsequent iteration. No Lean/Lake/Actions, no new branch, and no axiom audit; all additions are **uncompiled source candidates** rather than kernel-certified proofs.

**Commits (original `codex/mumford-branch`):** `064ecb00`, `a913be4b`, `0c6b605b`, `c80bd00c`, `6a8cc35d` (dual composition-order correction), `37d0042b`, `fc74d7c3`, `ecde7316` (sheaf composition proof correction).

**Mathematical changes:**

1. `OriginalS6AtlasIntrinsicSectionComparison.lean` proves via native `appLinearEquiv` and real `Scheme.Modules.Hom.comp_app` that two geometric chart presentations of ONE original restricted omega (or omega²) sheaf act on exactly the SAME original intrinsic section. No arbitrary transition scalar is chosen.
2. `OriginalS6HeightOneIntrinsicSectionGroupoid.lean` constructs actual B-linear intrinsic original omega/omega² section-to-chart equivalences, proves the canonical original arbitrary-atlas section change equals `intrinsicChart_a.symm.trans intrinsicChart_b`, and transports this exact identity along B→Bv to the original true height-one Cartier modules. The proof deliberately retains `rsLinearEquiv` and native sheaf component composition, not Picard-class data.
3. `OriginalS6AtlasIntrinsicMultiplicationBisection.lean` constructs the ACTUAL chart-induced multiplication `μ_a` on the ONE fixed original intrinsic B-module `Γ(E,E^*ω)⊗_BΓ(E,E^*ω)` to `Γ(E,E^*(ω²))`; proves the full original outer a→b multiplication diagram is equivalent to **one exact equality `μ_a=μ_b`** of those concrete B-linear maps. It does not claim the latter proved.
4. `OriginalS6HeightOnePositiveAtlasTransportGroupoid.lean` builds the ACTUAL exterior determinant and inverse-dual source/target line transports of the original Bv-linear omega/omega² atlas changes. It authors identity and triple-atlas composition (using native `exteriorMapEquiv_trans`, `TensorProduct.congr_trans`, `LinearEquiv.dualMap_trans`). Dual composition-order mistake was corrected within this iteration; Bv itself remains fixed.
5. `OriginalS6HeightOneIntrinsicMultiplicationLocalization.lean` constructs `extendedInsertion Bv μ_a` and authors the exact Bv-linear diagram identifying it with the previously constructed original localized chart product. It proves localized outer multiplication naturality is precisely an equality of these SAME original intrinsic multiplication maps after localization.
6. `OriginalS6HeightOneOuterPositiveNormBisection.lean` takes just that one specific geometric equality `extendedInsertion Bv μ_a = extendedInsertion Bv μ_b`, derives the *actual* localized original Bv-multiplication square and hMult, invokes native `localNormSquareAlongMultiplication_natural`, and then derives equality of the entire original POSITIVE quotient/dual norm maps using the previously built `ratioFromNormSquare_natural_of_normalizedFrame`. It is a conditional consumer; it does **not** assume the norm square itself.

**Precise still-open G1.9 source theorem:** Prove that two chart-induced multiplications `μ_a,μ_b` on the SAME original `Γ(E,E^*ω)` module are the same genuine multiplication. Its correct proof should use the real `RelativeCanonical.chartTensorPresheafMap` / `chartTensorIso` and functoriality of the ORIGINAL sheaf tensor product and `pullbackChartIso`, checked after refinement onto the actual pairwise intersection cover via `Geom.chartSecMul_res`. Once that geometric input is proved, the new full-map positive norm consumer removes BOTH outer multiplication naturality obstructions without assuming equality of determinant classes or an externally supplied comparison scalar.

**Independent follow-through still required:** compare original positive line-map atlas transport with the fixed ORIGINAL S6 δB/δP/δT determinant ideal coordinates, including finite permutation signs and actual triple overlaps; descend actual height-one local maps to the global `Q2⊗Q1^dual` norm line; identify the intrinsic Deligne pairing and canonical divisor presentation independence. Mumford-13 and its actual vertical orders, Quillen/Deligne metric and arithmetic-degree DRR endpoint remain OPEN.

**Verification limitation:** source-only commits use `[skip ci]`. Absence of explicit `sorry` does not establish successful elaboration or formal proof.

**H6 focused source correction (`384ac646`):** repaired redundant unused-atlas arguments when invoking the localized intrinsic multiplication factor theorem. This was source inspection only; no kernel check and no change to remaining geometric G1.9 obstruction.


## 16. 2026-10-12 H7 — actual omega outer chart restriction/multiplication on the original Cartier divisor

**Authoritative current ledger:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md`, H7. Update the living ledger on EVERY subsequent Mumford iteration; this document records chronological proof attempts.

**New source candidates (existing Mumford branch; NO compilation):**

- `OriginalS6ChartRefinementMultiplication.lean` (`9c0847c6`, `dead8d7d`): constructs a concrete Γ(X,⊤)-linear restriction map between genuine compatible chart-section modules under a specified refinement `V_j ≤ U_(τj)` with *literal* cocycle transition restrictions; proves on all original section elements that `res(s*t)=res(s)*res(t)` and proves strict functoriality through successive cover refinements. This is a section-level theorem, not a norm-map identification.
- `OriginalS6ChartRefinementCocycle.lean` (`919c21db`): proves those cocycle transition restrictions for actual original omega line frames using `lineTransition_res`, extends the proof along a genuine Cartier immersion via `app_resO`, and specializes to the actual left/right pairwise common refinement of two different original omega atlases, for BOTH omega and omega². The latter uses the genuine original product-cocycle identity.
- `OriginalS6OuterChartMultiplication.lean` (`add99147`): instantiates those original restricted cocycles as four actual Cartier chart-section maps, then proves real `B=Γ(E,𝒪_E)`-linear section-multiplication squares for the left and right outer *restriction* maps using `originalOmegaChartMultiplication_tmul` and `TensorProduct.ext'`. These are stronger than class identities and involve true chart sections on the actual original Cartier E.

**Remaining G1.9 blocker:** identify each of these freshly constructed literal refinement/restriction section maps with the *canonical* original intrinsic sheaf atlas-change equivalences used in H6 (`originalOmegaAtlasSectionChange`, squared analogue), via actual `lineFrameIso`/ `pullbackChartIso` naturality and actual chart tensor multiplication. In the middle identify framed-gauge inverse or derive all intrinsic multiplications `μ_a` from one intrinsic tensor map. These are not consequences of the new restriction-level squares without the comparison. Only then transfer to the actual localized B_v positive norm and the fixed S6 Q1/Q2 ideal coordinates, prove norm atlas naturality/cocycle, and descend to global G1.10. G1.11, G2 and G3 remain open.

**Certification:** All H7 declarations are uncompiled source candidates. NO Lean compilation, Lake, CI/Actions, or axiom audit, and no new GitHub branch. The user requested source-only progress, not a green build.


## 17. 2026-10-12 H8 — native sheaf refinement maps, original-curve gauge and Cartier pullback factorization

**Current authoritative log:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md`, checkpoint H8. Subsequent work MUST update this CURRENT ledger as well as this historical record.

**Pushed uncompiled source candidates to the SAME original Mumford branch:**

- `OriginalS6LineFrameRefinementComparison.lean` (`d3e9ab89`): for an original line sheaf F and genuine original frames A restricted from U to V, proves the concrete componentwise global chart-refinement map equals the original intrinsic lineFrameIso comparison, not an arbitrary line map. Derives bijectivity of the actual refinement and builds its R-linear equivalence.
- `OriginalS6CurveOmegaRefinementGauge.lean` (`b2298430`): specializes to the real original omega sheaf on the arithmetic curve C with two unrelated finite affine atlases a,b. Identifies each original a→left/b→right refinement with the SAME intrinsic sheaf on C, proves the true middle left→right change is the inverse of the native original frame gauge, and authors the full original-curve a→left→right→b section-change factorization.
- `OriginalS6ChartRefinementSheafMap.lean` (`98d11a18`): extends the previous concrete chart restriction formula to ALL opens W, proves compatibility with sheaf restrictions, constructs a real `Scheme.Modules` morphism, and proves its top section component literally equals the original H7 restriction map. This repairs the logical insufficiency of considering only global section maps when the next consumer is the actual sheaf pullback functor.
- `OriginalS6LineFrameRefinementSheafIdentity.lean` (`53e267db`): proves the genuine sheaf morphism agrees with `lineFrameIso(U,A).hom ≫ lineFrameIso(V,A|V).inv` on EVERY open, and transports that equality through the native `Scheme.Modules.pullback` functor.
- `OriginalS6CartierSheafRefinementFactor.lean` (`88764c12`, focused source repair `3af14de6`): factors the ACTUAL original S6 Cartesian divisor omega atlas sheaf iso into `pullbackChartIso(a)^-1`, the pullback of the original-curve intrinsic frame comparison, and `pullbackChartIso(b)`; expands the original curve map into two TRUE refinement sheaf maps plus native middle gauge. The source repair removes an unused E parameter from source references and avoids relying on a possibly unsupported `Functor.mapIso_comp` simplification name.

**Precise remaining geometric obstacle (G1.9):** Prove native `pullbackChartIso` NATURALITY under the H8 concrete refinement morphism. The condition is an equality of real sheaf maps, on original Cartier E:

```
 E^* Chart_C(a)       -- E^*(rho(a,left)) -->       E^* Chart_C(left)
    | pullbackChartIso(a)                            | pullbackChartIso(left)
    v                                                v
 Chart_E(a|E)           -- rho(a|E,left|E) -->       Chart_E(left|E)
```

(and the right/b and squared-omega analogues). The required maps all exist as native original sheaf morphisms; this is not a supplied abstract norm-line map. Prove equality by testing actual local `chartUnitFrame` through `pullbackChartAdj`/`pullbackChartIso` and the native frame-image theorems, then use the real H7 outer multiplication squares to establish the original INTRINSIC atlas multiplication naturality `mu_a=mu_b`, true B_v positive norm naturality and fixed S6 integral coordinate compatibility. Only then attempt G1.10 global gluing and G1.11 canonical Deligne/presentation comparison.

**Remaining:** G1.9 is PARTIAL; G1.10/G1.11 and G2/G3 still open, with NO kernel certification of H8. No compilation/Lake/GitHub Actions/axiom audit/new branch.


## 18. 2026-10-12 H8B — original Cartier f^# section coordinates commute with real outer refinement

**Current living frontier:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md` (H8B); update it every subsequent iteration. This historical note distinguishes the original Cartier scheme map from the still-missing native sheaf-adjunction comparison.

**New source-only original mathematical work:**
- `RequestProject/Mumford/OriginalS6ChartPullbackRefinementNaturality.lean`, commit `2dd70efa`: constructs the ACTUAL chart-section pullback on every original open W from the true ring homomorphism `f.app`; proves its overlap cocycle from `app_resO` and `map_mul`; proves the exact original-square equality of section coordinates `refine_Y(f^#s)=f^#(refine_X(s))` for EVERY original compatible s.
- `RequestProject/Mumford/OriginalS6CartierPullbackRefinementCoordinates.lean`, commit `c57cda1e`: instantiates that native equation for the ORIGINAL arithmetic curve C, its actual finite-flat Cartier divisor E and both independently chosen omega atlases a,b. Proves FOUR explicit left/right E.ι^# squares for omega and its squared product cocycle on all original opens W; no artificial chart scalar or Picard comparison is introduced.

**Specific remaining G1.9 source theorem:** For the ORIGINAL chart section s (not an arbitrary free module), prove the concrete equality
```
 (pullbackChartAdj f g hU).app W s
     = chartPullbackCoordinates f U g W s
```
by unfolding the native `pullbackChartAdj` as `chartMap` on genuine pulled-back `chartUnitFrame` images, using `chartMapSection_restrict` and native chart restriction normalization. This equality on all W, combined with H8B, gives true `pullbackChartIso` sheaf-refinement naturality and thus identifies the H7 concrete section restriction with the canonical original Cartier atlas sheaf change. Only THEN use the H6 conditional original positive norm consumer, the existing true B_v multiplication and S6 original δ reference coordinate conjugacy to prove G1.9 and global height-one norm descent (G1.10).

**Unchanged mathematical gaps:** G1.9 native adjunction/frame comparison, local norm atlas equality and gluing; G1.10 integral global norm; G1.11 intrinsic Deligne and divisor choice; G2 Mumford-13 section/vertical orders; G3 Quillen/Deligne metric/arithmetic-degree. All new H8B declarations are uncompiled proof CANDIDATES. NO Lean/Lake compilation, CI/Actions, axiom audit or new branch.


## 19. 2026-10-12 H8C/H8D — original native Cartier pullbackChartIso naturality and canonical omega outer arrows

**Current remaining-gaps log:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md`, checkpoint H8D. It is the authoritative CURRENT gap ledger and must be updated every Mumford iteration; this is the chronological detail.

**New source-level proof candidates pushed to existing `codex/mumford-branch`:**

- `OriginalS6NativePullbackChartAdjCoordinates.lean` (`f88cdd06`): derives the actual pulled-back chart `f^#` coordinate formula for the existing original adjunction-built `pullbackChartAdj` by its native `chartMapSection_restrict`, true `chartUnitFrame` and normalized `chartSections_chartUnitFrame` properties.
- `OriginalS6NativePullbackChartRefinementSquare.lean` (`d1302ad9`): proves the actual original pushforward adjoint naturally commutes with both concrete chart refinements; applies the PINNED adjunction `homEquiv_naturality_left/right` to derive `pullbackChartIso_refinement_natural` as a sheaf-level map equality. No arbitrary norm line or Picard class enters.
- `OriginalS6CartierNativeOmegaRefinementSquare.lean` (`032912c2`, arity repair `5ff87739`): instantiates this square on the actual original Cartier E with two independent original omega atlases a,b and proves both a→left and b→right sheaf squares; the global-section components are EXACTLY the H7 original B-linear outer omega restrictions.
- `OriginalS6CartierNativeOmegaSquaredRefinementSquare.lean` (`8273d3d9`): repeats the precise native sheaf-map attachment for the ACTUAL original squared product cocycles omega² of the SAME two frames on both outer a,b refinements, and identifies their global components with the real H7 squared restrictions.
- `OriginalS6CartierOmegaOuterCanonicalArrow.lean` (`87285215`): compares the native Cartier pullback square with the earlier original-Cartier atlas factorization, and proves the concrete original omega outer E-sheaf refinement maps are exactly the **canonical** original `originalOmegaAtlasSheafChange` morphisms, not simply freestanding restrictions.

**Source corrections:** `31719fe8` explicitly imports native `OriginalS6DivisorAtlasChanges` for the original Cartier factorization; `5ff87739` repairs omission of an unused E argument from the true curve-only refinement definitions.

**Remaining genuine G1.9 gap now:** Prove the **omega² tensor SHEAF naturality**, not merely multiplication on original compatible chart-section tuples. The original `originalOmegaSquaredRestrictedChartIso` is defined by `(pullback E.ι).mapIso(sheafTensorIso f.symm f.symm ≪≫ chartTensorIso)` and native `pullbackChartIso`. Its naturality under a→left and b→right must be deduced from true `sheafTensorMap`, `chartTensorPresheafMap`, and the full W-wise H7 chart refinement multiplication before identifying the squared outer E arrows with canonical original `originalOmegaSquaredAtlasSheafChange`. Separately identify canonical same-cover E atlas middle change with the native squared original framed gauge (or prove intrinsic μ invariance directly). Then consume the H6 actual B_v positive norm naturality with both contravariant dual factors and exact original S6 δ-source/target maps, prove triple-overlap cocycle and global height-one descent. Only then pursue G1.10/G1.11 and Mumford-13/metric endpoints.

**IMPORTANT:** All new source declarations remain **UNCOMPILED CANDIDATES**; no Lean/Lake compilation, GitHub Actions/CI, axiom audit or new branch. No G1.9/global theorem is represented as kernel certified.


## 20. 2026-10-12 H9 — original squared tensor sheaf/refinement naturality and two TRUE height-one outer positive norm squares

**Current living gap register:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md`, H9, updated in this same iteration. All declarations below are SOURCE CANDIDATES, not kernel checked.

**Mathematical progress authored on the existing Mumford branch:**
1. `OriginalS6ChartTensorPresheafRefinement.lean`, `cab6371e`: proves the literal original `chartRefinementAt` preserves actual products `chartSecMul` on EVERY open W, then promotes that to `chartTensorPresheafMap_refinement`, an actual natural-transformation square using the pinned `PresheafOfModules.Monoidal.tensorHom` pure tensor formula and `TensorProduct.ext'`.
2. `OriginalS6ChartTensorSheafRefinement.lean`, `120ec826`: proves the NATIVE `sheafifyUnderlyingIso` counit is natural and uses actual module sheafification to turn the previous presheaf square into `chartTensorIso_refinement_natural`: the original `chartTensorIso` of true sheafified tensor products is compatible with real cover refinements.
3. `OriginalS6LineFrameSquareSheafRefinement.lean`, `8a8b5cd9`: proves compatibility of original `sheafTensorIso` of actual lineFrameIso inverses with literal frame restrictions, and hence the full original squared-tensor chart presentation `originalLineFrameSquareChartIso_refinement`, without introducing an independent squared line.
4. `OriginalS6CurveOmegaSquaredTensorRefinement.lean`, `6183aefc`: specializes the full original squared sheaf comparison to each of two unrelated original affine omega atlases a,b restricted to pairwise intersections (a→left, b→right) of the ORIGINAL arithmetic LCI curve, retaining original tensor-square normalization.
5. `OriginalS6CartierOmegaSquaredOuterCanonicalArrow.lean`, `d51e259a`: combines those TRUE original squared curve sheaf equations with the previously constructed NATIVE Cartier `pullbackChartIso` refinement squares. Both original H7 omega² Cartier E section restrictions are now SOURCE-CANDIDATE equalities of SHEAF MORPHISMS with the original S6 canonical omega² atlas-change arrows.
6. `OriginalS6CartierCanonicalOuterMultiplication.lean`, `750e96b3`: proves all four original Cartier global-section restriction maps (omega and omega² on left/right) are exactly the corresponding canonical B-linear atlas section-change equivalences, then uses the actual original H7 `chartSecMul` tensor-product naturality to construct the two genuine CANONICAL original B-linear multiplication squares on original E.
7. `OriginalS6HeightOneCanonicalOuterPositiveNorm.lean`, `fd69bb82`: pushes those actual canonical B-linear original multiplication squares through the pinned `extendedInsertion_multiplication_square` to the genuine localized B_v-algebra at each height-one arithmetic prime, derives intrinsic local multiplication equality using existing bisection, and consumes the previously constructed H6 positive exterior/inverse-dual norm comparison. Produces `originalOmegaLeftHeightOnePositiveNorm_natural` and `originalOmegaRightHeightOnePositiveNorm_natural` as equalities of the ACTUAL local R_v-linear positive norm maps, with the true original finite divisor E and no assumed norm square.

**Exact remaining G1.9:** The two outer arrows now have true source candidates for the complete local norm naturality. The original MIDDLE same-cover frame/gauge arrow must still be identified with the inverse CANONICAL Cartier atlas arrow (omega and squared omega), so that the existing H5 same-cover positive norm square can be inserted with correct orientation into the true a→left→right→b atlas factorization. Compose all three ACTUAL R_v-linear maps using original determinant/inverse-dual atlas cocycle; compare the same result on the unchanged original S6 δ-reference ideal lines, prove triple-overlap and global descent. These are **not** established merely by the H9 outer squares.

**Downstream OPEN:** G1.10 global genuine norm line; G1.11 intrinsic Deligne pairing/canonical divisor choice independence; G2 genuine exponent-13 Mumford section/vertical orders; G3 Quillen–Deligne metric and arithmetic-degree identity.

**Certification boundary:** No Lean compilation, Lake build, GitHub Actions/CI, or axiom audit; no new branch. All H9 theorem declarations remain uncompiled source candidates; the absence of explicit `sorry` is NOT kernel proof.


## 21. 2026-10-12 H10 — original canonical middle gauge and full arbitrary-atlas height-one positive norm naturality

**Authoritative CURRENT gap register:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md`, checkpoint H10. Keep it updated at the END of EVERY subsequent Mumford iteration, not only this historical audit.

**Source-only progress on existing `codex/mumford-branch`:**

1. `OriginalS6MiddleGaugeSheafMap.lean` (`710d3d7d`): upgrades the native original same-cover frame gauge on WHOLE chart-section tuples to a real module-sheaf morphism, proves restriction naturality and exact true `chartUnitFrame` coefficient, then compares the original curve B→A frame gauge with the intrinsic `lineFrameIso(B).hom ≫ lineFrameIso(A).inv`.
2. `OriginalS6MiddleGaugeNativePullback.lean` (`058a909f`): proves a NATIVE `pullbackChartIso` sheaf diagram natural for the true geometric omega gauge after arbitrary scheme pullback f, by checking native `pullbackChartAdj` image of the original chart frames at every original U_i and applying the original genuine `Scheme.Modules.pullbackPushforwardAdjunction`.
3. `OriginalS6MiddleOmegaCanonicalGauge.lean` (`2ac17569`): applies the true original Cartier E.ι pullback and `originalOmegaAtlasSheafChange_eq_pulledbackCurve`; identifies the exact ORIGINAL S6 canonical middle omega Cartier SHEAF map, its B-linear global sections, and its actual B_v scalar extension with the pre-existing true omega frame gauge. Source direction is `swap(a)→a`; its inverse is required for the original a→mixed→swap(mixed)→b factorization.
4. `OriginalS6ChartTensorNaturalityCore.lean` (`e863e20c`): reuses native module sheafification counit naturality to convert a TRUE presheaf multiplication diagram into genuine `chartTensorIso` naturality for ANY concrete chart sheaf maps. This is a proof reduction to an independently checkable presheaf endpoint, not a new opaque tensor axiom.
5. `OriginalS6MiddleGaugeSquaredTensorSheaf.lean` (`dbf04d39`): constructs real original squared gauge `u_i²` on ACTUAL omega² chart sheaves; proves `gauge_(u²)(s*t)=gauge_u(s)*gauge_u(t)` on EVERY open W; derives whole-presheaf naturality and actual sheafified tensor `chartTensorIso` naturality; uses original `sheafTensorIso` to show the canonical intrinsic original omega² chart presentation has exact same squared gauge.
6. `OriginalS6ChartGaugeNativePullback.lean` (`f79982b9`): generalizes true native original `pullbackChartIso` gauge naturality from the original line-frame case to ANY actual cocycles g,h and concrete gauge u, using true f.app coefficients and `chartUnitFrame`; thereby handles original squared cocycle without assuming that omega² is an independent line with chosen basis.
7. `OriginalS6MiddleOmegaSquaredCanonicalGauge.lean` (`170186b8`, source fix `7ae7e124`): attaches both REAL squared tensor sheaf and generic gauge-pullback naturality to the exact original S6 `originalOmegaSquaredRestrictedChartIso` on the original Cartier E; identifies canonical middle squared sheaf atlas arrow with f^#(u_i²), then with the native original B-linear `originalOmegaSquaredS6FrameChange` and its B_v scalar extension. The repair removes a wrongly included unused Cartier-E parameter from the curve-only squared gauge producer.
8. `OriginalS6HeightOneFullAtlasPositiveNorm.lean` (`1d925a97`): proves the REAL original middle B_v multiplication diagram in canonical S6 atlas arrows by rewriting the old H5 frame square with BOTH true new middle identifications. Derives `originalOmegaHeightOneIntrinsicMultiplication_allAtlases` by composing the two H9 original outer multiplication squares with the middle square on the common intersection cover; no equality of norm maps is assumed. Applies the H6 actual original positive norm producer to obtain `originalOmegaHeightOnePositiveNorm_allAtlases`, the FULL R_v-LINEAR naturality of the real original finite-divisor positive norm for arbitrary distinct original omega atlases at EACH height-one v, including all inverse-dual factors.

**CRITICAL STATUS CHANGE:** The local geometric atlas obstruction is now addressed as an authored theorem candidate (not Lean-certified). The genuine original source/target exterior norm maps are canonical with respect to the actual original sheaf atlas arrows at fixed v at SOURCE level. This is not yet the actual original S6 global Q2/Q1-to-norm **ideal** map independent of atlas, because the previously authored H4 finite-exterior→original fixed K-ideal transports carry actual δB/δP/δT chosen-reference scalars.

**Precise remaining G1.9 → G1.10 bridge:** Prove the original source and target H4 `originalPositiveNormS6SourceTransport`, `originalPositiveNormS6TargetTransport` are NATURAL under the original sheaf atlas changes (with correct dual variance), preserving the exact original δ_B,δ_P,δ_T factors. Those identities, together with `originalOmegaHeightOnePositiveNorm_allAtlases`, must yield a LITERAL equality `originalS6HeightOnePositiveNormOnQuotients C E a v = originalS6HeightOnePositiveNormOnQuotients C E b v` on the SAME fixed original S6 fractional ideal modules `Q2 ⊗ Q1^dual` and `Q1 ⊗ det(B)^dual`. Then prove triple-overlap consistency and GLOBAL integral Dedekind descent to the intrinsic norm (G1.10), independently of the chosen canonical divisor E (G1.11).

**Still open:** G2 true generic exponent-13 Mumford section, all vertical/discriminant orders and corrected integral isomorphism; G3 SAME-map Quillen/Deligne isometry and arithmetic degree. None of these is implied by the local atlas candidate.

**Verification boundary:** ALL H10 Lean modules are source candidates. No Lean compilation, Lake build, GitHub Actions/CI, or axiom audit; no new branch. No claim of formal kernel verification or completion of full DRR.


## 22. 2026-10-12 H11 — reference determinant basis cocycle versus geometric frame-square

**Living current gap register:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md`, checkpoint H11; it MUST be updated every Mumford iteration. This is the chronological detail.

**Critical discovery:** The H10 all-atlas equality `originalOmegaHeightOnePositiveNorm_allAtlases` is on actual geometric Rv exterior/dual determinant lines. H4's separate `originalPositiveNormS6SourceTransport`/`originalPositiveNormS6TargetTransport` are built from local bases and nonzero δT/δP/δB in the original fixed S6 K-generic bases. Because chosen local frames can differ among atlases, the H10 map equality does NOT on its own imply equality of the fixed-original-S6 ideal maps. Exact determinant-coordinate transition factors must be tracked.

**New authored Lean modules (SOURCE CANDIDATES, NO BUILD):**

- `OriginalS6HeightOneAtlasReferenceScalarBisection.lean` (`f0409db0`, `fc313c6b`, `fbbf92c6`): constructs the original δ reference determinant basis transitions from native `determinantScalar_trans`, retaining the SAME original `Fin p.rank` and original chosen `IntegralDeterminantData.basis` for each of Q1/Q2/B. Derives exact true original K-based scalar law `ρ_v(a)=ρ_v(b)·cP(a,b)²/(cT(a,b)cB(a,b))`, and proves the corresponding **if-and-only-if** condition `ρ_v(a)=ρ_v(b) ↔ cP²=cT·cB`. Neither implication assumes the desired norm-map equality.
- `OriginalS6HeightOneFixedIdealAtlasDescent.lean` (`c43718a6`): proves an exact **map-level** consumer: the H10 positive norm square plus independently proved source/target H4 determinant-ideal transport naturality imply `originalS6HeightOnePositiveNormOnQuotients(a)=... (b)` as an equality of ALL linear maps on the SAME original localized Q2/Q1 and P/B ideal modules. The source/target transport premises remain OPEN; they are NOT the desired norm conclusion.
- `FiniteNormSquareFrameTransitionScalar.lean` (`3090fabc`): uses actual rank-one free determinant frames in TWO genuine normalized squares `X⊗Z≃Y⊗Y` and `X'⊗Z'≃Y'⊗Y'` and their true commuting maps, to prove `cX·cZ=cY²` from the image of genuine frame generators. This is a concrete normalizing equation, not a supplied or tautological scalar.
- `OriginalS6HeightOneGeometricFrameTransitionSquare.lean` (`565c1426`): specializes the previous genuine quadratic identity to the actual original Cartier E localized at the chosen height-one prime v, with X=det(T_v),Y=det(P_v),Z=det(B_v), original actual finite norm multiplication, arbitrary original a,b atlas changes and the existing H10 multiplication naturality. Uses the NATIVE basis-independence of the local norm square to reconcile unrelated B_v bases and original geometric frame generators. Obtains `cT_geom*cB_geom=cP_geom²` **in Rv** at source level.
- `OriginalS6HeightOneAtlasReferenceDefectCocycle.lean` (`3e009cd2`): derives THREE-atlas cocycles for the exact original K-reference `cP,cT,cB` transition scalars and thus for the (possibly nontrivial) positive reference defect `D_v(a,b)=cP²/(cT cB)`, including `D_v(a,c)=D_v(b,c)D_v(a,b)`. This verifies the formal cocycle shape at source level but NOT `D_v=1`.

**Precise next mathematical proof, no deferral to abstract notions:** Prove the SEMILINEAR DET-BASIS COMPARISON for the same original S6 H0 spaces, i.e. identify (via the existing true `originalS6ActualLocalGenericKLinear`, `originalS6LocalIntegralBasisInK` and native `determinantScalar_mul_det`) the actual Rv-geometric frame-transition scalars with the ORIGINAL K-reference `cP,cT,cB` after the canonical algebra map `Rv→K`, including index reordering/permutation sign and the original B basis. This would transfer the real quadratic frame equation to the exact K-reference `cP²=cT cB`; then prove H4 source/target comparison transports are natural and apply the new H11 full-map descent lemma. Only after literal original fixed S6 ideal map atlas independence can the global Dedekind height-one gluing, norm-line/Deligne comparison and divisor choice-independence (G1.10/G1.11) be pursued.

**Downstream remain G2/G3:** non-tautological original Mumford-13 generic isomorphism/section, actual vertical/discriminant orders and integral correction, SAME-map Quillen/Deligne metric normalizations, arithmetic degree/DRR. No completion is inferred from H11.

**Certification:** All H11 modules are UNCOMPILED SOURCES on original existing Mumford branch, not kernel-verified theorems. No Lean/Lake, CI/Actions, axiom audit, or new branch.


## 23. 2026-10-12 H12 — repair the ORIGINAL S6 Fin-index normalization and semilinear exterior reference

**Living gap register:** `docs/MUMFORD_REMAINING_GAPS_CURRENT.md`, checkpoint H12, updated in this iteration. That file is the authoritative CURRENT remaining-gap list and must be updated on every future iteration.

**Key static audit finding:** The previous native `OriginalS6HeightOneNormReferenceScalars.localReferenceReindex` relied on `b.indexEquiv p.basis`, which in the pinned Mathlib `StrongRankCondition.lean` is built from a `Nonempty` witness of cardinality equality. Its independent choices for each atlas do NOT supply a common ordered bijection, so H11's proposed literal transition identification could contain untracked permutation signs. This is a normalization issue of OUR formalization, not a claimed defect in the mathematical source paper. H12 repairs the native producer in place instead of creating another inconsistent reference convention.

**Source changes committed to the ORIGINAL Mumford branch:**
- `OriginalS6HeightOneNormReferenceScalars.lean` (`53c8b781`): changes the ORIGINAL production `localReferenceReindex` to use `canonicalReferenceIndexEquiv p b := Equiv.cast (congrArg Fin (proof n=p.rank))`. The proof derives rank equality from the actual module bases, and the induced `Fin` cast has a fixed order for all bases of that rank. Adds source lemma `canonicalReferenceIndexEquiv_independent`.
- `OriginalS6FixedFinDeterminantTransition.lean` (`46a461da`): uses the genuine `Module.Basis.det_reindex` to show the corrected H11 scalar `originalLocalReferenceChangeScalar(p,b,c)` is EXACTLY `determinantScalar(b,c,id)` when b,c have common `Fin n`, without any additional sign. Specializes the corrected identity to actual original S6 Q1, Q2 and Cartier B.
- `OriginalS6SemilinearTwoBasisTransition.lean` (`dfe33701`): the exact F-to-K determinantScalar transition under a genuine field equivalence, two real local bases, their true F-linear coefficient map and K-linear transport, and actual commuting K-generic maps to the SAME original vector space. Uses pre-existing `semilinearBasis_det`; additionally proves the base-change determinant formula for actual integral coefficient maps.
- `OriginalS6ExteriorFrameScalarBridge.lean` (`cbf53481`): proves the NATIVE top exterior transition scalar `frameTransitionScalar (detCoordinate b) (detCoordinate c) (exteriorMapEquiv n u)` equals the ordinary determinantScalar of the underlying coefficient map, and carries that exact coefficient through Rv→Fv→K.
- `OriginalS6SemilinearExteriorFixedScalar.lean` (`9b4b9398`): composes the previous two ingredients into an exact one-line semilinear exterior determinant comparison, `fixedKDet=algebraMap Rv K(geometric exterior scalar)`, provided the two independently constructed ORIGINAL H0-to-S6 K-generic section maps form the actual commutative atlas diagram. This premise is not the desired norm-map comparison.
- `OriginalS6H0IntrinsicAtlasNaturality.lean` (`7df6692d`): constructs original geometric omega and squared omega H0-to-chart equivalences through the PRE-EXISTING true `quotientH0ToSections` and intrinsic original Cartier sheaf chart equivalences, and proves arbitrary atlas naturality from the previously checked `originalOmegaAtlasSectionChange_eq_intrinsic` and squared analogue.
- `OriginalS6HeightOneH0AlgebraNaturality.lean` (`59745da1`, corrected `987db0c3`): proves actual naturality of native nested tensor cancellation `(Rv⊗B)⊗_B P ≃ Rv⊗P` under an ORIGINAL B-linear chart change, by pure-tensor induction, then derives exact Rv-linear original intrinsic-H0-to-Cartier local coefficient diagrams for omega and omega². The focused source correction removes an invalid inverse application and uses the genuine cancellation/transitivity diagram.

**New narrowed mathematical frontier:** One ORIGINAL native comparison remains before invoking the semilinear scalar theorem directly on H11's `cP,cT,cB`: prove that `quotientH0ToChartSections`, defined via `PNCoh.HR_linearEquiv_of_iso` followed by `H0LinearEquiv`, equals the independently produced `quotientH0ToSections;originalIntrinsicOmegaChartEquiv` map (and squared analogue). Use native degree-zero functoriality `H0AddEquiv_comp_mk₀` rather than simply asserting definitional equality. Then carry the proven Rv-natural diagram through `originalS6ActualLocalGenericKLinear` to meet `semilinearExteriorFrameTransition_toFixedK` and obtain `cP²=cT*cB` in the unmodified original S6 K-reference coordinates, with the repaired common Fin order. Afterwards prove the H4 source/target actual fixed-ideal transport diagrams and deduce literal local atlas independence. G1.10 global norm/Deligne descent and all G2/G3 remain separate.

**Verification:** All sources are uncompiled proof CANDIDATES. No Lean compilation, Lake/Actions, GitHub CI, new branch or axiom audit; no H12 kernel certification or DRR completion claimed.

## 24. 2026-10-12 H13 — actual native S6 H0 chart adapter and fixed reference determinant quadratic

**Current authoritative gap log:** docs/MUMFORD_REMAINING_GAPS_CURRENT.md, H13. Update that living log at the end of every subsequent iteration; this audit is chronological.

The H12 frontier was an actual mathematical interface: the ORIGINAL quotientH0ToChartSections defined using PNCoh.HR_linearEquiv_of_iso and the native H0LinearEquiv was not yet shown equal to the independently constructed intrinsic Cartier section map. H13 builds the connecting proofs rather than declaring rank-equivalent generic spaces identical.

**New source-only modules pushed directly to codex/mumford-branch:**

- OriginalS6NativeH0SheafIsoNaturality.lean, 028c7f1e: compares the exact native derived H0 sheaf morphism to its original section map via the existing degree-zero H0AddEquiv_comp_mk₀ and H0LinearEquiv; no new comparison scalar.
- OriginalS6NativeH0ChartAdapterComparison.lean, 08510bd5: identifies the original S6 quotient H0-to-chart adapter with intrinsic Cartier sections followed by the same sheaf atlas chart iso; exact original omega and omega² specializations.
- OriginalS6NativeH0LocalAtlasNaturality.lean, 7baa8c33: proves the native original S6 H0-to-local coefficient comparison equals the genuine intrinsic H0 producer after original Rv tensor cancellation and is natural under arbitrary original omega atlases on the SAME Cartier E.
- OriginalS6NativeGenericKAtlasNaturality.lean, b6a514f1: builds a genuine K-linear atlas arrow out of the original Fv-linear local change by using sigma_v.symm for both K-actions; proves the exact K-generic ORIGINAL S6 H0 diagram for omega and omega².
- OriginalS6NativeLocalBasisScalarTransport.lean, 289de5d5: combines original S6 actual integral local bases and H12's semilinear determinant/exterior bridge to identify the original fixed-K basis determinantScalar with algebraMap(Rv,K) of the real geometric exterior transition.
- OriginalS6HeightOneFixedReferenceQuadratic.lean, 1882ae7a: specializes the comparison to the ACTUAL Q1 omega, Q2 omega² and Cartier B, whose H0 determinants retain the ORIGINAL fixed K-bases. Applies H11 real normalized finite norm-square quadratic to obtain source candidate cP(a,b)^2=cT(a,b)cB(a,b) and rho_v(a)=rho_v(b) for arbitrary original atlases, using H12's fixed Fin-cast normalization rather than independently chosen reindexings.

**Important limitation:** equality of the original K-reference scalar rho_v between atlases does not, by itself, establish equality of the WHOLE local original positive norm map on the fixed Q2 tensor dual(Q1) and Q1 tensor dual(det B) integral ideals. The independent H4 geometric-to-S6 source/target transport maps still need true Rv-linear atlas naturality, with the correct contravariant dual and exact delta normalization. H13 does not postulate or prove the two remaining diagrams.

**Next bisection:** prove the H4 source/target transport naturality directly from original fixed H0 generic-space diagrams, native finiteExteriorDeterminantLattice_wedge/basis_independent, and detIdeal_map_normalized. Apply existing H11 fixed-ideal-map descent consumer; then check triple-atlas and Dedekind height-one global gluing to a genuine integral norm line G1.10. Original Deligne/presentation independence G1.11, Mumford-13 section/vertical orders G2, Quillen/Deligne metric and arithmetic-degree DRR G3 remain OPEN.

**Verification boundary:** H13 source candidates only. NO Lean compilation, Lake, Actions/CI, axiom audit or new branch. Kernel certification and full Mumford/DRR completion are NOT claimed.