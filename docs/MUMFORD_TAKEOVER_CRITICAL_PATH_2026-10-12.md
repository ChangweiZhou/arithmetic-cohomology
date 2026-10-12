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
