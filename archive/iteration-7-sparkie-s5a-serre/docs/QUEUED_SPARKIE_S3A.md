# Queued: Sparkie round S3A

User specification: 2026-10-01 23:42 UTC, message `Sentinel_d8516ae267988191a21256d2f5dafc33`.
Status: queued, not started. Order: canonical Aristotle/Sparkie semantic merge → S3A → S3B.
Aristotle independently owns F2, all-degree projective-space twist cohomology. Do not duplicate F2.

## Closed immersion pushforward, coherence, and derived-cohomology transport

### Starting point
Start only after the Aristotle/Sparkie merge has produced ONE canonical tree. The merged tree already contains actual P^N_R = Proj R[X_0,...,X_N], actual structure morphism to Spec R, finite standard affine coordinate cover, actual PNTwist R N n, actual homogeneous-localization chart sections, restriction naturality/transitions, actual N=1 comparison with existing P1Twist, earlier finite-cover/sheaf-cohomology machinery, O_K-linear geometric finite-projective models/codifferent duality, and P1 arithmetic benchmark. Do not define a second PNTwist, projective space, standard open, or structure morphism. Use the canonical merged implementation. Aristotle works in parallel on H^q(P^N_R,O(n)) for all q,n; do not duplicate it.

### Goal
For an actual number field K, projective flat relative curve X→Spec O_K, actual closed immersion over the base i:X↪P^N_(O_K), and actual invertible sheaf L, construct actual F=i_*L. Principal endpoint: actual coherent/quasicoherent pushforward and actual H^q(P^N,i_*L)≃H^q(X,L) for Mathlib derived-functor sheaf cohomology, with canonical O_K action. Do not attempt C7 yet.

### I. Repository and Git
New stacked branch, for example iteration-3-closed-immersion-cohomology, from the merged canonical branch. Do not rewrite merge history. Keep Aristotle F2 on a separate branch/PR. Every PR claim must correspond to a fresh compiler/audit receipt. Preserve verification scripts and source-hash discipline.

### II. Capability audit
Audit exact usable declarations for Scheme.Hom.pushforward; pushforward module sheaves; restriction of scalars along ringed-space morphisms; closed immersions; stalks of pushforward; stalkwise exactness; IsQuasicoherent; IsFinitePresentation; finite type/finite morphisms; direct image QC under affine/finite morphisms; direct image coherent under finite morphisms; induced maps/equivalences on Sheaf.H'; exact functors and preservation of injectives/derived functors. Record docs/CLOSED_IMMERSION_API_AUDIT.md and a checked Lean audit module. Do not stop at the audit.

### III. Actual pushforward
For actual closed immersion i:X⟶Y and L:X.Modules, use the actual O_Y-module pushforward i_*L. No abstract sheaf with fields asserting desired local properties. CI1: actual Γ(U,i_*L)≃Γ(i^{-1}(U),L), compatible with restrictions.

### IV. Exactness
CI2: prove closed-immersion pushforward exact in the required module-sheaf category. Preferred route: identify stalks; outside i(X) the stalk is zero; on i(X) identify the source stalk; then use stalkwise exactness. Instantiate an existing theorem if available. Do not assume an Exact instance. This is important for higher cohomology transport.

### V. Global sections
CI3: natural Γ(Y,i_*L)≃Γ(X,L). Preserve the actual O_K-module action from structure morphisms when Y=P^N_(O_K) and i is over the base, not merely an additive bijection. Naturality in L.

### VI. Derived transport
CI4: for every q, closedImmersion_sheafH_equiv:H^q(Y,i_*L)≃+H^q(X,L), using actual pushforward/global-sections maps and CI2/CI3. In the arithmetic case, prove the strongest genuine O_K-linear equivalence supported by the Sheaf.H' scalar API. Not only q=0,1; no rank/cardinality comparison.

### VII. Quasicoherence and finite presentation
For i:X↪P^N_R and invertible L, CI5:IsQuasicoherent(i_*L); CI6:IsFinitePresentation(i_*L), under correct Noetherian/finite-type hypotheses. Use the actual affine-local module description of a closed immersion (affine/finite). Never define coherent by cohomology finiteness. If there is no adequate global Coherent predicate, the canonical project notion is IsQuasicoherent plus IsFinitePresentation.

### VIII. Standard-chart algebra
For each U_j=D_+(X_j), identify (i_*L)|U_j with tilde of an actual finitely presented module over Γ(U_j,O). Construct M_j:=Γ(i^{-1}(U_j),L), or a proved-equivalent affine module. CI7: Module.Finite / finite presentation of M_j in the justified geometric scope. Prove overlap compatibility. This is input for next-round finite twist generators.

### IX. Base action
CI8: for R=O_K prove agreement among the action on H^q(X,L) from X→Spec O_K, on H^q(P^N,i_*L) from P^N→Spec O_K, and the action transported through CI4. A commuting theorem, not mere existence of module structures.

### X. Regressions
The identity closed immersion gives identity pushforward/cohomology maps. P1 embedded as itself recovers existing P1 cohomology objects. Pushforward of O_X gives the correct structure module. Add a closed point/finite closed subscheme if easy, checking higher transport; add the actual standard hyperplane P^(N-1)↪P^N if cheaply accessible. Do not introduce a complicated arithmetic curve merely for tests.

### XI. Exclusions
Do not prove H^q(P^N,O(n)), Serre vanishing, global generation of arbitrary coherent twists, finite twist resolutions, C7, relative duality, Quillen, or DRR. These are separate milestones.

### XII. Acceptance
Full project build; fresh builds of all new modules; forbidden scan for sorry/admit/axiom/unsafe/implemented_by; dedicated #print axioms for CI1–CI8; exact source hashes and logs. Never call a historical receipt fresh. Write SPARKIE_S3A_REPORT.md and NEXT_SPARKIE_S3B.md.

### Principal success
For actual i:X↪P^N_(O_K) and actual invertible L, prove actual QC/FP pushforward and an all-q cohomology equivalence with canonical arithmetic scalar action, from genuine geometry. No cohomology-finiteness hypothesis.

### Implementation warning
Exact pushforward and global-section identity alone do not justify a derived-functor equivalence. Establish the necessary injective/acyclic comparison in the category actually used by Sheaf.H'. An underlying abelian-sheaf closed-embedding route may supply the valid comparison; exact module-sheaf pushforward need not preserve injectives merely because it is exact.
