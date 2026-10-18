# Faltings — active proof-dependency bisection, gap list, and first iteration

**Date:** 2026-10-12 (New York). **Repository:** ChangweiZhou/arithmetic-cohomology.
**Work branch:** \`codex/faltings-branch\` (existing; no new branch).
**Starting pinned branch HEAD:** \`48478e57f2df0fb2d2733fb71c6aa9114a173ffa\`.
**New work in this iteration:** five source modules:
\`ComplexFibreOriginalOrderedUniversalAffineFiltration.lean\`,
\`ComplexFibreOriginalOrderedUniversalCartierFiltration.lean\`,
\`ComplexFibreOriginalOrderedUniversalSmoothFamily.lean\`,
\`ComplexFibreOriginalOrderedUniversalSectionCartier.lean\`, and
\`ComplexFibreOriginalOrderedUniversalLocalQuotient.lean\`.
**Compiler/CI:** Not run, by scope. Treat the original five source files plus the subsequent five quotient/gluing source files as **U**, not kernel-proved.
**Papers:** *Calculus on Arithmetic Surfaces* (1984) and *Arakelov Geometry on
Degenerating Curves* (2021). Neither is claimed completely formalized.

## Classification and bisection rule

- **P:** a narrowly specified proof producer with retained source-specific successful checks,
  not a certificate of the whole project.
- **U:** an explicit source candidate with no matching pinned Lean acceptance (including
  all recently authored universal-double and current-iteration files).
- **C:** a conditional consumer deriving a downstream theorem from clearly named
  geometric/metric prerequisites.
- **M:** the necessary original-geometric or analytic map/theorem is absent, rather
  than a compiler issue.

For each endpoint, split the proof along its *true* hypotheses until the first missing
producer is reached. Algebra about arbitrary rings, numerical intersection tables, chosen
scalars, or hypothetical exact diagrams is not promoted to paper-level geometry.

## A. Active first critical path — 1984 Theorem 1(iii), then Theorem 3

### Bisect A1: the relative universal two-point divisor

**Constructed as U on the real original curve:**

- \`ComplexFibreOriginalOrderedUniversalDoubleDivisor\`: the actual
  \`B=X_C ×_{Spec(C)} X_C\`, \`T=X_C ×_{Spec(C)} B\`,
  two tautological *closed* sections \`s1,s2:B→T\`, the sheaf ideal
  \`I_D=ker(s1)ker(s2)\`, and the genuine subscheme \`D=V(I_D)→T\`.
- \`ComplexFibreOriginalOrderedUniversalDoubleSections\`: both points lift as
  actual \`B→D\` sections, including coincident points.
- \`ComplexFibreOriginalOrderedUniversalDoubleProper\` and
  \`...DoubleFinite\`: actual \`d:D→B\` is proper with at most two
  topological points per fibre, hence finite (U).
- \`ComplexFibreOriginalOrderedUniversalInsertion\`: real rank-one
  sheaf insertion short exact sequences for \`s1\`, \`s2\` and \`D\` (U).
- \`ComplexFibreOriginalDoublePointGlobalAffineComparison\` and
  \`...GlobalSubschemeChart\`: genuine *fixed-pair* affine quadratic comparison,
  not yet family-level base change (U).

**First missing edge M-A1:** a proof that **the actual finite map
\`d:D→B\` has \`d_* O_D\` locally free of rank two**, hence is finite flat
of degree two. The topological two-point bound does not prove length or flatness,
especially on the nonreduced diagonal.

The minimally sufficient scheme-theoretic route is:

1. **Now sourced (U):** derive \`SmoothOfRelativeDimension 1\` for the
   *actual* universal projection \`T→B\` from original generic-fibre smoothness
   and base change; derive on any chosen affine neighborhood of either true
   section point a refinement with a **produced regular Cartier generator**.
   These are in \`...UniversalSmoothFamily\` and \`...UniversalSectionCartier\`.
   **Still needed:** package the local equations into globally invertible
   ideal sheaves, with all original restriction-transition data.
2. The actual product \`I1 I2 ⊂ I1\` gives
   \`0→I1/(I1 I2)→O_T/(I1 I2)→O_T/I1→0\`.
   Prove sheaf-level compatibility with affine restrictions and identify
   \`I1/(I1 I2) ≅ (s2)_*(s2^*I1)\`. **No disjointness is required.**
3. Push forward to \`B\` along the already finite \`d\` and identify
   \`d_*O_D\` as an extension of two invertible \`O_B\` modules.
   Since the quotient is locally free rank one, split locally to obtain
   rank two and flatness (including collision).
4. Identify the fixed-pair base change with the existing
   \`Q_{z,w}\` quadratic algebra and prove determinant transitions
   for the \`(1,x)\` basis on intersecting real curve charts.
5. Prove scheme-theoretic involution covariance of \`I1 I2\` under the
   existing actual \`swap_B,swap_T\` and descend to the genuine symmetric square.
   **Avoid** the invalid shortcut “two reduced points therefore rank two.”

**This iteration closes a narrow mathematical predecessor, not M-A1:**

- New \`ComplexFibreOriginalOrderedUniversalAffineFiltration\` specializes
  \`DRR.InsertionMaps.SubmoduleFiltration.square\` to the **actual**
  \`Γ(U,O_T)\` ideals of the two universal sections, for every genuine affine
  open \`U⊂T\`. Both orders have the same original product kernel and
  four exact module rows, including the real quotient
  \`I1/(I1I2)→O_T/(I1I2)→O_T/I1\`.
- New \`ComplexFibreOriginalOrderedUniversalCartierFiltration\` derives
  \`t r ∈ (t)I2 ⇔ r∈I2\` for a regular Cartier generator, and the
  symmetric reverse-order result.
- New \`ComplexFibreOriginalOrderedUniversalSmoothFamily\` proves on the
  actual original relative total curve \`T→B\` (U) the dimension-one
  smoothness inherited from the original generic curve.
- New \`ComplexFibreOriginalOrderedUniversalSectionCartier\` applies the
  existing **genuine smooth-section theorem** on \`T→B\` to produce
  regular Cartier generators for both original tautological sections,
  at every parameter point and inside every prescribed affine chart (U).
- New \`ComplexFibreOriginalOrderedUniversalLocalQuotient\` composes the
  latter with the product-ideal cancellation: at every true ordered pair,
  on produced original principal charts, \`I1=(t)\` and
  \`t r ∈ I1 I2 ⇔ r∈I2\`; similarly in reverse (U).
- **Still missing:** the canonical *sheaf* quotient isomorphism, its
  compatibility on chart overlaps, pushforward of the line extension to
  \`B\`, and rank-two projectivity/flatness. Local regular generators
  and exact rows over \`O_T(U)\` are **not** automatically a globally
  finite-flat family over \`O_B\`.

### Iteration 2 (2026-10-12): explicit quotient, canonical tensor, overlap and restriction

Further work directly on the same original universal double family (all **U** source, none Lean-compiled):

1. **Local isomorphism:** `ComplexFibreOriginalOrderedUniversalAffineQuotientEquiv` constructs the actual `R/I2 → I1/(I1I2)` equivalence by `[r] ↦ [t r]`, including kernel equality and surjectivity.
2. **Cartier units:** `ComplexFibreOriginalOrderedUniversalCartierTransitions` derives a unique change-of-frame unit `t'=u t` for regular principal generators and proves its triple-overlap cocycle; instantiated on both original section ideals.
3. **Actual open restrictions:** `ComplexFibreOriginalOrderedUniversalAffineRestrictionSquares` constructs quotient-ring restriction maps for the three true original closed subschemes and commuting projection squares with the genuine `O_T(U)` restrictions.
4. **Original quotient covariance:** `ComplexFibreOriginalOrderedUniversalQuotientFrameChange` proves in the actual intermediate quotient that `[t' r]=[t(u r)]`, not just a scalar equality.
5. **Canonical, generator-free comparison:** `ComplexFibreOriginalOrderedUniversalTensorQuotient` specializes pinned `TensorProduct.tensorQuotEquivQuotSMul` after proving `I2 • top(I1) = inside(I1 I2,I1)`. Thus the *actual* original affine quotient has a canonical `I1 ⊗_R R/I2 ≃ I1/(I1I2)` comparison, and symmetrically for the other order.

**Narrowed first M-edge:** upgrade this CANONICAL affine tensor/quotient equivalence to an honest isomorphism of sheaf modules `I1/(I1I2) ≅ (s2)_*(s2^*I1)` with true restriction naturality. Establish invertibility of `I1` as an original sheaf, then push the actual exact sequence along finite `d:D→B` to derive rank-two locally free `d_*O_D`. Only then address the scheme-theoretic factor-swap/Sym² descent and actual S6 determinant filtration. **Neither finite flatness nor a paper endpoint is currently asserted.**

Detailed source inventory: [FALTINGS_BISECTION_ITERATION_2026-10-12_QUOTIENT_GLUE.md](FALTINGS_BISECTION_ITERATION_2026-10-12_QUOTIENT_GLUE.md).

### Iteration 3: global original Cartier ideals and split incidence evaluations (2026-10-12)

**Seven new Lean sources, all U (uncompiled), committed to the same Faltings branch:**

1. **Genuine invertible ideals:** OriginalOrderedUniversalInvertibleIdeal derives IsInvertible for both true tautological section ideal sheaves and their actual product, then constructs real locally rank-one module-sheaf frames on the original T. Unlike the earlier local equations, this handles ALL scheme points, including outside the support.
2. **Genuine iterated sheaf exactness:** OriginalOrderedUniversalIteratedInsertion applies existing DRR sheaf insertion to the actual first/second ideal lines, producing full short exact sequences with true pullback/pushforward quotient supported on the other section; the receiving lines on B are locally rank one. Their kernels are not yet identified with the original product ideal sheaf.
3. **Natural quotient restrictions:** OriginalOrderedUniversalProductQuotientRestriction builds semilinear original affine restriction maps on I1/(I1I2) and its reverse, from the actual sheaf ideal extension maps and Ideal.map_mul. No artificial coordinate transformation is assumed.
4. **Original pushforward comparisons:** OriginalOrderedUniversalBasePushforward derives π_*s_i*F ≅ F and π_*i_*O_D ≅ d_*O_D from original scheme morphism identities. It does NOT claim arbitrary exactness of π_*.
5. **True incidence:** OriginalOrderedUniversalIncidenceEvaluation proves the real lifts j1,j2:B→D closed immersions, exact sheaf insertion rows ON D, and original sheaf evaluation morphisms d_*O_D→O_B.
6. **Split original evaluation:** OriginalOrderedUniversalSplitEvaluation constructs each evaluation directly from original structure-sheaf maps and proves O_B→d_*O_D→O_B is the identity. This is a true section property, NOT rank-two flatness.
7. **Exact affine kernel:** OriginalOrderedUniversalAffineIncidenceKernel identifies ker(R/(I1I2)→R/I1) with the actual image of I1 modulo I1I2, and likewise in reverse, including the doubled diagonal.

**NEW FIRST MISSING EDGE:** globalize the affine incidence kernel on actual sheaf restrictions, identifying the second-stage categorical kernel with the original product ideal and constructing an exact **supported** sheaf row on T, then push it along the actual finite maps to B:
\[
0\longrightarrow s_2^* I_1
 \longrightarrow d_*\mathcal O_D
 \longrightarrow\mathcal O_B
 \longrightarrow0.
\]
The quotient morphism now has an actual geometric splitting. Once its *kernel* is shown to be the independently constructed invertible B-line, relative locally free rank two follows. Beware that the relative curve projection π:T→B is generally **nonaffine**, so simply pushing the previous iterated exact row containing I1 along π is unjustified; instead use the exact row of finite-supported sheaves.

Detailed mathematical/source ledger: [FALTINGS_BISECTION_ITERATION_2026-10-12_INVERTIBLE_SHEAF.md](FALTINGS_BISECTION_ITERATION_2026-10-12_INVERTIBLE_SHEAF.md).

**Evidence:** imports and explicit source holes checked statically; NO Lean/Lake/CI or kernel certification. No Faltings Theorem 1, 3 or other original paper-level endpoint is newly marked complete.

### Iteration 4 (2026-10-12): true global incidence-kernel and supported exactness

**Eleven newly committed source-only Lean modules, all U (not compiler checked),** construct actual original scheme-level and O_T/O_B sheaf-level incidence comparisons for D=V(I1 I2) on original ordered B:

- UniversalIncidenceKernelPushforward: actual d_* incidence ideal j1.ker is canonically the sheaf kernel of d_*O_D→O_B; also j2.
- UniversalIncidenceKernelLinearEquiv, UniversalIncidenceIdealAffinePullback, UniversalAffineIncidenceImageEquiv: actual ideal-image and quotient-kernel comparisons; source-level original global identity (j_i.ker).map i=s_i.ker and affine quotient image identities over every true original affine U via the original surjective ring map O_T(U)→O_D(i⁻¹U).
- UniversalEvaluationExact: actual base evaluation maps generate split short exact sequences on B, not merely scalar split formulas.
- UniversalIncidenceSheafMap and UniversalIncidenceSheafMapCoordinates: genuine original global ideal-to-incidence O_T-module morphism with an all-open characterization using the true scheme restriction maps.
- UniversalCompositeKernelEpi and UniversalIncidenceSheafEpi: use pinned Mathlib kernelCokernelCompSequence_exact for the genuine sheaf composite O_T→i_*O_D→i_*j_*O_B to deduce the canonical kernel map epi and identify it with the actual global incidence ideal map.
- UniversalNestedIdealExact: global source-level original exact rows 0→I_D→I1→i_*I(j1)→0 and the reverse, with the left term equal to the ACTUAL original sheaf ideal PRODUCT.
- UniversalSupportedIncidenceExact: apply existing closed immersion exact-pushforward to actual incidence sequences ON D, obtaining finite-supported source exact rows 0→i_*I(j1)→i_*O_D→s1_*O_B→0 and reverse, **not** by assuming the nonaffine π_* is exact.

**First M-edge M2a (still unproved):** identify the ACTUAL supported incidence ideal with the other original tautological Cartier line:
\[
  i_*\mathcal I(j_1)\ \cong\ (s_2)_*(s_2^*\mathcal I_1).
\]
Inputs now include original affine I1/(I1I2)≅j1.ker, true restriction maps, true global nested ideal exactness, and original second-section insertion. The next concrete producer is sheaf-level multiplication of ORIGINAL invertible ideals I1⊗I2≅I_D, together with identification of the original iterated section-restriction kernel. Do not substitute an abstract free-rank fixture.

**M2b:** push this supported line identification to the real ordered base B using section cancellation, deriving d_*I(j1)≅s2^*I1. The base evaluation map is source-level split/short exact already.

**M3 remains open:** only THEN deduce local rank two and actual Flat d from finite geometry, including the nonreduced collision diagonal. Neither a finite morphism nor a split evaluation by itself proves this.

Detailed record: [FALTINGS_BISECTION_ITERATION_2026-10-12_COMPOSITE_INCIDENCE_KERNEL.md](FALTINGS_BISECTION_ITERATION_2026-10-12_COMPOSITE_INCIDENCE_KERNEL.md).

**Scope:** no Lean/Lake/CI run and no new branch. Eleven new source candidates are U, not kernel-certified; the remaining Faltings 1984 arithmetic/analytic and 2021 degeneration endpoints stay open.

### Iteration 5 (2026-10-12): genuine original common Cartier atlas and tensor multiplication

**Eleven new Lean source modules; ALL U except two specifically conditional consumers C. No compilation.** The original actual ordered double divisor D=V(I1I2) remains the geometric target, including its nonreduced collision diagonal.

**Source-level original geometry now added:**

- Reuse pinned Mathlib Submodule.mulMap' for the LITERAL ideal multiplication I1(U)⊗I2(U)→ID(U). Derive local bijectivity by regular Cartier multiplication, proving both injectivity and surjectivity with real original affine ideals, not a chosen free line.
- Build semilinear original I1/I2/ID restrictions on all genuine affine inclusions and prove multiplication commutes with the actual ring restrictions on tensor generators.
- Produce around EVERY original T-point a simultaneous genuine affine chart carrying regular generators t1,t2 of both tautological section ideals, with ID generated by t1*t2 (diagonal t², not t). Construct the TRUE common affine COVER with three actual module-sheaf frames I1.toModules, I2.toModules, ID.toModules.
- Prove the REAL two-chart overlap: for any genuine affine refinement of any two original common Cartier charts, their first/second equation changes are by produced units u1,u2, and the original double-ideal equation changes by EXACTLY u1*u2, uniquely.
- Build the intrinsic original lineFrameCocycle objects of those THREE genuine ideal sheaves and specialize existing lineFrameIso/chartTensorIso. The global sheaf tensor iso is currently **C**: it depends on the one explicitly unsolved categorical-frame overlap equality, not a hidden axiom.
- Prove a separate source-level comparison of actual immersionIdealSheaf(s) versus (s.ker).toModules for the two genuine original closed sections by transporting the true image-subscheme isomorphism. Repair prior tensor-kernel source to use the correct carrier.
- Compose these real source sheaf maps to produce conditional product-ideal/insertion-kernel isomorphisms, and state their separate original MAP-INCLUSION coherence requirement. Also construct a genuine split biproduct decomposition d_*O_D ≅ ker(ev_j) ⊞ O_B without a flatness assumption.

**FIRST precise still missing producer M2a-1:** show that the *categorical* frame coordinates of the genuine original ID are the product of those of I1 and I2:
\[
g_{I_D}(p,q)=g_{I_1}(p,q)\,g_{I_2}(p,q)
\]
on the arbitrary common-chart overlap, not just for the principal generator equations. Use original affine overlap units and pinned sheaf separatedness, then discharge the explicit condition in TensorSheafDescent.

**Next M2a-2:** show the resulting **global** product ideal/insertion-kernel isomorphism commutes with the actual embeddings into the first ideal, using literal multiplication and real restriction maps. The equality is explicitly registered in ProductInsertionKernelBridge, not assumed.

**Then M2a-3:** from the two original already-source exact rows with this SAME kernel inclusion, identify their actual quotient sheaves i_*I(j1) ≅ s2_*s2^*I1 (and reverse).

**Then M2b/M3:** push that supported line to B, identify the true evaluation kernel with s2^*I1, and apply the already produced genuine sheaf biproduct splitting to prove rank-two local freeness and actual Flat d. Do not infer flatness from finiteness or split evaluation alone.

**Report:** [FALTINGS_BISECTION_ITERATION_2026-10-12_CARTIER_TENSOR_ATLAS.md](FALTINGS_BISECTION_ITERATION_2026-10-12_CARTIER_TENSOR_ATLAS.md). Direct source import paths, new-module dependency cycles, literal holes and delimiters were checked statically only; no Lean kernel or CI receipt, and no original 1984/2021 paper endpoint is marked complete. No new branch, no Parshin modifications.

### Iteration 6 (2026-10-12): original double Cartier cocycle source closed; inclusion map now first gap

The previously explicitly conditional original sheaf FRAME cocycle identity on true common Cartesian chart overlaps has now been proved as LEAN SOURCE (U), without an overlap premise. Newly built direct generating-section line coordinates normalize the actual frame 1 to the real Cartier equation; a generic theorem turns the true line transition into the equation g·res(t_p)=res(t_q) on arbitrary (including nonaffine) opens. Cancellability there comes from the actual ideal-module IsFrameOn and the monic inclusion into O_T, not from an unsupported flatness assertion on global section rings.

Specializing to the original I1,I2 and ID=I1 I2 on T=X_C×B gives **g_ID=g_I1*g_I2** as a source theorem, INCLUDING diagonal multiplicity. The conditional actual tensor SHEAF isomorphisms and product-to-second-insertion-KERNEL sheaf isomorphisms now have source-level UNCONDITIONAL specializations, under the original smoothness already provided. No more caller-supplied cocycle equality.

The original lineFrameGenerator of each of the THREE actual ideal module sheaves is further shown source-level to be its literal regularEquationSection; its image in O_T is exactly t1, t2 and t1*t2. The pinned Submodule.mulMap' takes those actual first/second generators to the original double generator with scalar **one**.

The two true original short exact rows are compared via actual categorical COKERNEL uniqueness: the supported quotient i_*I(j1) ≅ (s2)_*s2^*I1 is source-constructed **conditional solely on the exact inclusion-MAP equality**, and this supported iso is transported to B using genuine d=i∘π and s2∘π=id_B, giving d_*I(j1) ≅ s2^*I1, and hence the evaluation kernel line, with the SAME explicit condition. The generally nonaffine π_* is not incorrectly asserted exact.

**Live remaining ranking (iteration 6):**

| ID | Producer | Source state |
|---|---|---|
| M2a-1 | TRUE categorical original Cartier cocycle g_ID=g_I1*g_I2 on all overlaps | **CLOSED at source level U**; no compiler check |
| M2a-1b | Original actual global tensor ideal and product-to-insertion kernel SHEAF object isos | **CLOSED at source level U** |
| **M2a-2** | **Equality of the two ACTUAL ID→I1 sheaf inclusion maps** after the global tensor/kernel iso | **OPEN — first missing mathematical map**; need to compare the chartTensorIso forward map with literal original multiplication, using coefficient-one normalized generators and actual all-open restrictions |
| M2a-3 | TRUE supported incidence quotient sheaf iso | **C**, only M2a-2 |
| M2b | TRUE B-line d_*I(j1) ≅ s2^*I1 and evaluation kernel | **C**, only M2a-2 |
| M3 | Actual locally free rank-two finite d and relative Flat d / finrank=2 including nonreduced diagonal | **OPEN** |
| M4+ | Sym² swap descent, original determinant/cohomology, Green metrics, theta, arithmetic RR, Noether, divisor-zeta; analytic 2021 degeneration | **OPEN**, unchanged |

Detailed [iteration 6 log](FALTINGS_BISECTION_ITERATION_2026-10-12_COCYCLE_CLOSED.md).

**Certification:** eight source files edited/added, no missing direct project import, no new import cycle, no literal source-level sorry/admit/axiom and balanced raw delimiters; **NO Lean/Lake/CI**, so U sources are NOT kernel-certified and the full original paper has NOT been formalized. The main next iteration is M2a-2, not another synthetic model or unrelated generic algebra lemma.

**Iteration 6 late refinement — the last genuine map equality is now chart-generator local.** The newly committed generic sheaf-map detector proves that two O_T-module morphisms agreeing on a proven chart generator on every open of a source-generating cover are globally equal (actual sheaf gluing and module naturality, not Picard classes). Its specialization to the original ID.toModules of the universal double and its true regular generator e_D(q) reduces M2a-2 to precisely the equality of the TWO actual inclusion maps on that one generator on each common Cartier chart:
\[
(\mathrm{nested}.f;\mathrm{idealImageIso})(e_D(q))
 =
(\mathrm{productKernelIso};\mathrm{insertion}.f)(e_D(q)).
\]
This **local value equality remains OPEN**. The preceding source already proves e_D(q) maps to t1_q*t2_q in O_T and actual Submodule.mulMap' sends first/second generators to that same product with coefficient 1. The final needed comparison is to unfold the real sheafified chartTensorIso versus the DRR multiplication's inclusion into I1, including the genuine ideal-image morphism. **The global-map detection from these values is source CLOSED U.** All M2a-3/M2b comparisons remain conditional C on the local value equality; M3 finite-flat rank two remains open. Source statics on 10 files passed import/hole/cycle/delimiter checks, but NO Lean/Lake/CI/certification was run.

### Iteration 7 (2026-10-12): original inclusion coherence and true evaluation line SOURCE-CLOSED

Starting branch head: 02f1ae27d8756b83e27e0b4cc97c7761fdfa7e1a. Eight new Lean source modules; one upstream common Cartier refinement file REPAIRED. No compilation/CI. Source class **U**, not kernel-verified.

**Mathematical delta:**

1. The TRUE original nested ideal injection ID.toModules→I1.toModules, transported through its canonical original closed-section image comparison, is shown at SHEAF-MORPHISM level to have the actual ambient composite ID.toModulesι.
2. Existing pinned SerreLambda SheafTensorFrameCoordinates lemmas are now used to prove the ACTUAL chart tensor isomorphism sends the original normalized tensor of Cartier frame generators e2⊗e1 to the double product generator eD with coefficient exactly one, and its inverse sends eD back to that pure sheaf tensor.
3. The genuine DRR.Divisor.twistDownIdealTensorIso was normalized on original pure sheaf tensors through the sheafification adjunction: its kernel inclusion sends a⊗b to the actual multiplication (immersionIdealInclusion a)·b. The original closed-section image iso preserves the literal ideal ambient inclusion.
4. Applied to the TRUE original q-chart, the second-insertion productKernelIso gives t2·t1=t1·t2 in O_T on the same original double generator, including the nilpotent diagonal. The two actual maps are equal on generators after applying the MONIC first ideal inclusion. The existing source sheafHom_eq_of_cover_generators then proves the **GLOBAL ORIGINAL INCLUSION MAP EQUALITY** in BOTH orders, with NO extra coherence hypothesis. Thus **M2a-2 is now SOURCE CLOSED U**.
5. The earlier ACTUAL categorical cokernel uniqueness result now gives the original supported quotient i_*I(j1) ≅ s2_*s2^*I1 unconditionally source-level; pushing via the real d=i≫π and s2≫π=id_B gives actual ker(ev_j1)≅s2^*I1; similarly for the reverse. **M2a-3/M2b SOURCE CLOSED U.**
6. Combining that line with the genuine original split evaluation gives d_*O_D ≅ (s2^*I1)⊞O_B. The new LocallyRankTwo predicate gives an actual restricted sheaf iso to O_U⊞O_U around every B-point. **M3a SOURCE CLOSED U**. Do NOT declare Flat d from this without identifying the actual finite affine algebra module.
7. Upstream audit REPAIRED an incorrect common affine-chart refinement argument: instead of an unsupported claim that a chosen basicOpen is inside both V1,V2, choose a genuine affine open inside V1∩V2 and present it as basicOpen(1) of itself. Both restrictions and the two regular Cartier equations now have actual supported source domains.

**FIRST REMAINING ORIGINAL MATHEMATICAL GAP M3b:**
\[
 \mathrm{Flat}(d:D\to B),\qquad
 \mathrm{finite\ locally\ free\ rank}=2
\]
for the TRUE d, including original nonreduced collision. Transport actual source-level rank-two sheaf frames into genuine affine modules Γ(D,d⁻¹V) over Γ(B,V), respecting the original d.app V ring map; show local free rank 2 then RingHom.Flat / scheme Flat. Distinguish the sheaf-level source fact from an actual proven scheme-morphism flatness theorem. Once complete proceed to original ordered-pair swap, Sym² descent and two-degree determinant insertion.

| Gap | Iteration-7 status | Next edge |
|---|---|---|
| M2a-1 true triple original Cartier cocycle | SOURCE CLOSED U | Later Lean checking |
| M2a-2 original product-to-kernel embedding map equality (both orders) | **SOURCE CLOSED U** | Later Lean checking |
| M2a-3 supported quotient i_*I(j1) versus s2_*s2^*I1 | **SOURCE CLOSED U** | Later Lean checking |
| M2b true B-evaluation kernel receiving line | **SOURCE CLOSED U** | Later Lean checking |
| M3a actual d_*O_D sheaf biproduct and local rank 2 | **SOURCE CLOSED U** | Translate to affine finite algebra |
| **M3b** genuine finite-flat d of exact relative degree two | **OPEN / FIRST CRITICAL GATE** | Actual affine ring map and local free-to-flat |
| M4 ordered swap/Sym² descent; determinant H0/H1 and signs | OPEN | Follows M3b and determinant-specific work |
| A2/A3 global Green O(p), normalized canonical area, theta/metric comparison | OPEN | Genuine analytic metric attachment |
| A5/B vertical RR, adjunction, Noether/Mumford/Quillen, global divisor-zeta | OPEN | Original global arithmetic inputs |
| Faltings 2021 genuine semistable family and Green/period/δ asymptotics | OPEN | Analytic degeneration family and uniform estimates |

**Audit:** 9 new/edited Lean source files; static import paths, explicit declaration-level holes, balanced delimiters and new-file import cycles checked, 40 declarations total (including the older repaired source's two). **NO Lean, Lake, GitHub Actions, kernel certification or axiom inspection.** No original paper-level theorem is marked proved.

**Full iteration report:** [FALTINGS_BISECTION_ITERATION_2026-10-12_INCLUSION_RANK_TWO.md](FALTINGS_BISECTION_ITERATION_2026-10-12_INCLUSION_RANK_TWO.md).

### Iteration 8 (2026-10-12): original finite-flat rank TWO at SOURCE level; next factor-swap descent

**Existing branch codex/faltings-branch only. No Lean compilation/CI. Source status U, not kernel certification.**

The previous iteration produced true original d_*O_D≅(s2^*I1)⊞O_B as a sheaf splitting and proved LocallyRankOne(s2^*I1), but did not prove scheme flatness. This iteration supplies THREE new real-geometry source modules:

1. **ComplexFibreOriginalOrderedUniversalAffineSectionRankTwo.lean**: evaluate the ACTUAL sheaf biproduct on the true base opens using pinned categorical preservation of biproducts; obtain a genuine R-linear equivalence Γ(D,d^-1 U)≃ Γ(s2^*I1,U)×Γ(B,U), and on all opens U within an actual Cartier line-frame chart W, a genuine R-linear equivalence Γ(D,d^-1U)≃ R×R, where R=Γ(B,U) acts via the TRUE d.app U structure map.
2. **ComplexFibreOriginalOrderedUniversalFiniteAffineFlatCriterion.lean**: use actual affine preimages of a finite map and pinned RingHom.Flat, Module.Flat.of_linearEquiv, HasRingHomProperty.iff_of_isAffine, and IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict. This yields scheme Flat f from a true affine cover where the actual coordinate algebra is free of rank two.
3. **ComplexFibreOriginalOrderedUniversalFiniteFlatDegreeTwo.lean**: around EVERY real b∈B choose the independently produced original s2^*I1 frame W, refine it by a genuine affine open U⊆W, apply (1) and (2), and combine with already produced actual IsFinite d. The output is SOURCE-level true original IsFinite d ∧ Flat d, plus the original rank TWO affine algebra neighborhood property, including the nonreduced collision diagonal. No artificial quadratic-algebra proxy or reduced-points assumption.

**M3b FINITE-FLAT ORIGINAL DEGREE TWO is now SOURCE CLOSED U** (NOT elaborated, built, or checked).

| Gap | New active status | First downstream dependency |
|---|---|---|
| M2a (Cartier tensor / true product inclusion / supported quotient) | SOURCE CLOSED U | Later Lean elaboration |
| M2b (actual d_* incidence/evaluation receiving line) | SOURCE CLOSED U | Later Lean elaboration |
| M3a (actual rank-two sheaf frame) | SOURCE CLOSED U | Later Lean elaboration |
| **M3b (actual finite-flat d:D→B, affine coordinate rank exactly TWO)** | **SOURCE CLOSED U, iteration 8** | Later Lean elaboration |
| **M4a (actual ordered swap descends to D and commutes with d)** | **OPEN / FIRST CRITICAL PATH** | Prove original ideal product I1I2 invariant under actual involution of T, then construct D involution via subscheme functoriality |
| M4b (Sym²/unordered quotient and descent) | OPEN | M4a |
| M4c (original H0/H1 determinant filtration, connecting maps and graded signs) | OPEN | M4b plus intrinsic determinant comparisons |
| A2/A3 (true normalized Green, Bergman area, theta/Deligne metric) | OPEN | Global smooth analytic metric attachment |
| A5/B (vertical RR, adjunction, Noether/Mumford/Quillen, divisor-zeta) | OPEN | Original global arithmetic geometry inputs |
| 2021 semistable plumbing and analytic degeneration | OPEN | Original geometric families and analytic uniform estimates |

**Full iteration report:** [FALTINGS_BISECTION_ITERATION_2026-10-12_FINITE_FLAT_RANK_TWO.md](FALTINGS_BISECTION_ITERATION_2026-10-12_FINITE_FLAT_RANK_TWO.md).

**Static audit only:** all three new module imports exist, no literal sorry/admit/axiom, raw delimiters balanced, and no new source import cycle. Eleven source declarations. No Lean/Lake/CI/kernel receipts and no original paper-level theorem declared fully formalized.

### Bisect A2: actual Green O(p) metric and canonical area

- **P narrow:** scalar Green reciprocity/positive Cartier coefficients for a
  supplied positive smooth area; intrinsic original dual point fibres, canonical
  section and overlap independence (source-bound receipts documented in
  \`FALTINGS_BISECTED_FIRST_MISSING_PRODUCERS_2026-10-12.md\`).
- **U:** original global regular-part and pole/off-pole pointwise norm
  specializations, local Green-jet residue matching.
- **M-A2a:** construct one *smooth Hermitian sheaf metric* on the genuine
  complex \`O(p)\`, by gluing near-pole Cartier frames with the off-pole
  canonical section, with smooth positive squared weights and uniqueness.
  Pointwise Hermitian core structures alone are insufficient.
- **M-A2b:** prove the supplied area equals Faltings's canonical
  genus-normalized Bergman/Arakelov probability measure and identifies
  the original \`ω\` differential/Hodge evaluation (genus assumptions
  explicit). If obtaining Green via heat operators, also prove the genuine
  scalar unit-sheaf Laplacian/core/zero-mode normalization; abstract heat
  and a chosen area do not automatically give this.

### Bisect A3: cohomology and insertion

- **P narrower:** \`DRR.Divisor.arithmeticInsertion\` for actual finite-flat
  horizontal *arithmetic* divisors; \`DRR.InsertionMaps.FiltrationTwoTerm\`
  for supplied exact two-term filtration squares.
- **U:** original point-jet/difference quotient, fixed-pair double scheme,
  present universal sheaf sequences and affine product filtrations.
- **M-A3:** transport the actual universal quotient to the genuine
  original two-degree Čech/S6 determinant complexes, with **connecting
  maps, H¹, torsion and graded signs**, and construct both geometric
  filtration squares. Then compare the *complex* original insertion with
  \`DRR.Divisor.arithmeticInsertion\` under honest arithmetic horizontal
  base change. An arbitrary complex point does **not** automatically descend
  to an integral arithmetic divisor.
- **M-A3 metric:** identify the quotient determinant metric with the
  original Green/jet residue metric; prove the actual map-level isometry.
  A scalar recurrence is not the isometry.

### Bisect A4: presentation-independence and theta

- **M-A4:** adjacent-swap, collision, cancellation, and general divisor
  presentation invariance of the actual original determinant norm; true
  Abel–Jacobi / Picard-theta determinant-line comparison, curvature and
  metrized descent. The already proved local shear has determinant one
  but does not establish a global line isometry.
- **Consequence:** Theorem 1(iii), its extension to Theorem 1(i),(ii),
  uniqueness, and the horizontal increment of Theorem 3 stay open.

### Bisect A5: arithmetic RR Theorem 3

The \`NoetherToRRReverse.rr_of_three_local_insertion_rules_global\`
consumer is **C**, not the theorem without its hypotheses.

1. **Horizontal M:** above A3/A4, finite-flat arithmetic quotient norms,
   residual adjunction and the original χ(H⁰)−χ(H¹) Haar/torsion interpretation.
2. **Vertical M:** the original
   \`originalHorizontalVertical_kernelBaseChangeCondition\`, equating the
   actual original \`E_v\` stalk kernel to the image of the genuine vertical
   surface ideal. Affine tensor kernel, global ideal-sheaf pullback identity,
   one-sided inclusion and conditional Artinian length are already drafted
   in \`ForwardVerticalTensorKernel\`,
   \`ForwardVerticalIdealSheafBaseChange\`,
   \`ForwardVerticalKernelInclusion\`,
   \`ForwardVerticalFibreStalkArtinian\`. The missing reverse stalk
   comparison needs the true localized pullback, **then** component
   multiplicity/cohomology/finite-field adjunction.
3. **Archimedean M:** determinant-norm scaling with the *original* infinite
   intersection normalization and classical curve RR.
4. **Generation M:** every original Arakelov divisor represented by genuine
   horizontal, vertical, infinite moves **modulo actual principal
   relations**, with norm/χ and pairing independence.

**Theorem 3 does not require proving Noether first**; its
base constant is \`χ(O_X)\`, which Noether subsequently evaluates.

## B. Independent 1984 endpoints (not hidden under RR)

| Endpoint | First absent original producer |
|---|---|
| Theorem 2 | actual large-degree unit-ball Haar volume and theta/Green smoothing estimates |
| Theorem 4(a–b) | identify TRUE arithmetic fibre-component intersection matrix, multiplicities and radical with checked weighted graph algebra |
| Theorem 4(c–d) | actual Jacobian/theta polarization, Néron–Tate metric-height comparison, Mordell–Weil and numerical signature |
| Theorem 5 | original dualizing self-intersection positivity and effective-section/adjunction estimates |
| Theorem 6 (Noether) | intrinsic relative duality/trace; ONE global Mumford section, finite orders of that SAME section, integral descent and normalized archimedean Quillen/δ isometry |
| Theorem 7 | original elliptic Weierstrass/discriminant line, period η/δ and Green metric normalization |
| Theorem 8 | original effective Cartier divisors modulo actual units ≅ integral H⁰ sections; original Green L² lattice and exact classwise positive pole with covariance |
| Theorem 9 | true covering and projection geometry, bad-image dimension savings, reducible divisor and classwise Gaussian estimates |

The \`codex/mumford-branch\` is the natural owner of the independent
Mumford/Noether section and intrinsic trace. Do **not** duplicate its
work in Faltings. Checked local nodes or formal line ledgers do not
prove the global section.

## C. Separate 2021 paper: Arakelov Geometry on Degenerating Curves

\`RequestProject/Faltings\` has source-specific finite graph and
normalization calculations: actual finite-graph Poisson inversion,
Green symmetry, one-loop and separating-edge formulas, tent corrections,
edge subdivision and positive-energy algebra. These are useful
restricted producers; they do not imply degeneration of the
*complex-geometric* Green or determinant objects.

The backward bisection for the 2021 final degeneration/δ formulas is:

1. **M-D1 first:** construct the genuine semistable analytic/plumbing family,
   normalized node coordinates and metric annuli; identify its periods,
   Hodge-residue normalization and plumbing parameter with **actual**
   graph edge length \`s=-log|t|\` plus controlled error.
2. **M-D2:** prove uniform analytic Arakelov Green asymptotic
   \`G_t = graphGreen + local annular/tent corrections + bounded remainder\`
   on the original moving surface, including collision/diagonal and
   separating/nonseparating behavior. A discrete graph model is not this.
3. **M-D3:** connect actual Quillen/determinant/δ invariants to the
   plumbing asymptotics, control \`det Im Ω\` and boundary metrics with
   precise constants. In the one-loop case, do not omit the term
   \`-6 log det(Im Ω)\`; its growth may change the leading logarithm.
4. **M-D4:** prove the general dual-graph aggregation, uniform error and
   functoriality under changes of semistable model. Then specialize to
   the 2021 final theorem (including cases beyond the two-vertex and
   one-loop models).

**Printed sign audit:** the source's displayed separating-edge
off-diagonal graph Green sign was previously detected as inconsistent
with the stated zero-average convention; the finite-graph model obtains
the positive off-diagonal sign. Keep this as a tracked original-paper
normalization check, **not** as a formalization gap that can be solved
by changing the Poisson equations. See
\`docs/FALTINGS_TWO_PAPERS_2026-10-10.md\`.

## D. Iteration order and acceptance

1. **Next exact proof:** upgrade the now produced regular Cartier
   equations and local cancellation on the actual original relative
   family to an honest invertible-ideal gluing and sheaf quotient
   \`I1/(I1I2) ≅ s2_*s2^*I1\`. Derive its transition maps,
   including on the diagonal, rather than postulating them.
2. Push the exact relative length-two quotient to \`B\`, prove local
   split/rank two and identify determinant transitions. Keep
   collision and the base-change square in each statement.
3. Independently finish original smooth Green \`O(p)\` atlas and
   canonical genus-normalized area (A2).
4. Feed the true rank-two and metric producers into the
   existing \`DRR.InsertionMaps\` complex filtration, then
   theta/presentation descent.
5. Only then assemble horizontal RR; separately prove vertical
   stalk kernel/local adjunction and infinite-place increment.
6. Keep Mumford/Noether, zeta and 2021 analytic degeneration as
   independent bisection trees, not accidental implications of RR.

**Current result:** five *source-only* original-geometric modules: universal
exact affine filtrations; principal regular Cartier cancellation; original
relative smoothness; produced genuine Cartier equations for both universal
sections; and produced local quotient cancellation with no supplied
Cartier equation. The **first remaining geometric producer** is the global
sheaf quotient/transition and subsequent finite-flat rank-two pushforward.
No end-to-end 1984 or 2021 theorem has been reclassified as proved, and no
compilation, workflow dispatch, new branch or Parshin modification has occurred.
