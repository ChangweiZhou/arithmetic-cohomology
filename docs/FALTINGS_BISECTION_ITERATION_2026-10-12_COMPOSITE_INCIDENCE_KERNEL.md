# Faltings 1984 — genuine composite incidence kernel and finite-supported sheaf bisection

**Date:** October 12, 2026 (America/New_York). **Repository:** ChangweiZhou/arithmetic-cohomology. **Existing branch:** codex/faltings-branch. **Start head:** 59e443a83906ae4ee04aa31bb828ea6798b2344d.

**Execution scope:** Source-level Lean iteration, mathematical proof-bisection, and static API inspection only. **No Lean/Lake compilation, no GitHub Actions, no new branches, and no claim of kernel certification.** Every source authored in this iteration is **U — uncompiled/unverified**; neither Faltings 1984 nor Faltings 2021 is claimed formalized.

## 1. Original geometry, not an abstract quadratic substitute

Let X be the genuine smooth complex fibre of the original arithmetic curve. On the actual ordered base and relative curve

\[
 B=X\times_{\operatorname{Spec}\mathbb C}X,\qquad
 T=X\times_{\operatorname{Spec}\mathbb C}B,
\]

there are actual tautological sections s1,s2:B→T with sheaf ideals I1 and I2. The global original closed subscheme is the **scheme-theoretic ideal PRODUCT**

\[
 D=V(I_1 I_2)\overset{i}{\hookrightarrow}T
   \overset{\pi}{\longrightarrow}B,\quad d=\pi\circ i.
\]

The source already constructs actual scheme sections j1,j2:B→D with j1≫i=s1 and j2≫i=s2, and records the source-level finiteness of d. Both points coalesce at the diagonal, so **topological fibre cardinality is not the algebraic length**.

The previous iteration produced invertible sheaf-module objects for I1,I2,I1I2; actual short exact iterated insertion rows; two split evaluation maps ev_j:d_*O_D→O_B; canonical affine tensor quotient I1/(I1I2)≅I1⊗O_T/I2; and exact affine quotient restrictions.

## 2. Eleven source modules added, each with a nontrivial actual-map theorem

### A. Canonical kernel and actual ideal-image comparisons

1. **ComplexFibreOriginalOrderedUniversalIncidenceKernelPushforward.lean:** For a genuine scheme section j:B→D over d, use d_* right-adjoint preservation of kernels and the actual compositional pushforward isomorphisms to construct
   \[
   d_*\mathrm{immersionIdealSheaf}(j)
      \ \cong\ \ker(d_*\mathcal O_D\to\mathcal O_B).
   \]
   Specialize to both original incidence sections, without assuming finite flatness.
2. **ComplexFibreOriginalOrderedUniversalIncidenceKernelLinearEquiv.lean:** Prove via the literal linear first isomorphism theorem that, for A≤I ideals,
   \[
    I/A\cong_R\ker(R/A\to R/I),
   \]
   then instantiate with the original affine quotient of the genuine double-divisor ring and its original first/second point evaluation.
3. **ComplexFibreOriginalOrderedUniversalIncidenceIdealAffinePullback.lean:** Use pinned Mathlib Scheme.IdealSheafData.map_ker and the TRUE original factorization j_i≫i=s_i to prove
   \[
   (j_i.\ker).\mathrm{map}(i)=s_i.\ker
   \]
   globally as actual ideal-sheaf data. Combine actual closed-immersion affine ring surjectivity with Mathlib Ideal.map_comap_of_surjective to identify the original incidence ideal on each i^-1(U) as the image of s_i.ker(U).
4. **ComplexFibreOriginalOrderedUniversalAffineIncidenceImageEquiv.lean:** Prove the R-linear first-isomorphism comparison for any actual surjective ring map rho:R→S with A=ker(rho)≤I,
   \[
    I/A\cong_R (\mathrm{Ideal.map}\,\rho\,I).
   \]
   Its actual original specialization gives the first and second affine incidence ideal, including the nonreduced diagonal.

### B. Genuine base exactness and global sheaf morphisms

5. **ComplexFibreOriginalOrderedUniversalEvaluationExact.lean:** Use the previously constructed section-retraction equation to prove the actual evaluation d_*O_D→O_B is Epi and give the two **genuine short exact O_B-module sheaf** kernel sequences:
   \[
      0\to\ker(\mathrm{ev}_{j_i})\to d_*\mathcal O_D\to\mathcal O_B\to0.
   \]
   Their left objects are canonically the true d_*(incidence ideal) by item (1). No nonaffine pushforward exactness is being assumed.
6. **ComplexFibreOriginalOrderedUniversalIncidenceSheafMap.lean:** Construct on T the actual global module sheaf morphism
   \[
      \mathcal I(j\circ i)\longrightarrow i_*\mathcal I(j)
   \]
   with kernel.lift, actual scheme structure-sheaf composition, and preservation of kernels by genuine i_*. Specialize to both original j_i on D.
7. **ComplexFibreOriginalOrderedUniversalIncidenceSheafMapCoordinates.lean:** Prove this genuine global sheaf morphism, followed by the actual ideal inclusion into i_*O_D, equals the original structure restriction \(\mathcal I(s_i)\to\mathcal O_T\to i_*\mathcal O_D\). This holds on every open; it fixes the map, not just local modules.

### C. New global exactness via pinned kernel–cokernel composition

8. **ComplexFibreOriginalOrderedUniversalCompositeKernelEpi.lean:** Reuse **pinned Mathlib/CategoryTheory/Abelian/DiagramLemmas/KernelCokernelComp.lean**. Its true exact sequence
   \[
   0\to\ker f\to\ker(fg)\to\ker g\to\mathrm{coker} f\to\cdots
   \]
   proves the canonical middle kernel map is epic for an Epi f. Here f=O_T→i_*O_D is epic because the true i is a closed immersion.
9. **ComplexFibreOriginalOrderedUniversalIncidenceSheafEpi.lean:** Compare item (6)'s ACTUAL sheaf restriction morphism with that canonical kernel.map using genuine kernel isomorphisms and the composite map formula in item (7). Hence prove the real original ideal-to-incidence sheaf maps \(I_1\to i_*\mathcal I(j_1)\), \(I_2\to i_*\mathcal I(j_2)\) are epic (uncompiled source).
10. **ComplexFibreOriginalOrderedUniversalNestedIdealExact.lean:** Use the actual first three terms of the same pinned Mathlib composition exact sequence and ShortComplex.isoMk to produce the original **global nested ideal** short exact sequences:
   \[
   0\to\mathcal I_D\to\mathcal I_1\to i_*\mathcal I(j_1)\to0,
   \]
   and the symmetric second-order one. Left term is the actual ideal sheaf of D, i.e. the PRODUCT I1I2 on T; no artificial section-ideal hypothesis.
11. **ComplexFibreOriginalOrderedUniversalSupportedIncidenceExact.lean:** Apply the repo's already constructed ArithCoh.ClosedImmersion.closedImmersion_pushforward_shortExact to the exact incidence rows ON D. This gives true finite-SUPPORTED short exact sheaf rows ON T:
   \[
   0\to i_*\mathcal I(j_1)\to i_*\mathcal O_D\to (s_1)_*\mathcal O_B\to0,
   \]
   with canonical actual left/right object identifications; likewise for j2.

## 3. Precise mathematical bisection status

### M1: global intermediate quotient/ideal filtration — **source substantially advanced, U**

Instead of stopping at a family of affine quotient equivalences, this iteration supplies an ACTUAL O_T-module morphism and an actual global short exact sequence
\[
0\to\mathcal I_D\to\mathcal I_1\to i_*\mathcal I(j_1)\to0.
\]
The kernel–cokernel long exact sequence is a source-independent mathematical justification, and the first morphism is the true original double ideal. The second morphism is characterized by actual original scheme structure restrictions. Its exactness is a Lean **source candidate**, not an elaborated certificate.

### M2: finite-supported incidence and base sequences — **source substantially advanced, U**

The genuine original incidence row on D is pushed via the actual *closed immersion* i (known exact), rather than via the generally nonaffine relative curve T→B. Its quotient and kernel are genuine supported sheaves.

Separately, the evaluation on the true base B is a split epic sheaf map, producing
\[
0\to d_*\mathcal I(j_1)\to d_*\mathcal O_D\to\mathcal O_B\to0
\]
as a source-level actual sheaf sequence, with a proved canonical left isomorphism. These two sequences have the right original scheme carriers.

**Still to do:** compare the two original evaluation constructions on the nose and identify the supported incidence line with the other original tautological section's Cartier restriction, including all original restriction squares:
\[
i_*\mathcal I(j_1)\stackrel{\mathrm{M2a}}{\cong}
(s_2)_*(s_2^*\mathcal I_1),
\qquad
d_*\mathcal I(j_1)\stackrel{\mathrm{M2b}}{\cong}s_2^*\mathcal I_1.
\]
The strongest next route is via original product-ideal multiplication:
\(\mathcal I_1\otimes\mathcal I_2\xrightarrow{\sim}\mathcal I_D\),
the actual kernel of restriction of \(\mathcal I_1\) to s2, and the already constructed canonical affine tensor-quotient. Prove the multiplication map itself as a *sheaf morphism* and its local Cartier-frame isomorphism, not merely a frame-independent abstract tensor lemma.

### M3: relative finite flat degree two — **NOT DONE**

Only once M2a–M2b are proved is it legitimate to combine the ACTUAL retraction with the invertible B-line to obtain:
\[
d_*\mathcal O_D\cong\mathcal O_B\oplus s_2^*\mathcal I_1.
\]
Then use the true finite map d to establish Flat d and degree two at every point of B, including the nonreduced diagonal. The mere existence of the split evaluation does not imply the kernel is invertible.

### M4: original theorem endpoints — **NOT DONE**

After M3: true scheme-theoretic factor-swap/Sym² descent and original determinant/cohomology/torsion comparison, connecting maps and graded signs; genuine Green O(p) smooth atlas and canonical normalized area; theta descent; horizontal arithmetic RR. Vertical base-change/kernel, component RR and adjunction, infinity and principal relations remain independent. The global Mumford/Noether section and Quillen normalization, original divisor-zeta geometry, and 2021 analytic semistable degeneration stay separate and open.

## 4. Static-only acceptance and known limitation

A source-only audit over all eleven newly committed Lean files checked that:
- every imported RequestProject source file is present in this existing branch;
- no literal declaration-level sorry, admit, axiom was found;
- un-commented parentheses, brackets and braces have balanced raw counts.

This is **not Lean typechecking** and does not prove the displayed Lean declarations elaborate or contain no imported assumptions. No compiler, test build or GitHub workflow was run.

**Result:** eleven geometrically linked Lean source modules constructing genuine global incidence-kernel, affine image, sheaf exactness, and exact supported rows. The **first remaining original mathematical map** is M2a, the actual sheaf-level identification of the original D-side incidence ideal with the other section's pullback line. No paper-level endpoint has been marked proved.
