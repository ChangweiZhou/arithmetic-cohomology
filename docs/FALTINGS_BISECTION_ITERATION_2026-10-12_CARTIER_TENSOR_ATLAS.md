# Faltings — fifth bisection iteration: the actual original Cartier tensor and insertion-kernel atlas

**Date:** October 12, 2026 (America/New_York).
**Repository:** ChangweiZhou/arithmetic-cohomology.
**Existing work branch:** codex/faltings-branch.
**Starting head:** 2adcdbc1e8d47b808961ed7125a77b664d22ed06.
**Scope:** source-only mathematical formalization; **NO Lean/Lake compilation, NO GitHub Actions, NO new branch**.
All new Lean declarations are **U (uncompiled source candidates)** and must not be reported as verified kernel proofs. No end-to-end Faltings 1984 or 2021 theorem is classified as done.

## Mathematical endpoint and bisection result

Let X be the original smooth complex fibre, B=X×X the actual ordered pair parameter scheme, and T=X×B the true original relative total curve. Let s1,s2:B→T be the actual tautological sections, and I1=s1.ker, I2=s2.ker their genuine global ideal sheaves. The real doubled-point subscheme is

\[
i:D=V(I_1 I_2)\hookrightarrow T,\qquad d:D\to B.
\]

Earlier iterations (all new source declarations U) produced: actual D and finite d; section lifts j1,j2:B→D; full rank-one ideal sheaf candidates; genuine iterated insertion and finite-supported incidence exact sequences; actual affine quotient and image comparisons; global incidence sheaf maps; and BOTH split evaluations on B.

**The previous first missing edge** was the original supported-line comparison

\[
i_* \mathcal I_{j_1}\overset{?}{\simeq} (s_2)_*(s_2^* I_1).
\]

The present iteration bisects this further into a concrete source-level Cartier tensor map, a categorical line-frame cocycle calculation, and a single kernel-inclusion compatibility map.

## New original-geometric Lean modules (11 modules)

1. **ComplexFibreOriginalOrderedUniversalCartierMultiplication.lean**

   Crucially reuse the PINNED real Submodule.mulMap' I J, which is literal multiplication I⊗J→I*J and is already proved surjective by Mathlib. Prove that multiplication by a regular Cartier equation t identifies J with (t)J by constructing its inverse from Ideal.mem_span_singleton_mul and injectivity from the non-zero-divisor predicate. From this prove that the ACTUAL ideal-multiplication map is bijective whenever I=(t). Specialize to both original universal section ideals on their genuine Cartier charts. The map itself has no basis/coordinate dependence.

2. **ComplexFibreOriginalOrderedUniversalInsertionTensorSheaf.lean**

   Specialize the already constructed genuine DRR.Divisor.twistDownIdealTensorIso on the original sections: the actual second-insertion categorical KERNEL is the tensor SHEAF of the second section's actual ideal with the first section's real ideal module, and likewise in the reverse order. The kernel is also locally rank one. The source was adjusted to preserve the actual distinct ideal-module carriers, rather than silently identifying them definitionally.

3. **ComplexFibreOriginalOrderedUniversalEvaluationBiproduct.lean**

   Apply pinned ShortComplex.Splitting.ofExactOfSection and Splitting.isoBinaryBiproduct to the ACTUAL already constructed split incidence evaluation sequences. Obtain the REAL O_B-module sheaf decomposition
   \[
     d_*\mathcal O_D \simeq \ker(\mathrm{ev}_{j_i})\oplus\mathcal O_B
   \]
   for either genuine incidence section. This requires neither flatness nor rank two; the omitted step is proving that the kernel is the independently constructed invertible B-line.

4. **ComplexFibreOriginalOrderedUniversalCartierMultiplicationNaturality.lean**

   Build the genuine semilinear restriction maps of the original I1,I2,ID affine ideal sections for arbitrary original affine inclusions U≤V, using the actual IdealSheafData.map_ideal. Prove on literal pure tensors that multiplying original sections and restricting is the same as restricting both ideal factors and multiplying. This provides the original restriction-naturality calculation for the real Submodule.mulMap' I1 I2, not merely abstract ring arithmetic.

5. **ComplexFibreOriginalOrderedUniversalCommonCartierCharts.lean**

   Derive that EVERY point of the TRUE total space T has ONE simultaneous principal affine neighbourhood with genuine regular Cartier equations t1,t2 for I1,I2 and regular product t1*t2 for ID. Uses the original smooth-section theorem, common original basic-open refinement, and true flat affine restriction to preserve regularity. At the diagonal the equation is t², not t. The actual ideal multiplication is proved bijective on the produced charts.

6. **ComplexFibreOriginalOrderedUniversalDoubleCartierTransitions.lean**

   Prove algebraically and specialize to actual original simultaneous Cartier frames that changing t1,t2 by unique units u1,u2 changes the genuine double equation t1*t2 by EXACTLY u1*u2. A separate double-equation transition unit is uniquely equal to that product; no arbitrary scalar is allowed.

7. **ComplexFibreOriginalOrderedUniversalCommonCartierAtlas.lean**

   Construct the genuine INDEX TYPE of all simultaneous original Cartier charts (U,t1,t2), prove that they cover the original T, and construct THREE actual restricted module-sheaf trivializations on the EXACT SAME affine cover: I1.toModules, I2.toModules, ID.toModules. Each frame is made from the real equation t1,t2,t1*t2 using the existing verified-source sheaf frame API; no abstract line is substituted.

8. **ComplexFibreOriginalOrderedUniversalCartierOverlapCoefficients.lean**

   Upgrade the frame-change result from two generators on the same chart to ANY pair of distinct original common-Cartier charts and ANY genuine affine refinement W of their intersection. The true restriction ring homomorphisms produce unique first/second units and prove the double transition equals their product, including collision.

9. **ComplexFibreOriginalOrderedUniversalTensorSheafDescent.lean**

   Construct the ACTUAL lineFrameCocycle for each of the three genuine ideal MODULE SHEAVES from their true common atlas. The exact remaining overlap identity is the intrinsic proposition
   \[
     g_{I_D}(p,q)=g_{I_1}(p,q)g_{I_2}(p,q)
   \]
   for all original atlas charts p,q. Show that this ONE EXPLICIT CONDITION gives bona fide global sheaf tensor isomorphisms for both insertion orders, by the existing lineFrameIso and chartTensorIso machinery. **This is a C (conditional consumer): the categorical-frame overlap equation is NOT yet proved.**

10. **ComplexFibreOriginalOrderedUniversalClosedSectionIdealIso.lean**

    Address an additional genuine carrier distinction: immersionIdealSheaf(s_i) need not definitionally equal (s_i.ker).toModules. Use the pinned isomorphism from a TRUE closed immersion to its image subscheme, its real structure-sheaf pushforward, and categorical kernel comparison, to construct the actual isomorphism. Specialize to both original tautological sections. This removes a previously implicit map gap and is part of the original geometry, not an abstract rank-one replacement.

11. **ComplexFibreOriginalOrderedUniversalProductInsertionKernelBridge.lean**

    Compose the ACTUAL ideal-carrier comparison, the real DRR insertion-kernel sheaf tensor isomorphism, and the conditional original three-line atlas tensor descent. Conditional only on the explicit categorical overlap equation in item 9, this identifies the real product ideal module with the actual second-insertion categorical kernel, in BOTH original orders.

    The crucial **map-level** condition is also stated separately with the original f arrows of the original nested-ideal and second-insertion exact sequences. An abstract isomorphism of two line sheaves does NOT imply that their injections into the same original ideal agree. This compatibility is not falsely declared proved.

Two source-only corrections were made to tighten original carrier and frame composition calculations. All source paths are on the **same existing Faltings branch**.

## Sharply narrowed remaining geometric producers

### M2a. Original global tensor and incidence quotient compatibility

**M2a-1 — single categorical-frame overlap equation (OPEN).**

Translate the already proved original actual affine overlap generator units u1,u2,uD=u1*u2 through the THREE real lineCoordinatesOfRestrictionIso frame systems. Prove their lineFrameCocycle transition equality on each arbitrary overlap; affine refinements cover overlaps, and the genuine sheaf separatedness API should establish the global equality. The affine equation-level theorem is now drafted; the exact categorical coordinate normalization is missing. Do not replace it with an axiom or a caller-supplied synthetic cocycle.

**M2a-2 — canonical multiplication/inclusion coherence (OPEN).**

Show the sheaf isomorphism made by chartTensorIso is THE true multiplication map and, after the DRR ideal-tensor kernel comparison, commutes with the actual inclusion maps
\[
   (I_1I_2).toModules\longrightarrow I_1.toModules,
   \qquad
   \ker(I_1\to s_{2*}s_2^*I_1)\longrightarrow I_1.toModules.
\]
The new ProductInsertionKernelBridge module states that exact map equality, not a mere equality of determinant-line classes. The genuine open-section multiplication/restriction formulas and local sheaf frames are now available inputs.

**M2a-3 — identify the original supported quotient (OPEN).**

Use the now drafted true nested-ideal short exact sequence
\(0\to I_D\to I_1\to i_*\mathcal I(j_1)\to0\),
the true second-insertion short exact sequence
\(0\to K_{12}\to I_1\to s_{2*}s_2^*I_1\to0\),
and the common injection equality from M2a-2. Cokernel uniqueness then yields the desired bona fide isomorphism
\[
i_*\mathcal I(j_1)\cong (s_2)_*s_2^*I_1.
\]

### M2b. Real base line and rank two (OPEN)

Push the supported-line comparison along the actual π:T→B using the already constructed canonical section pushforward cancellation and composition isomorphisms. Conclude
\[
 \ker(\mathrm{ev}_{j_1})
    \cong d_*\mathcal I(j_1)
    \cong s_2^* I_1.
\]
The original genuine biproduct decomposition is already a source candidate independent of these extra facts. Once M2b is complete it becomes
\[
 d_*\mathcal O_D\cong\mathcal O_B\oplus s_2^* I_1.
\]
Show the ACTUAL finite morphism d is flat and degree two, including the nonreduced diagonal, by its local free rank-two B-module algebra. **Finite-flatness is not yet proved.**

### Later 1984/2021 endpoints (unchanged OPEN)

After finite flatness, finish genuine scheme-theoretic ordered-swap/Sym² descent, comparison of the true relative quotient with original fixed-pair quadratic algebra and the two-degree H0/H1 determinant filtration, torsion/graded signs, original smooth Green O(p) metric and canonical Bergman area, theta descent and arithmetic horizontal RR. Vertical stalk kernel, finite-field components, infinity normalization and principal relations remain. Noether requires genuine relative trace, Mumford global section and Quillen/δ metrics (separate Mumford branch); arithmetic divisor zeta needs real effective-divisor classification and its L² pole. The 2021 degeneration paper still needs genuine analytic/plumbing families and uniform Green-to-graph/period/δ comparison; its discrete graph calculations do not imply this.

## Static-only acceptance

The eleven modules collectively contain 63 newly authored source declarations (including structures and definitions). This iteration checked by static source inspection:
- every direct RequestProject import path is present in the current existing branch;
- no new import cycle among the eleven new modules;
- no raw declaration-level sorry, admit or axiom;
- balanced raw source parentheses/brackets/braces.

No Lean kernel elaboration, Lake build, CI, formal axiom inspection, or checked theorem receipt was obtained. The generic and paper-specific claims above remain **U**, except the explicitly conditional cocycle/sheaf tensor consumers **C**. Therefore they must not be advertised as fully certified.

**Result:** the proof dependency has advanced from an unanalysed global line identification to a real local multiplication isomorphism on common original Cartier charts, a global genuine atlas, exact multiplication transition units on arbitrary refinements, and a uniquely specified categorical frame/inclusion compatibility gap. The first next mathematical target is M2a-1 followed immediately by M2a-2 and M2a-3.
