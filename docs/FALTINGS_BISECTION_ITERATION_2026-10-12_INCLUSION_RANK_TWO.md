# Faltings bisection — iteration 7: original inclusion square and rank-two source

**Date:** 2026-10-12 (America/New_York).
**Repository:** ChangweiZhou/arithmetic-cohomology.
**EXISTING branch:** codex/faltings-branch (no branch created).
**Starting branch head:** 02f1ae27d8756b83e27e0b4cc97c7761fdfa7e1a.
**Execution rule:** NO Lean/Lake compilation, NO GitHub Actions, no formal elaboration or kernel certification. All new Lean declarations are **U — source proof candidates**. Do not promote this to a checked Faltings result without subsequent actual Lean kernel acceptance.

## Original geometric input

Let X=X_C be the genuine original complex fibre, B=X×X the actual ordered parameter scheme, T=X×B the true original smooth relative curve. The two actual tautological sections s1,s2:B→T have original ideal sheaves I1=s1.ker, I2=s2.ker. The original double scheme is the actual globally defined product-ideal closed subscheme

\[
  i:D=V(I_1I_2)\hookrightarrow T,\quad d=i\gg\pi:D\to B,
\]

with lifted genuine incidence sections j1,j2:B→D and a nonreduced diagonal (actual local equation t², not t).

Previous work established the actual line-frame cocycle product g_ID=g_I1*g_I2 and source-level isomorphisms ID.toModules≅K12 of sheaf OBJECTS, but stopped short of the single essential equality of the ACTUAL arrows ID.toModules→I1.toModules. Iteration 7 targeted this map equality.

## Eight added Lean source modules

1. **ComplexFibreOriginalOrderedUniversalNestedAmbientNormalization.lean**: The actual kernel.map first arrow of the original nested-ideal sequence has composite with the original structure-sheaf inclusion equal to the true smaller ideal inclusion. The canonical image-ideal isomorphism for a closed immersion respects actual inclusions. In the original double the nested inclusion followed by the first ideal inclusion into O_T is precisely ID.toModulesι; reverse too.

2. **RelativeCanonical/ChartTensorGeneratorNormalization.lean**: Generic genuine sheaf charted tensor-line isomorphism with local coordinates exactly the PRODUCT of the actual factor coordinates. Reuses the existing SerreLambda sheafTensorSection_map and chartTensorIso_section plus real lineFrameMap_coordinates. Hence tensor of genuine frame generators maps to target frame generator with scalar ONE.

3. **ComplexFibreOriginalOrderedUniversalTensorFrameNormalization.lean**: Specialize to the actual original I1,I2,ID sheaf tensor maps in both orders, and prove the inverse original tensor iso takes the literal double frame eD(q) back to pure sheaf tensor e2(q)⊗e1(q), or reverse. Real sheafification unit, not an asserted equality for a tensor presheaf.

4. **DRR/Divisor/TwistTensorSectionNormalization.lean**: Normalize the OTHER side: the true DRR.Divisor.twistDownIdealTensorIso on pure sheaf tensor sections. After genuine insertion-kernel inclusion, its output is literally (immersionIdealInclusion a) multiplied by the original N-section b on ANY open. Uses the original sheafification adjunction, idealMulKernel_comp_ι and actual twistDownUnitIso inclusion.

5. **ComplexFibreOriginalOrderedUniversalInsertionAmbientGenerator.lean**: Compose tensor inverse generator normalization, DRR literal multiplication and actual closed-section image ideal comparison. For the REAL original double generator eD(q), the image under product-to-insertion kernel then into the original structure sheaf equals t2*t1=t1*t2, on every chart, in both insertion orders.

6. **ComplexFibreOriginalOrderedUniversalInclusionCoherenceClosed.lean**: Compare the true nested-inclusion image t1*t2 from (1) with the real second-insertion image t2*t1 from (5). Monicity of I1.toModulesι and the previously constructed sheafHom_eq_of_cover_generators, using original common Cartier frame cover, prove full original inclusion-map EQUALITY in both orders WITHOUT assumptions. **M2a-2 source-closed U**.

7. **ComplexFibreOriginalOrderedUniversalIncidenceLineClosed.lean**: Instantiate the real categorical cokernel uniqueness comparison of the two actual short exact nested and iterated insertion sequences with the newly source-proved inclusion equality. This yields the original supported quotient i_*I(j1)≅s2_*s2^*I1, and reverse. Push using actual d=i≫π and s2≫π=id_B and the earlier exact evaluation kernel comparison, obtaining the genuine receiving line ker(ev_j1)≅s2^*I1, and reverse. Finally combine the original split evaluation and pinned biprod.mapIso to construct d_*O_D≅s2^*I1 ⊞ O_B. **M2a-3/M2b source-closed U**.

8. **ComplexFibreOriginalOrderedUniversalLocalRankTwo.lean**: Define a precise sheaf-theoretic LocallyRankTwo as restriction to O_U⊞O_U on an open neighbourhood of every actual base point. Use true LocallyRankOne of the original receiving line, actual restriction functor preserving biproducts, and the structure-sheaf unit restriction to establish LocallyRankTwo of d_*O_D in both original incidence orderings, including the nonreduced diagonal. **M3a source-closed U**, NOT a proof of scheme Flat d.

## Real upstream defect repaired

Edited ComplexFibreOriginalOrderedUniversalCommonCartierCharts.lean. A previous claim W≤V1 inferred from basicOpen_le(a) did NOT establish that selected affine open W was in V1, nor its simultaneous membership in V2. This was a material source defect for the common Cartier atlas.

Replacement: choose an actual affine open W contained in the genuine intersection V1∩V2 using exists_isAffineOpen_mem_and_subset, which supplies BOTH needed inclusions W≤V1 and W≤V2. Take its principal presentation a=1 in Γ(X,W) via the PINNED scheme basicOpen_one theorem. Both true original Cartier equations can then be restricted from their actual source rings. The product generator t1*t2 and its regularity follow with the original affine restriction theorem. No false inclusions are retained.

This repair is also U until compilation; it corrects an independently identified invalid justification in the mathematical dependency.

## UPDATED REMAINING-GAP LOG (iteration 7)

| ID | Mathematical producer | Source status | Next actual dependency |
|---|---|---|---|
| M2a-1 | Three-line cocycle g_ID=g_I1*g_I2 | **Source-closed U** from prior iteration | Compiler/kernel acceptance later |
| **M2a-2** | **Double product ideal ↔ insertion kernel inclusion map equality, BOTH orders** | **Source-closed U, THIS iteration** | Compiler/kernel acceptance later |
| **M2a-3** | **Original supported incidence quotient i_*I(j1)≅s2_*s2^*I1** | **Source-closed U, THIS iteration** | No extra coherence premise |
| **M2b** | **True evaluation receiving line ker(ev_j1)≅s2^*I1** | **Source-closed U, THIS iteration** | No nonaffine π_* exactness assumption |
| **M3a** | **d_*O_D≅s2^*I1⊞O_B and genuinely locally two structure-sheaf summands** | **Source-closed U, THIS iteration** | Actual finite affine-algebra module comparison |
| **M3b** | **Flat d and finite locally free degree TWO over B** | **OPEN — FIRST remaining mathematical gate** | Transport rank-two frames to true Γ(B,V)→Γ(D,d^-1 V) module; apply RingHom.Flat and finite-morphism local criterion |
| M4 | Swap / Sym² descent, original H0/H1 determinant filtration, connecting maps, graded signs | OPEN | Needs M3b |
| A2/A3 | Original Green O(p), normalized area, theta and Deligne metric comparison | OPEN | Genuine global analytic and arithmetic attachments |
| A5/B | Vertical RR, component/adjunction, infinity/principal normalization, Mumford/Noether, divisor-zeta geometry | OPEN | Original nonproxy global arithmetic inputs |
| Faltings 2021 | Actual analytic plumbing family and uniform Green/period/delta degeneration | OPEN | Genuine original degeneration comparison |

**SOURCE-CLOSED U DOES NOT MEAN LEAN-CERTIFIED.** Further work may uncover elaboration or API problems. The original 1984 and 2021 paper theorems remain unfinished.

## Acceptance and strict limitations

Nine added/edited Lean files (8 added, 1 repaired); static inspection counted 40 declarations across them (2 pre-existing in the repaired older file). All direct RequestProject imports exist in current branch, no literal declaration-level sorry/admit/axiom, balanced raw parentheses/brackets/braces, and no import cycles among new paths. NO Lean/Lake, CI, kernel checking or axiom report was performed.

**NEXT FIRST EDGE M3b:** Construct the actual finite affine chart module comparison

\[
 \Gamma(D,d^{-1}V)\simeq_{\Gamma(B,V)} \Gamma(B,V)^2
\]

on a real affine cover refining the newly constructed local two-frames, with the genuine Γ(B,V)-action induced by d.app V. Then use the pinned Flat scheme-morphism criterion. The two sheaf summands are NOT two separately reduced geometric points on the diagonal.

Update the live remaining-gap ledger on EVERY following iteration.
