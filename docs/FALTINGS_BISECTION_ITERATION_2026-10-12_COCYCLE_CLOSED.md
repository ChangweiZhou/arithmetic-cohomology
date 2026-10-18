# Faltings — bisection iteration 6: original Cartier cocycle source closed

Date: 2026-10-12 (America/New_York).
Repository: ChangweiZhou/arithmetic-cohomology.
Existing branch: codex/faltings-branch.
Starting head: 5310e9fd98709f300d034ff88f8a00cebb26db52.

**Scope: actual incremental Lean proof source ONLY; no Lean/Lake compilation, no CI, no new branch. All new Lean declarations are U, not kernel-certified. No original Faltings 1984 or 2021 paper-level endpoint is claimed completed.**

## Original geometry

The actual ordered base B=X_C×X_C, original relative total T=X_C×B, true tautological sections s1,s2:B→T, and actual ideal sheaves I1=s1.ker, I2=s2.ker form the real double subscheme D=V(I1I2) with finite map d:D→B. At collision its defining equation is a SQUARE; the support is not the full scheme structure.

The previous iteration constructed simultaneous real Cartier frames t1,t2,t1*t2, actual sheaf module frames, affine ideal multiplication, and unit transitions uD=u1*u2. Its first missing producer was the categorical transition equation for the actual sheaf frames on arbitrary overlaps.

## New source-level producers

**(1) GeneratingSectionLineCoordinates.lean**
The new generic coordinates are defined DIRECTLY from the proved original generating-section equivalence: on any open W≤U the inverse coordinate sends 1 to the literal restriction of s. A naturality proof derives restrictions of these coordinates. The actual line transition g between two frames is characterized by g·s_p|W=s_q|W on every W.

**(2) GeneratingCartierTransition.lean**
For any actual Scheme.IdealSheafData, the above equality is transported via the genuine ideal-module inclusion into the structure sheaf. The result is g·res(t_p)=res(t_q) for all opens W, not just affine ones. A separate cancellation theorem proves res(t_p) cancellable using the genuine IsFrameOn and the monic ideal-module inclusion; arbitrary nonaffine restriction ring flatness is NOT assumed.

**(3) Original universal common Cartier atlas updated**
All three original actual ideal module coordinate systems I1, I2, ID now use the same explicit generating-equation normalization rather than relying on an unproved comparison with a free-sheaf frame.

**(4) ComplexFibreOriginalOrderedUniversalCartierCocycleClosed.lean**
For any two original common Cartier chart indices p,q on the actual T, set W=U_p∩U_q. The three genuine transition equalities read:
g1·res(t1_p)=res(t1_q),
g2·res(t2_p)=res(t2_q),
gD·res(t1_p t2_p)=res(t1_q t2_q).
Multiply the first two and compare the third; cancellation by the true product Cartier equation on W proves the categorical cocycle identity
\[
g_D=g_1g_2
\]
including the nonreduced diagonal. This is a **source proof without a caller-supplied overlap condition**. It is NOT compiled.

Consequently the previously conditional original Cartier sheaf tensor iso and reverse tensor iso are now instantiated source-level without that assumption:
\[
 I_1.toModules\otimes I_2.toModules \simeq (I_1I_2).toModules.
\]

**(5) ComplexFibreOriginalOrderedUniversalProductKernelClosed.lean**
Composes the newly unconditional true double-ideal tensor isomorphism, the actual closed-section image ideal carrier comparison and the previously constructed genuine DRR tensor/insertion-kernel equivalence. The result is a source-level unconditional sheaf OBJECT iso
\[
 (I_1I_2).toModules \simeq \ker(I_1.toModules\to(s_2)_*s_2^*I_1.toModules)
\]
and reverse. The equality of their two embeddings into I1 remains distinct and OPEN.

**(6) ComplexFibreOriginalOrderedUniversalQuotientComparison.lean**
Reuses the true short exact nested ideal and second-insertion rows, together with Mathlib categorical cokernel uniqueness. Conditional solely on the exact original inclusion-map equality, obtains the original supported quotient sheaf iso
\[
 i_*\mathcal I_{j_1}\simeq(s_2)_*s_2^*I_1
\]
and reverse. No arbitrary quadratic proxy.

**(7) ComplexFibreOriginalOrderedUniversalEvaluationKernelLine.lean**
Transports that supported sheaf iso via the true morphism d=i∘π and s2∘π=id_B and existing genuine pushforward composition isomorphisms. Under the same ONE map-inclusion condition, derives
\[
\ker(d_*\mathcal O_D\to\mathcal O_B)\simeq s_2^*I_1
\]
and reverse, hence locally rank one of the actual evaluation kernel. No unjustified exactness of the nonaffine π_*.

**(8) ComplexFibreOriginalOrderedUniversalFrameGeneratorNormalization.lean**
Proves that each ACTUAL original chart lineFrameGenerator equals the corresponding genuine regularEquationSection; their images in the real structure ring are exactly t1,t2,t1*t2. The pinned original Submodule.mulMap' sends the first two ACTUAL ideal generators to the product generator with coefficient precisely ONE. This isolates the last map-level normalization check.

## UPDATED REMAINING-GAP LOG (iteration 6)

| ID | Original missing producer | Status | Precise next action |
|---|---|---|---|
| M2a-1 | Categorical actual line cocycle gD=g1·g2 | **Source closed U**; uncompiled | Later Lean elaboration/certification |
| M2a-1b | Global original tensor ideal sheaf iso and product-to-insertion kernel OBJECT iso | **Source closed U**; uncompiled | Compare actual inclusions |
| **M2a-2** | **Equality of original maps ID.toModules→I1.toModules** | **OPEN — first remaining mathematical edge** | Show sheaf chart tensor iso and literal multiplication define same map on the genuine normalized generators and all open restrictions |
| M2a-3 | Actual supported incidence quotient i_*I(j1)≅(s2)_*s2^*I1 | **C**, depends only on M2a-2 | Discharge map equality then invoke genuine cokernel uniqueness |
| M2b | Actual base receiving line d_*I(j1)≅s2^*I1 and evaluation kernel | **C**, depends only on M2a-2 | Transport the supported iso using real scheme section identities |
| M3 | Actual finite-flat rank two of d:D→B including nonreduced diagonal | **OPEN** | Combine existing split biproduct with M2b to prove local free rank two; derive actual Flat d and finrank=2 |
| M4 | Swap action, Sym² descent, determinant two-degree filtration and signs | **OPEN** | Requires M3 |
| A2/A3 | Original Green O(p), Bergman area, theta/Deligne metric comparisons | **OPEN** | Genuine analytic and arithmetic attachments |
| A5/B | Vertical RR, infinite normalization, global Noether/Mumford, height/volume and divisor-zeta geometry | **OPEN** | Original geometric inputs, not formal conditional identities |
| Faltings 2021 | Analytic semistable plumbing family and uniform Green/period/delta asymptotics | **OPEN** | Actual original degeneration comparison |

**The bisection has moved the first mathematical obstruction from a categorical cocycle to ONE genuine map-inclusion equality.** The downstream quotient and base-line comparisons now depend solely on that equality, and remain correctly marked conditional. No rank-two or flatness theorem is claimed completed.

## Static acceptance and limitations

Ten new or modified source files were checked for existing direct RequestProject imports, absence of new import cycles, absence of literal sorry/admit/axiom, and balanced raw delimiters. This is NOT Lean elaboration, does not certify semantics/typechecking and does not establish the absence of imported axioms. No compiler/build/CI ran.

**Next target:** M2a-2, the actual map equality between the original nested ideal inclusion and the insertion-kernel inclusion after the newly proved sheaf iso; then release the conditional supported quotient and finite-base receiving-line theorems, and finally prove M3.


## Further work inside iteration 6: global inclusion detection narrowed to a literal frame value

After the cocycle/source closure, two additional actual source modules were committed:

- **RequestProject/RelativeCanonical/GeneratingSectionMapDetection.lean** proves a general theorem of genuine O_X-module sheaf morphisms: if a proved open cover has a section generating the actual source module on every subopen, two sheaf maps agreeing on those generators agree on EVERY open. The proof uses original module linearity, presheaf restriction naturality, proven IsFrameOn coefficient surjectivity, and actual sheaf separatedness. No equality of isomorphism classes is substituted for equality of morphisms.
- **RequestProject/Archimedean/ComplexFibreOriginalOrderedUniversalInclusionFrameDetection.lean** specializes this to the TRUE original double Cartier common atlas. Because the source has already proved that its actual chart generator maps into O_T as t1*t2, the sole remaining inclusion-map equality is reduced to comparing the values of the two ACTUAL maps on this ONE product Cartier generator on EACH genuine original chart. Reverse insertion is treated independently.

Refined M2a-2 gap:
\[
\bigl(\mathrm{nested}.f\circ \mathrm{idealImageIso}\bigr)(e_D(q))
 \overset{?}{=}
\bigl(\mathrm{productKernelIso}\circ\mathrm{insertion}.f\bigr)(e_D(q)),
\]
where e_D(q) is the actual original double-ideal generating section on q, not an arbitrary surrogate basis. The new sheaf map detection theorem already proves that this chartwise equality would imply the entire global original inclusion map equation. The remaining proof must calculate the actual forward effect of chartTensorIso on the normalized generator, compare it with the genuine multiplication in DRR.Divisor.idealMulKernel_comp_ι, and identify the original nested inclusion after the closed-section image ideal comparison.

This is a genuine NARROWER SOURCE FRONTIER than an arbitrary abstract gluing condition. The chartwise equation itself is still OPEN, so the supported quotient and evaluation line consumers remain C, and actual Flat d/rank two remain OPEN.

**Final static evidence for iteration 6:** 10 new or edited source files checked, no missing direct project imports, no new-module import cycles, no literal declaration-level sorry/admit/axiom, balanced raw brackets. There has been NO Lean compilation, kernel verification, axiom report or GitHub Actions run. New source status remains U, conditional consumers remain C, and no complete Faltings paper theorem is marked proved.
