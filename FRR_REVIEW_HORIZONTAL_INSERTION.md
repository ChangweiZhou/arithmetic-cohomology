# Detour review: horizontal insertion chain (read-only, not compiled)

I found two detours in this part of the path, plus two import problems that make it build in sequence. The restriction-degree side is close to minimal. The insertion side computes the unit term χ(O) − χ(O(−P)) only for it to cancel out, and proves a paired insertion identity that is just two copies of an absolute one already in the drafts. Rerouting saves about 900 of the ~3,200 unbuilt lines. Nothing was compiled; module status comes from comparing .olean and source timestamps.

## 1. What the two consumed facts say

**Insertion step**: `actualRRHorizontalPowerTailChi_full_step` (rr/FaltingsRRActualHorizontalFullInsertion.lean:228).
- **Statement**: χ(n+1) − χ(n) = s · (deg R̂_n + b_E), with s = ±1 the sign of the power.
- **χ**: `originalPointNormHaarChi` (RequestProject/Faltings/OriginalPointNormHaarDensityContinuation.lean:247) is −log(covol H⁰ / #torsion) + log(covol H¹ / #torsion) + a rank term. The H⁰ Haar measure is rescaled by a point norm ν_w on det H⁰ ⊗ det H¹⁻¹ ⊗ ℂ.
- **The norms**: N is the upper line (`actualRRHorizontalHeadUpperLine`, rr/FaltingsRRActualHorizontalHeadHaar.lean:67). ηB is its path-defined packet. ηA, the packet on N(−P), is the ordered point-down of ηB along P_σ (HeadHaar.lean:171–225).
- **Restriction line R̂_n**: defined at rr/FaltingsRRActualHorizontalHeadRelativeChi.lean:178.
  - Lattice: `originalSupportedNormLineCanonicalLattice`, i.e. det H⁰(P, N|_P) ⊗ det H⁰(P, O_P)⁻¹.
  - Metric: logScale_w = log Q_N,w − log Q_U,w, where Q is √det of the Green-weighted Gram matrix of point evaluations of the canonical frame (HeadHaar.lean:251).
  - Degree (rr/../ArakelovFractionalLineDegree.lean:49): −log Nm(lattice) − Σ_w m_w · logScale_w.
- **b_E** (`actualRRHorizontalConstant`, FullInsertion.lean:120): deg(det H⁰(O_P) with metric Q_U) − Σ_w m_w log V_w. V is the ordered Green factor of the points of P_σ (`actualRRUnitOrderedGreenFactor`).

**Restriction degree**: `actualRRHorizontalHeadRestrictionLine_degree` (rr/FaltingsRRHorizontalFixedWordRestrictionDegree.lean:188).
- deg R̂_k = Σ_{q∈ps} d_q κ(p,q) + (k+1 if positive, −k if negative) · κ(p,p).

## 2. Short proofs

**Insertion step.**
1. Use the sequence 0 → N(−P) → N → N|_P → 0, where H¹(N|_P) = 0.
2. Finite part (already built: `originalPointNormHaarChi_insertion_normLine_finite`, OriginalInsertionHaarChiNormLineFinite.lean:31). It gives χ(N) − χ(N(−P)) = −log Nm(normLine) − log Nm(unitQ) + Σ m log|c_N/c_U| − Σ m log|σ S_N| − Σ m (log ηB(vol_N) − log ηA(vol_A)).
3. Place σ. Because ηA is by definition the iterated point-down of ηB, induction over the points of P_σ gives ηB(ins(z⊗u)) = ηA(z) · ‖eval(u)‖ · V. Each step is `pointDownNorm_isometry` plus `actualRRSuffixGreenAbsolute` (built).
4. The retained-generator square identifies ins(z_vol ⊗ u_ret) with σ(S_N)·vol_N.
5. The evaluation determinant of u_ret equals |c_N|·Q_N.
6. So per place: |σ S_N| · ηB(vol_N) = ηA(vol_A) · |c_N| · Q_N · V.
7. Take logs and sum over places. Then use Nm(unitDet) = ∏|c_U|^m · Nm(unitQ) (FullInsertion.lean:68). Only algebra remains, and it gives deg R̂ + b_E.
8. The power-index step is a transport along the associator / cancellation / ideal isomorphisms (PowerHeadTransport).

**Restriction degree.**
- deg is invariant under isomorphism (built), zero on O, and additive under ⊗. Additivity has a built finite part; the archimedean part uses the same two maps' determinants and a pointwise scalar.
- So the degree of the word is Σ d_q deg(O(q)|_P) + n·deg(O(p)|_P).
- deg(O(q)|_P) = κ(p,q) for q ≠ p via the section-cokernel (SectionGreen and SectionLogCancellation, both built). For q = p it holds by definition.

## 3. Module-by-module verdict (unbuilt, in scope)

| Module | Lines | Role | Verdict |
|---|---|---|---|
| ActualPairedSuffixNorm | 267 | defs + cons lemmas (l.1–135); **paired** N-vs-U induction (l.142–267) | Defs needed. The paired theorem **duplicates** `actualRRSuffixInsertion_absolute` (UnitInsertionAbsolute:98): it is two absolute instances divided. ~130 lines are a detour, and built SuffixGreenRatio only serves it. |
| ActualUnitInsertionAbsolute | 173 | absolute suffix insertion (l.45–115) + unit specialisation (l.135) | Absolute part needed. The unit part is only for the unit-χ detour. |
| ActualHorizontalHeadScalarProduct | 187 | per-place N/U cross-multiplied identity | **Detour.** Replace with the per-place absolute identity for N (~40 lines). Keep `HeadUpperCore_datum` (l.82, ~20 lines). |
| ActualHorizontalHeadRelativeChi | 266 | log of the scalar product; relative χ = deg R̂; defines R̂ | **Detour** apart from the 15-line R̂ definition. |
| ActualHorizontalFullInsertion | 263 | b_E def; `UnitHaar_constant` (χ(O) − χ(O(−P)) = b_E); assembly; `full_power` | The unit-χ computation is **added, then subtracted** inside `relative_readback`. b_E is a definition, so no unit χ is needed. `full_power` is unused by QuadraticHead. |
| ActualRetainedSupportEvaluation | 119 | eval det = c·Q, for N and for unit | N part needed. The unit theorem (~33 lines) is detour only. |
| ActualFullSupportFrameEvaluation | 140 | eval form = matrix det | Needed. |
| OriginalOrderedRetainedGenerator | 382 | arithmetic Haar volume ↦ σ(S)·suffix insertion | Needed. Mostly `letI` boilerplate; its pieces are built. |
| ActualHorizontalPowerHeadTransport | 193 | iso transport of χ along the power step | Needed. |
| ActualHorizontalIntegerHead | 123 | `PowerTailChi_zero` (needed, ~30 lines); `ListHead_full` | `ListHead_full` is unused (QuadraticHead redoes the telescope): ~35 dead lines. |
| HorizontalDatumScaleDegree | 74 | exp-scaling of the datum | **Not used on this path.** NormTensorDegree imports it but never uses it; only CanonicalRestrictionIntersection does. |
| HorizontalNormTensorDegree | 69 | deg is additive under ⊗ | Needed. |
| HorizontalTensorPointDeterminant / TensorComplexPoint / TensorComplexDeterminant | 197 / 105 / 134 | archimedean side of ⊗-additivity | Needed. Lean and honest; reuses built finite defects. |
| HorizontalUnitRestrictionDegree | 221 | deg(O|_P) = 0 | Needed: TensorComplexPoint uses its scalar-extension lemma. *Conjecture:* the degree-zero statement could instead come from ⊗ plus iso (O⊗O ≅ O, deg(O⊗O) = 2·deg O), saving ~60–80 lines, but it needs a unit⊗unit datum lemma. |
| HorizontalPrimeRestrictionDegree | 61 | singleton degree = κ | Needed; thin over built modules. |
| HorizontalFixedWordRestrictionDegree | 235 | word telescope | Needed. It imports HeadRelativeChi **only** for R̂'s definition (l.194–207 just convert it to `actualRRDatumRestrictionDegree`). |

## 4. Shortest route using built modules

**Insertion side.** Built inputs: `HeadHaar_readback` (HeadHaar:324), `HeadLowerPacket_down` (HeadDownReadback:159), `HeadRestrictionFrameNorm_eq_det` (HeadGram:122), `actualRRSuffixGreenAbsolute`, `originalSupportedRetainedPointVector_canonical`, and `originalPointNormHaarChi_arithmeticIso`.
1. **SuffixInsertionAbsolute** (~210 lines): the PairedSuffixNorm defs and cons lemmas plus `actualRRSuffixInsertion_absolute{,_basis}`, without the paired theorem.
2. **RetainedSupportEvaluation**, N part only (~70 lines), plus FullSupportFrameEvaluation and RetainedGenerator unchanged.
3. **HorizontalUnitConstant** (~50 lines, imports only built modules): `actualRRHorizontalUnitDeterminantLine`, `actualRRHorizontalConstant`, `actualRRUnitCanonical_absNorm`, and the R̂ definition.
4. **HeadInsertionDirect** (~100 lines):
   - Per-place lemma: |σ S_N| · ηB(vol_N) = ηA(vol_A) · |c_N| · Q_N · V. Obtained from absolute + retained generator + `HeadUpperCore_datum` + `LowerPacket_down`, as in UnitInsertionAbsolute:135.
   - `full_insertion`: from `HeadHaar_readback` + Σ logs + the absNorm lemma, closed by linarith.
   - `full_step`: = `PowerTailChi_head` + `full_insertion`.
5. PowerHeadTransport as is; IntegerHead reduced to `_zero`.

This drops HeadScalarProduct, HeadRelativeChi, the paired theorem, `UnitHaar_constant`, the unit insertion/evaluation, `ListHead_full` and `full_power`. The 1,398 lines across 7 modules become about 505 lines across 4–5 modules, a saving of roughly 890 lines and 2–3 modules.

**Restriction side.**
- Drop the DatumScaleDegree import from NormTensorDegree (74 lines off this path).
- Make FixedWordRestrictionDegree import the small R̂ module instead of HeadRelativeChi, or state it directly with `actualRRDatumRestrictionDegree` (about 20 lines fewer).
- This decouples it from the whole insertion chain, so the two sides build in parallel.

**Build order.** AdjunctionProductFormula imports FullInsertion only to get `actualRRHorizontalConstant` (rr/FaltingsRRHorizontalAdjunctionProductFormula.lean:2). Today the adjunction work therefore waits on the entire insertion chain. Moving b_E into the small module in step 3 removes that. The b_E definition must stay unchanged, since the other agent's identity is about it.

## Risks
- **Two spellings of one quotient-exterior map** (not checked). HeadScalarProduct:154 and UnitInsertionAbsolute:167 use `change` to match `actualRRFullSupportQuotientExterior` (cohomologyEquiv of `primeHorizontalOrderedQuotientIso`) against `arithmeticOriginalOrderedQuotientExteriorEquiv` (cohomologyEquiv of `π₃.mapIso (primeHorizontalOrderedSequenceIso)`). If these are not definitionally equal, both the drafts and my route break there. Use one definition, or prove a short equality lemma.
- **Private lemmas to move.** `actualRRUnitCanonical_absNorm` is private in FullInsertion, and `HeadUpperCore_datum` lives in HeadScalarProduct. Both must move to the new modules.
- **Unchecked bridge.** My route relies on the per-place absolute identity combining with `HeadHaar_readback` exactly as written at HeadHaar:417–422. I checked this by hand, not in Lean.
- **Nothing forces the long route.** χ is an absolute covolume and b_E is a definition, not a χ difference, so the relative/unit split is a design choice, not a requirement.