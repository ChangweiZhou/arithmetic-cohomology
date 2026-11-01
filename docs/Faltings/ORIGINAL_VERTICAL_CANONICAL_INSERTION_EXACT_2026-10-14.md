# Faltings reverse gap-5 iteration — canonical original vertical insertion

**Date:** October 14, 2026, New York. **Branch:** `codex/faltings-branch`.
**Starting HEAD:** `d902c2d19b67b9fc06f6a51c4b90067a437df9af`.
This is a mathematically *new source-level reverse join*; **no new Lean/Lake/kernel/CI receipt**.

## Scope and honest acceptance codes

- **R (retained only from earlier focused receipts):** previously accepted original vertical component geometry, stalk kernel, local regular generator, affine ideal section comparison, and finite original horizontal–vertical intersection contribution.
- **U:** all new declarations listed below are GitHub-committed Lean *source candidates*, not compiled in this session. Absence of `sorry`/`axiom` is a syntactic audit only.
- **M:** still missing actual sheaf/cohomology/metric/adjunction producers or identifications.
- **C:** theorem dependent on explicit geometric/cohomological input. Do not call it an unconditional original RR theorem.

## 1. Original component data (no substitution)

For the original height-one prime `x` on the actual projective flat arithmetic surface `C.X` and actual finite base prime `v`, let

- `i := originalVerticalComponentImmersion C x v hx`, the *literal* original component closed immersion;
- `I := i.ker`, its *same* native scheme-theoretic ideal;
- `j := I.subschemeι : I.subscheme ⟶ C.X`, the subscheme it defines;
- `N`, a genuine locally rank-one module sheaf on `C.X`;
- `M := originalRegularModel_verticalPositiveTwist C ... N hN`, the *same* DRR inverse-ideal-cocycle twist built in the preceding round.

The new `OriginalVerticalComponentNativeSubscheme.lean` gives:

1. `originalVerticalComponent_nativeSubschemeIso` (via Mathlib `IsClosedImmersion` + `i.toImage`):
   `C_v ≅ I.subscheme` **over the same surface**;
2. `originalVerticalComponent_nativeSubschemeIso_comp_immersion`:
   the iso followed by `j` is *exactly* `i`;
3. `originalVerticalComponent_nativeIdealModule_eq_immersionIdeal`:
   `I.toModules = immersionIdealSheaf j` by the **same categorical kernel definition**;
4. `originalVerticalComponent_nativeIdealInclusion_eq`:
   `I.toModulesι = immersionIdealInclusion j` (same kernel inclusion).

This avoids importing or proving another ideal-sheaf comparison over a synthetic scheme. The generic section-level donor `twistDownIdealTensorIso_section_mul` is already present in the Faltings tree.

## 2. A first honest original positive insertion map

`OriginalVerticalComponentCanonicalInsertion.lean` defines

```
N ──(tensorInvGFIso)⁻¹──▶ I.toModules ⊗ M
  ──(I.toModulesι ⊗ id_M)──▶ O_X ⊗ M
  ──(left unit)──▶ M = N(C_v).
```

This is the **actual morphism** `originalRegularModel_verticalCanonicalInsertion`, not a Picard equality.
`originalRegularModel_verticalIdealTensorInclusion_section` records the exact pure-tensor normalization with the original inclusion; no arbitrary scalar is supplied.

## 3. Reuse the exact native DRR insertion on the same scheme

`OriginalVerticalComponentNativeInsertionExact.lean` uses the genuine closed immersion `j` and the existing **generic**, not finite-flat-horizontal, DRR results:

- `twistDownIdealTensorIso j M hM` and the existing inverse-cocycle cancellation identify the actual restriction-unit kernel `twistDown j M ≅ N`;
- `insertionSequence j M` is the exact **native** sheaf sequence;
- `closedImmersion_unit_epi j M hM` and `ShortComplex.kernelSequence_exact` give `originalRegularModel_verticalNativeInsertion_shortExact`;
- `insertionSupportedQuotientIso j M hM` identifies the cokernel of its literal native kernel inclusion with the actual `j_*j^*M`.

`OriginalVerticalComponentOriginalExactRow.lean` transports the left term through the above iso. Its
`originalRegularModel_verticalOriginalExactRow` has **the actual N as its first object**:
`0 → N → M → j_*j^*M → 0`.
The `ShortComplex.isoMk` is used to inherit short exactness, and
`originalRegularModel_verticalOriginalCokernelIso_π` identifies the quotient projection with the literal restriction-unit map. No vanishing of the proper vertical component's `H^1` is assumed.

## 4. Exact normalization of the SAME map (source candidate)

`OriginalVerticalComponentTensorNormalization.lean` establishes a generic scalar formula for the
actual sheaf-tensor left unitor; it then compares

```
sheafTensorMap I.toModulesι (id M) ≫ sheafTensorLeftUnitIso M
```

to

```
(twistDownIdealTensorIso j M hM).hom ≫ (insertionSequence j M).f
```

using the already authored **DRR original pure-tensor multiplication theorem** `twistDownIdealTensorIso_section_mul` and the same sheafification-unit adjunction.

`OriginalVerticalComponentInsertionIdentified.lean` uses that comparison to identify the original ideal-tensor insertion with the native-kernel insertion and to attach the **same** map as the first arrow of the actual original exact row.

**Acceptance caveat:** all these declarations are *uncompiled source*. The pairwise equality is a proposed Lean proof; no kernel-certified map equality is being claimed.

## Explicit donor choices and non-reuse boundaries

- **Reuse Mathlib:** `Scheme.Hom.toImage`, its actual factorization iso for closed immersions, `ShortComplex.kernelSequence_exact`, `ShortComplex.isoMk`, `ShortExact.gIsCokernel`.
- **Reuse DRR:** `CommonFrames.tensorInvGFIso`, `twistDownIdealTensorIso`, `twistDownIdealTensorIso_section_mul`, `insertionSequence`, `closedImmersion_unit_epi`, `insertionSupportedQuotientIso`.
- **Reuse Vasiu:** `IdealSheafData.toModules`, `toModulesι`, preserving literal ideal inclusion.
- **Reuse Faltings original:** actual original component, native `i.ker.IsInvertible` source, original positive twist, regularity and dimension hypotheses.
- **Do not reuse:** DRR finite-flat-horizontal `RelEffCartierDivisor` assumption or its supported `H^1=0` results for the general proper vertical component. Such an inference is false in general.
- **No bulk merges**, no replacing the component, no new free-standing generic determinant model.

## Updated reverse gap-5 frontier after this source advance

1. **Validate exact small imports and theorem statements** of six new modules, including any API/normalization corrections. The six focused `Verification/FaltingsOriginalVerticalComponent...Audit.lean` files are unexecuted sources, **not** results.
2. **M: original supported cohomology.** Transport `j_*j^*M` along the proved over-X component iso to `i_*i^*M` *with the literal map*, and construct the original finite-field action and `H^0,H^1` comparison for the actual proper component. Do not silently discard `H^1`.
3. **M: exact arithmetic determinant/chi increment.** Use the already developed DRR long exact cohomology and determinant machinery on the above actual six-term cohomology row, keeping finite-length/torsion normalization; prove the genuine metric compatibility at infinity.
4. **M: actual component RR and adjunction.** Deduce the original finite-field degree/dualizing formula, including constants-field degree and component multiplicities. Derive the literal original vertical pairing increment `⟨C_v,2D+C_v−ω⟩/2`.
5. **M: remaining original RR rules:** horizontal same-insertion Green metric, genuine infinite scaling, arbitrary arithmetic-divisor decomposition/principal relations. The terminal global RR/Noether/zeta/covering and separate 2021 semistable endpoints remain open.

High-level parent gaps 4 (Green/metric), 3 (Sym² Cartier), 2 (nonaffine quotient) and 1 (arbitrary-open invariant sheaf) did not change in this iteration.

## Receipt inventory

New files:
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentCanonicalInsertion.lean`
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentNativeSubscheme.lean`
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentNativeInsertionExact.lean`
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentOriginalExactRow.lean`
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentTensorNormalization.lean`
- `RequestProject/Faltings/Calculus/OriginalVerticalComponentInsertionIdentified.lean`
- Six matching narrow `Verification/FaltingsOriginalVerticalComponent...Audit.lean` modules.

The existing `OriginalVerticalComponentCanonicalInsertion.lean` was also repaired to correct the associativity rewrite direction; neither the initial nor the revised source has been compiled here.

**All six new modules are U, not R.** No further mathematical completion or gap-count decrease is asserted as compiler-certified.
