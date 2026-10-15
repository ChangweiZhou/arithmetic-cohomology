# Faltings: current mathematical and validation gaps

As of 2026-10-15 03:56 UTC. Branch: `codex/faltings-branch`.
Verified remote preimage for this focused update: [`805b9ffe851caef367d565340b23fddc70d3dddd`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/805b9ffe851caef367d565340b23fddc70d3dddd).

This is the authoritative current register; earlier “current”, “next” and publication-hold prose is superseded where it conflicts. The [complete previous register and iteration history](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/docs/FALTINGS_ACTIVE_BISECTION_AND_GAP_LIST_2026-10-12.md) remain preserved at that pinned revision. Checked/published work is separated from open mathematical construction, authored-but-unvalidated candidates and operational/publication work. Focused acceptance applies only to exact covered sources, not an entire branch or broad import facade. The geometry and native stalk rank-one results remain checked. This focused update additionally checks the exact original ideal-sheaf donor and principal-basis spreading, including equality with any specified native stalk basis under the actual localized germ map. The [exact checked sources and five-declaration audit scope](Faltings/ORIGINAL_VERTICAL_COMPONENT_IDEAL_AND_BASIS_SPREADING_CHECKED_2026-10-15.md) are bounded; every other U/source-only status below is retained. No whole-branch or CI claim is made.

## Checked and published; remove from the open queue

The actual horizontal/vertical local stalk, ideal, quotient, residue-field and length chain now feeds the exact finite sum. [OriginalHorizontalVerticalFiniteContribution.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/Faltings/Calculus/OriginalHorizontalVerticalFiniteContribution.lean) proves `originalHorizontalVertical_finiteContribution_actual` at the baseline. This closes the stated local finite-contribution task; it does not construct a regular surface's component, its self-intersection or the volume-exact arithmetic Euler-characteristic row.

The original height-one point now produces its actual reduced fibre component, literal closed immersion and kernel, original point closure, proper morphism to the intrinsic finite residue field and same-map base factorization. [Exact checked scope](Faltings/ORIGINAL_VERTICAL_COMPONENT_GEOMETRY_2026-10-14.md): producer and audit8 passed. This closes the component-construction/immersion prerequisite of item 1, not regular-to-Cartier or RR.

The first local algebra prerequisite is also checked: [principal maximal ideal implies principal ideal ring](Faltings/LOCAL_PRINCIPAL_MAXIMAL_IDEAL_2026-10-14.md), including nonreduced quotients. The [quotient/Nakayama and two-generator prime-ideal local algebra](Faltings/LOCAL_TWO_GENERATOR_PRIME_2026-10-14.md) is now checked too. The [regular-local height-one principal/nonzerodivisor generator step](Faltings/REGULAR_LOCAL_HEIGHT_ONE_GENERATOR_2026-10-14.md) is now checked under explicit genuine regularity and dimension ≤ 2 hypotheses. The [actual component kernel and affine prime identification](Faltings/ORIGINAL_VERTICAL_COMPONENT_PRIME_IDEAL_2026-10-14.md) is also checked: the SAME immersion kernel is the closure vanishing ideal, and its affine ideal is the original primeIdealOf x. The [SAME native component stalk-map kernel is now checked prime of height one](Faltings/ORIGINAL_VERTICAL_COMPONENT_STALK_PRIME_2026-10-14.md), via actual affine localization and the original stalk-dimension-one index. The [explicit original regular integral model adapter](Faltings/ORIGINAL_REGULAR_MODEL_COMPONENT_GENERATOR_2026-10-14.md) now derives actual Noetherianity and produces nonzerodivisor generators of those SAME native stalk kernels under the original integrality, all-stalk regularity equality and local dimension ≤2 hypotheses. The [actual ideal-sheaf affine module comparison](Faltings/IMMERSION_IDEAL_AFFINE_MODULE_2026-10-14.md) now identifies sections with the native ring-map kernel, preserves its literal inclusion and derives finite presentation over the Noetherian affine coordinate ring. The [SAME actual ideal module and ideal-sheaf sections now genuinely localize to the native stalk kernel](Faltings/IMMERSION_IDEAL_STALK_LOCALIZATION_2026-10-14.md), preserving the original inclusion and surface germ. The [native original component stalk singleton basis/freeness and same-affine-ideal localization transport](Faltings/ORIGINAL_VERTICAL_COMPONENT_STALK_RANK_ONE_CHECKED_2026-10-15.md) are now focused-checked: the exact producer and three-declaration audit passed with only `propext`, `Classical.choice`, and `Quot.sound`. The [actual ideal-sheaf QC/affine finite-presentation donor and matched principal-localized basis spreading](Faltings/ORIGINAL_VERTICAL_COMPONENT_IDEAL_AND_BASIS_SPREADING_CHECKED_2026-10-15.md) are now focused-checked too. The denominator avoids the actual point prime; the genuine basic open contains the point; the localized germ sends the resulting basis exactly to any specified native stalk basis. Genuine ideal-sheaf frames and regular equations, including the complement unit-ideal case, remain unaccepted. This does not close item 1.

## Corrected foundational Riemann–Roch reuse

- [P1SheafDuality.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/SheafCohomology/P1SheafDuality.lean) already supplies actual `ArithCoh.P1Geom.sheafH0_coeff` and `sheafH1_coeff` for O(n) on P1 over **any commutative ring**. In particular, over a finite field they give dim H0−dim H1=n+1 without assuming RR. This special case is available and should be reused after proving that the actual component/line is P1/O(n).
- General `CurveRRData.riemannRoch` in [M5GagaRR.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/Archimedean/M5GagaRR.lean) is conditional on the actual chiStep/chiFactor, degree representatives, base dimensions and duality data. A bounded reverse search of the authorized Main/DRR/Faltings/Mumford sources found no supplied actual constructor discharging these fields. The `vertical_slope` consumer assumes hRR. This is neither “all finite-field RR absent” nor “general actual curve RR complete.”
- Reuse the genuine projective finite-cohomology, Serre-vanishing and projective-space duality machinery: [ProjectiveCohomology.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/ProjectiveFiniteness/ProjectiveCohomology.lean), [SerreVanishing.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/ProjectiveFiniteness/SerreVanishing.lean), and [AllDegrees.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/PNSerreDuality/AllDegrees.lean). Those donors still require the original component/scalar/cohomology attachment.

## Current vertical RR critical path

1. **Actual regular-surface component and literal inclusion.** The original height-one point now produces the genuine reduced component C_v and its literal closed immersion. The explicit original regular integral model hypotheses now yield actual stalk nonzerodivisor generators, a checked native singleton basis, and a checked basis of the same ideal-section module on a principal localization, with equality to any specified native stalk basis under the actual localized germ map. The genuine surface basic open contains the component point. Still validate the downstream same-map and inclusion-preserving sheaf-frame/regular-equation candidates, including the complement unit ideal, to derive Cartier invertibility of this exact immersion ideal and construct twistDown(i,O(D+C_v)) ≅ O(D), with the isomorphism matching the canonical divisor inclusion. A nonempty vertical component is not finite-flat over O_K; the horizontal relative finite-flat Cartier record cannot replace it. Whole-fibre ideal data does not supply component decomposition/multiplicities.
2. **Actual component cohomology and degree.** Use the original restriction quotient and closed-immersion cohomology comparison, and obtain the true finite-field action and finite H0/H1 of the restricted line. Evaluate its cohomological RR/degree identity, retaining the constants-field degree. Do not silently assume geometric connectedness or constants-field degree one. General component RR has not been supplied by the conditional consumer or by the P1 special case alone.
3. **Volume-exact arithmetic chi with both H0 and H1.** Prove the same-map equality Δchi=log(card H0(C_v,M))−log(card H1(C_v,M)), then its finite-field dimension form. Reuse the actual Ext/LES maps and [SheafLambdaExact.lean](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/adcde908ea468ea210794ad09bede65ab14d4015/RequestProject/DRR/Divisor/SheafLambdaExact.lean) after establishing its finite-module and H2-vanishing or last-map-surjectivity hypotheses. Component H1 must not be set to zero. Infinite-place metric/volume compatibility of the actual vertical insertion is required; a Picard-class identity alone loses numerical torsion log-cardinality.
4. **Original component adjunction/global pairing.** Identify degree and chi(O_C) with the same global intersection pairing and dualizing line, preserving multiplicities and constants-field normalization. Derive the literal vertical increment <C,2D+C−omega>/2. Generic bilinear rearrangement or a numerical eulerCharRR definition does not construct this arithmetic chi.

DRR's finite-supported H1/native H0 row and Ext–LES extraction are now checked and published at e64c3c7b09d64df86584681ad333298fcea4b877. Reuse [the exact D scope](https://github.com/ChangweiZhou/arithmetic-cohomology/blob/e64c3c7b09d64df86584681ad333298fcea4b877/docs/DRR/ORIGINAL_SUPPORTED_H1_AND_H0_ROW_CHECKED_2026-10-14.md); its finite-support H1 vanishing must not be transferred to a general proper vertical component.

## Horizontal and other 1984 obligations retained

- Horizontal RR still needs the same-arithmeticInsertion Green norm comparison, actual infinite-place increment, principal-relation/generation independence and the cohomological chi/pairing attachment.
- The original universal two-point divisor has authored quotient/gluing/inclusion and rank-two finite-flat candidates; retain their validation needs, actual ordered factor-swap and Sym² descent, determinant H0/H1 filtration/signs, genuine Green O(p)/canonical area, theta and presentation independence. Do not reopen a source-built predecessor as wholly absent or call an uncompiled source accepted.
- Theorem 2: actual large-degree Haar volume/theta-Green estimates. Theorem 4: true component intersection matrix/radical and Jacobian/theta/Néron–Tate/Mordell–Weil/signature attachments. Theorem 5: dualizing positivity and effective-section/adjunction estimates.
- Theorem 6: one canonical Mumford section, its own finite orders, intrinsic duality/trace, integral descent and Quillen/delta metric normalization; reuse Mumford ownership. Theorem 7: actual elliptic Weierstrass/discriminant/period-eta/Green normalization. Theorems 8–9: genuine effective-divisor/section correspondence, Green L² lattice and classwise pole, covering/projection geometry, bad-image/reducible-divisor and Gaussian estimates.
- Theorem 3 RR does not require proving Noether first; its base constant is chi(O_X).

## Separate 2021 degeneration obligations retained

Construct the genuine semistable analytic/plumbing family and its period/residue/parameter-to-graph-length comparison; prove uniform original Green asymptotics including collisions/diagonal and separating/nonseparating cases; connect actual Quillen/determinant/delta and det Im Ω with exact constants; establish general dual-graph aggregation and model independence. Finite graph identities do not imply these analytic results. Retain the tracked source-sign normalization issue and the one-loop −6 log det(Im Ω) term.

## Validation and operational boundary

The exact local finite-contribution packet is checked/published, with no omitted completed packet found in the reconciled publication inventory. Historical universal-double and global/metric source candidates still need their own validation or construction. The actual height-one component geometry is now focused-checked; the next work is regular-to-Cartier and the genuine same-inclusion line attachment, not another generic exactness theorem. No whole-branch build or end-to-end 1984/2021 completion is claimed.



## Post-baseline source-only continuation — 2026-10-14, after 8c417d79

New bounded original-component reverse work is logged at
[ORIGINAL_VERTICAL_COMPONENT_CARTIER_REVERSE_CONTINUATION_2026-10-14.md](Faltings/ORIGINAL_VERTICAL_COMPONENT_CARTIER_REVERSE_CONTINUATION_2026-10-14.md).
The three modules were initially published **uncompiled**. Current status, after the focused rank-one and ideal-donor checks on 2026-10-15:

- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentStalkRankOne.lean`: actual native immersion kernel singleton basis/freeness and corresponding **same-affine-kernel localized** basis, reusing the checked regular local generator and Mathlib's `Ideal.basisSpanSingleton`. Only `open Module` was added; see the [exact checked receipt and scope](Faltings/ORIGINAL_VERTICAL_COMPONENT_STALK_RANK_ONE_CHECKED_2026-10-15.md).
- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentIdealSheafDonor.lean`: the original immersion ideal sheaf's quasicoherence from the accepted closed-immersion QC core, and affine finite presentation from the accepted original projective Noetherianity and ideal-module sections theorem. Its exact producer and two-declaration audit passed; see the [bounded checked receipt](Faltings/ORIGINAL_VERTICAL_COMPONENT_IDEAL_AND_BASIS_SPREADING_CHECKED_2026-10-15.md).
- **U (unchanged):** `OriginalVerticalComponentAwayUnitIdeal.lean`: exact unit ideal of the original component immersion on all affine opens outside its support and existence of such an affine neighborhood at each off-support surface point.

Each source has an ordinary axiom-audit file. The rank-one and ideal-donor audits subsequently passed; `OriginalVerticalComponentAwayUnitIdeal.lean` and its audit remain U/unexecuted. The separate basis-spreading producer and its three-declaration audit also now pass, including literal matching to a specified native stalk basis. No other downstream source-only module is validated. The next acceptance leaf is **transporting the checked principal-localized ideal basis to a genuine surface-open ideal-sheaf frame and regular equation, preserving the same original map and inclusion**, together with the unaccepted off-support unit case. Then derive global invertibility and the SAME original positive vertical insertion with the canonical map.

Vertical component H0/H1, finite-field RR, exact arithmetic chi, adjunction/intersection and all terminal RR rules remain open. The other reverse 4→3→2→1 parent gaps are unchanged. No local Lean/Lake/kernel execution or CI acceptance was performed in that original source-only continuation. The later focused rank-one, ideal-donor and basis-spreading acceptances are the explicit exceptions recorded here; none is a CI or whole-branch result.


## New reverse gap-5 iteration — principal localization and actual sheaf frames, 2026-10-14

This section supersedes the earlier *first missing leaf* description
"spread the native rank-one stalk basis to a principal localization."
That step was **authored and pushed** in the original continuation and is now **focused-checked**, including the matched-basis equality. See
[the original source ledger](Faltings/ORIGINAL_VERTICAL_COMPONENT_PRINCIPAL_SPREAD_2026-10-14.md) and the [exact 2026-10-15 acceptance](Faltings/ORIGINAL_VERTICAL_COMPONENT_IDEAL_AND_BASIS_SPREADING_CHECKED_2026-10-15.md).

- **R (focused-checked 2026-10-15):** `OriginalVerticalComponentBasisSpreading.lean` obtains the
  original immersion-ideal-module's basis over `Localization (.powers r)`
  using Mathlib's `Module.FinitePresentation.exists_basis_localizedModule_powers`,
  with `r` outside the *actual* affine point prime and the actual surface
  basic open containing the point. For any specified native stalk basis `b`,
  the produced basis `b'` satisfies `LocalizedModule.lift ... (b' j) = b j`
  for every index under the existing genuine ideal-section-to-stalk-kernel map.
  The exact producer and all three audit declarations passed; no new
  finite-presentation or localization theorem is rebuilt.
- **U:** `OriginalVerticalComponentPrincipalSpecLineFrame.lean` applies
  the existing Archimedean/Mumford original ideal affine tilde,
  `principalTildeBasisFrame`, and `freeOneIso` to trivialize the true
  original immersion ideal sheaf over that principal localization Spec.
- **U:** `OriginalVerticalComponentPrincipalBasicOpenIso.lean` uses
  Mathlib's affine basic-open localization to identify that principal
  Spec with the actual original surface basic-open **as schemes**.
- **U:** `OriginalVerticalComponentAwayLineFrame.lean` completes the
  off-component unit-equation case in the existing `IsInvertible`
  local equation format, then constructs an actual restricted ideal
  sheaf frame using Vasiu/RelativeCanonical.

**The new first missing gap-5 leaf** is a *single compatibility square*:
identify the composite original affine Spec localization map to the
surface with the true basic-open immersion, and transport the source
line frame along that map while preserving the **same original ideal
inclusion**. Then derive on-support regular principal equations and
globally invertible original vertical ideal, not merely a line sheaf
with an unspecified inclusion. This is narrower than the prior
"spread the stalk basis" task. Subsequent vertical cohomology,
H0/H1, finite-field RR, arithmetic chi, adjunction and original
horizontal/infinite/divisor rules remain mathematically missing.
Parent gaps 4, 3, 2, 1 and all terminal 1984/2021 assertions
remain open.

**Validation:** the four module-specific `#print axioms` files were
originally committed without execution. On 2026-10-15 the exact
`OriginalVerticalComponentBasisSpreading.lean` producer and its three-declaration
audit passed, with only `propext`, `Classical.choice` and `Quot.sound`.
The other three modules and their audits retain U/source-only status.
The principal-Spec frame, basic-open comparison and off-component line-frame
candidates are not accepted by this check. No whole-branch or CI claim is made.


## Reverse gap-5 continuation — genuine native vertical Cartier source / DRR positive-twist reuse (2026-10-14)

See [the exact new proof chain and status ledger](Faltings/ORIGINAL_VERTICAL_COMPONENT_GLOBAL_CARTIER_REVERSE_2026-10-14.md).
The previous first missing leaf (principal-Spec frame to same original surface basic-open immersion and inclusion) now has **source-level candidates**, as follows:

- **U:** `OriginalVerticalComponentPrincipalOpenSquare` identifies the actual localization-to-surface map with the original basic-open immersion using their **same image and the canonical morphism equality**, then gives a generic original-module-sheaf pullback square.
- **U:** `OriginalVerticalComponentActualOpenLineFrame` descends the original ideal-module frame to an actual original surface principal open, using that exact square.
- **U:** `OriginalVerticalComponentNativeIdealEquation` plus `OriginalVerticalComponentLineFrameEquation` derive a principal **same-ring-map-kernel** equation from the actual immersion-ideal sheaf frame. The original sheaf inclusion is retained through the existing `immersionIdealSectionsIso`, not replaced by an abstract one-dimensional vector space.
- **U:** `OriginalVerticalComponentNonzeroAffineIdeal` derives nonzero original affine ideal at every incident original-component point from the original height-one prime (the original surface is explicitly integral).
- **U:** `OriginalVerticalComponentGlobalCartier` combines these on-support nonzerodivisor equations with the existing off-support unit equations to produce the literal `originalRegularModel_componentIdeal_isInvertible` with target `i.ker.IsInvertible`, and obtains `LocallyRankOne i.ker.toModules` via existing Vasiu/Archimedean donors.
- **U:** `OriginalVerticalComponentPositiveTwist` constructs `N(C_v)` and tensor cancellation directly from DRR's **generic** `CommonFrames` implementation on that original ideal module. It does not use the DRR horizontal `RelEffCartierDivisor`, since a vertical component is not finite flat over the Dedekind base.

**New first missing leaf:** after independent Lean acceptance of these source candidates, make the canonical **same-inclusion** comparison between `immersionIdealSheaf i` and `i.ker.toModules`, then construct the actual vertical `N → N(C_v)` map and its genuine sheaf quotient/LES/determinant norm comparison (retain component H¹). The generic cocycle/tensor cancellation alone does **not** establish the vertical arithmetic Euler-characteristic increment.

**Verification restriction:** seven new exact `#print axioms` audit source files were committed but **not run**. No Lean, Lake, kernel or CI receipt is available for any of these new modules. Their no-`sorry` static source status is not checked theorem acceptance. The true source-level mathematical frontier is narrower, but the original-RR parent gap remains open; other parent gaps and terminal 1984/2021 theorems are untouched.


## Next reverse gap-5 iteration — original canonical vertical exact insertion (2026-10-14)

New focused source ledger: [ORIGINAL_VERTICAL_CANONICAL_INSERTION_EXACT_2026-10-14.md](Faltings/ORIGINAL_VERTICAL_CANONICAL_INSERTION_EXACT_2026-10-14.md).
This supersedes the preceding "missing canonical positive insertion map" entry **at source-candidate granularity only**:

- **U:** `OriginalVerticalComponentCanonicalInsertion.lean` constructs the ACTUAL arrow
  `N → N(C_v)` using the inverse `I.toModules ⊗ N(C_v) ≅ N` and the original
  `I.toModulesι : I.toModules → O_X`, with a pure section-tensor normalization.
- **U:** `OriginalVerticalComponentNativeSubscheme.lean` identifies the literal
  `C_v` with the subscheme of its SAME immersion ideal over `X`;
  `I.toModules` and `immersionIdealSheaf I.subschemeι` (and their ideal inclusions)
  are definitionally the same sheaf kernels. No new comparison assumption.
- **U:** `OriginalVerticalComponentNativeInsertionExact.lean` reuses DRR's
  actual `twistDownIdealTensorIso`, `insertionSequence`, `closedImmersion_unit_epi`,
  and `insertionSupportedQuotientIso` for this **vertical** native subscheme.
- **U:** `OriginalVerticalComponentOriginalExactRow.lean` transports the native
  source to the ORIGINAL `N` and constructs the candidate short exact row
  `0 → N → N(C_v) → j_*j^*N(C_v) → 0`, with genuine cokernel and quotient
  projection compatibility, *without assuming component H¹=0*.
- **U:** `OriginalVerticalComponentTensorNormalization.lean` and
  `OriginalVerticalComponentInsertionIdentified.lean` compare the kernel
  arrow with the independently defined ideal-tensor arrow via the
  **existing DRR pure tensor multiplication normalization**, and target exact
  identity of that same arrow in the original short exact row.
- **Validation:** these are UNCOMPILED Lean sources, with six narrow axiom
  audit source files which were **not executed**. No accepted R completion,
  CI check or verified end-to-end arithmetic RR result is claimed.

**Next genuinely missing geometric/cohomological join:** transport the
supported `j_*j^* M` to the original component `i_*i^* M` through the
over-surface scheme iso with the same restriction unit, establish its
literal base scalar/cohomology action, finite `H^0,H^1` and the long exact
determinant/volume increment *including nonzero component H¹*. Then
apply the genuine finite-field curve RR, component adjunction and global
pairing to get `hVertical`. The horizontal, infinite, decomposition,
Noether, zeta and 2021 degeneration endpoints remain open; parent gap
families 4→3→2→1 were not changed.


## Next reverse gap-5 iteration — literal original component H⁰/H¹ and determinant Picard class (2026-10-14)

See [the scoped exact proof/verification ledger](Faltings/ORIGINAL_VERTICAL_COMPONENT_H01_DETERMINANT_REVERSE_2026-10-14.md).
The previous top missing leaf was the supported quotient's **actual** original
component H⁰/H¹ and determinant class, not a second Cartier ideal. This round
adds EIGHT new **U/uncompiled** Lean modules plus eight **unexecuted** axiom
probe files:

- **U:** `OriginalVerticalComponentSupportedCohomology`: existing
  `ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv` applied
  ALL-DEGREE to the literal original immersion
  `i : C_v → C.X`, in particular both H⁰ and H¹. Retains the
  exact original base action through its **finite** scheme residue field.
- **U:** `OriginalVerticalComponentH2Vanishing`: H^q(C_v,L)=0
  for **q≥2 only**, derived from the actual original projective fibre
  two-affine cover, closed pushforward quasicoherence and all-degree
  closed-immersion cohomology transport. H¹ is NOT assumed zero.
- **U:** `OriginalVerticalComponentSupportedFiniteness`: the
  supported native quotient `Q_j=j_*j^*N(C_v)` has finite O_K
  cohomology **in all degrees**. Uses existing `arithmeticCurve_Hq_finite`
  for the original N and positive twist and the generic Noetherian
  `finite_H_X₃_of_short_exact` donor; no finite-flatness.
- **U:** `OriginalVerticalComponentDeterminantClass`: source-level
  genuine vertical determinant **Picard-class** identity via
  `DRR.sheafLambdaClass_exact` with the actual H¹(Q_j)
  retained. The full `SerreLambda.arithmetic_HR_subsingleton`
  donor discharges H²(X,N) without an ambient P¹ restriction.
- **U:** `OriginalVerticalComponentSupportedSheafIso`: canonical
  **over-X** sheaf iso `j_*j^*M ≅ i_*i^*M` using the original
  scheme iso `C_v ≅ (i.ker).subscheme` and existing pullback/
  pushforward-composition donors; not an abstract curve substitution.
- **U:** `OriginalVerticalComponentOriginalSupportedH01`: use the
  existing `PNCoh.HR_linearEquiv_of_iso` and literal component
  closed-immersion comparison to obtain finite H⁰, finite H¹
  and all-degree O_K-linear comparison on the **actual original**
  C_v.
- **U:** `OriginalVerticalComponentOriginalDeterminantClass`: transfer
  native `λ` factor through actual over-X sheaf iso and
  `DRR.modDet_congr`. The intended exact original statement is
  `λ_X(N(C_v)) = λ_X(N) · Det H⁰(C_v,i^*N(C_v)) ·
  (Det H¹(C_v,i^*N(C_v)))⁻¹` in `Pic(O_K)`.
- **U:** `OriginalVerticalComponentOriginalSupportedAmplitude`:
  amplitude [0,1] of the **original** proper vertical supported
  sheaf `i_*i^*N(C_v)` — H²+ vanishes, H¹ remains.

**Next leaf AFTER source verification:** the exact
`η_j M` / `η_i M` map-level naturality square; actual finite
residue-field torsion lengths and `log|H⁰|−log|H¹|` with
`log Norm(v)` normalization; genuine component finite-field RR,
adjunction/vertical intersection and the METRIZED determinant/
arithmetic Euler increment. **Picard-class equality is not a
numerical arithmetic RR or a metrized determinant comparison**.

**Acceptance boundary:** these EIGHT source files have static
no-`sorry`/no-new-`axiom` scans but no local `lean`/`lake` binary,
no executed `#print axioms`, and no CI receipt. They remain **U**,
not checked **R**. Previous verified baseline not changed; the
terminal 1984 RR/Noether/zeta and separate 2021 degeneration are not
claimed complete. Parent gap families 4→3→2→1 remain unchanged.


## Next reverse gap-5 iteration — original unit square + finite residue absolute norm (2026-10-14)

See [the actual changed source and exact donor ledger](Faltings/ORIGINAL_VERTICAL_UNIT_SQUARE_AND_ABSNORM_EULER_2026-10-14.md).

- **U — normalized original restriction unit:** `OriginalVerticalComponentNormalizedRestrictionUnit.lean`
  derives from the already proved `SerreLambda.pullbackUnit_restrict` and
  `DRR.Divisor.exists_unit_factor` a true iso
  `j_*j^*N(C_v) ≅ i_*i^*N(C_v)` satisfying the LITERAL map equation
  `η_j(N(C_v)) ≫ comparison = η_i(N(C_v))`, where
  `i:C_v → C.X` is the actual original component and
  `j=(i.ker).subschemeι`. This does not assume a normalized iso.
- **U — exact LITERAL original quotient:** `OriginalVerticalComponentLiteralOriginalExactRow.lean`
  transports the earlier short exact row by that *unit-normalized* iso,
  giving `0→N→N(C_v)→i_*i^*N(C_v)→0`, whose first map is the
  original ideal-normalized canonical inclusion and whose second map
  is the actual original restriction unit, not an unspecified quotient.
  No H¹=0 hypothesis.
- **IMPORTANT U-level repair:** `OriginalVerticalComponentSupportedCohomology.lean`
  previously composed two `baseHom` maps with incompatible codomains:
  `O_K→Γ(Spec κ(v))` cannot be fed directly to `κ(v)→Γ(C_v)`.
  It now constructs the exact `O_K→κ(v)` map via
  `Scheme.ΓSpecIso` and gives a type-correct source proof of
  `baseHom(i≫C.f) = baseHom(C_v→Spec κ(v)) ∘ rho`.
- **U — actual finite-field H⁰ and H¹:** `OriginalVerticalCohomologyResidueScalar.lean`
  uses this factorization in the ACTUAL `HR` scalar action, with
  pinned `IsScalarTower.of_algebraMap_smul` and
  `Module.Finite.of_restrictScalars_finite` to turn existing
  finite O_K-cohomology into finite κ(v)-dimension. The full
  proper-component H¹ remains present.
- **U — logarithmic residue normalization:** `OriginalVerticalComponentFiniteResidueEuler.lean`
  gives `#H^q=(#κ(v))^(dim_κ H^q)` and
  `log#H⁰−log#H¹=(dim H⁰−dim H¹)log#(O_K/v)` using the EXACT original
  scheme residue field, not an arbitrary q. The tiny
  `OriginalVerticalComponentAbsoluteNormEuler.lean` specializes
  this via Mathlib `Ideal.absNorm` to the actual
  `log( Ideal.absNorm v.asIdeal )` factor.

**New gap-5 first mathematical leaf (source candidate):** identify the
actual reduced proper original component's finite-field Euler
dimension with `deg(L)+χ(O_Cv)`, allowing singular arithmetic genus,
then deduce that degree and genus from SAME original surface
adjunction/intersection. The already-authored Picard-class and
logarithmic residue-cardinality identities are NOT yet metrized
arithmetic degree. Finite/infinite metric compatibility, horizontal
Green norm, and principal-divisor decomposition remain open; terminal
1984 RR/Noether/zeta and separate 2021 degeneration remain open.

**VALIDATION REQUIRED:** all five new Lean modules, their focused
`#print axioms` probes, and the corrected older scalar lemma are
UNCOMPILED. No local Lean/Lake/kernel/CI receipt, no upgrade of U
to R, no new branch or bulk import. First practical blocker is an
actual bounded typecheck before relying on the derived proofs.
The higher parent gaps 4,3,2,1 are unchanged.


## Next reverse gap-5 iteration — any original C_v line + actual Cartier-point Euler (2026-10-14)

See [scoped source/donor/verification ledger](Faltings/ORIGINAL_VERTICAL_FINITE_FIELD_RR_CARTIER_POINT_REVERSE_2026-10-14.md).
This iteration advances the genuine finite-field RR *leaf* from the
earlier special positive-twist Euler formula; it DOES NOT claim the
finite-field RR theorem itself.

**Source U (UNCOMPILED) — exact original geometric finiteness:**

- `OriginalVerticalComponentAnyLineFiniteness.lean` proves (source)
  all-degree finite O_K-cohomology for **every actual locally
  rank-one L on the literal original vertical component C_v**,
  not merely i^*N(C_v). It uses the same original closed immersion
  `C_v→C.X→P^d_{O_K}`, derived properness/compactness/
  separatedness, existing finite affine atlases, closed-immersion
  finite-presentation pushforward and projective coherent finiteness.
- `OriginalVerticalComponentResidueFactorization.lean` extracts
  the already corrected, correctly typed original
  `O_K→κ(v)→Γ(C_v)` factorization to a SMALL geometric import
  without duplicating the original supported cohomology module.
- `OriginalVerticalComponentAnyLineResidue.lean` gives
  `Module.Finite κ(v) H^q(C_v,L)` and actual finite k-field
  cardinal powers for EVERY line. It defines the genuine
  arithmetic genus `p_a(C_v) := 1−χ(C_v,O_Cv)`,
  **without assuming h⁰(O_Cv)=1** or smoothness.
- `OriginalVerticalComponentAnyLineLogEuler.lean` proves
  `log|H⁰(L)|−log|H¹(L)| =
    (h⁰(L)−h¹(L)) log(absNorm v)` for every such L.

**Source U — the non-tautological actual Cartier zero-cycle step:**

- `OriginalFiniteFieldSixTermEuler.lean` proves alternating
  finrank identity for the ACTUAL five k-linear maps in a
  six-term exact sequence, via pinned Mathlib rank-nullity.
- `OriginalFiniteFieldSheafEulerExact.lean` instantiates
  the already developed DRR `H'mapR/extConnR` exactness to
  get genuine sheaf Euler-dimension additivity, with H¹ of
  the quotient retained unless separately proved zero.
- `OriginalVerticalComponentCartierPointEuler.lean`: for an
  ACTUAL affine Cartier zero-cycle `a:Z→C_v` (its real
  immersion ideal locally rank one, not presumed at every
  singular point), derives
  `χ(C_v,L)−χ(C_v,L(-Z))=dim_{κ(v)}H⁰(Z,a^*L)`.
  **Only** the affine support Z has H¹=0; H¹ of the
  full proper C_v is retained.
- `OriginalVerticalComponentCartierPointLogEuler.lean`
  converts that true insertion to
  `Δ(log|H⁰|−log|H¹|)=dim_{κ(v)}H⁰(Z,a^*L)·log(absNorm v)`.

**Source U — donor for degree independence:**

- `OriginalFiniteFieldSemilocalLineDegree.lean` directly
  reuses pinned Mathlib `Subsingleton (Pic A)` for semilocal
  rings to show that a genuine invertible A-module M has
  `finrank_k M=finrank_k A`. It does **not** assume the
  actual `Γ(Z,a^*L)` has been proved invertible yet.

**New smallest genuine finite-field RR leaf:**
show for the actual finite affine zero-cycle `Z` that
`A=Γ(Z,O_Z)` is semilocal and
`Γ(Z,a^*L)` is invertible as an **A-module**, preserving
the SAME base-k action. Then derive
`dim_k H⁰(Z,a^*L)=dim_k Γ(Z,O_Z)=deg_k Z`.
Next prove enough actual Cartier cycles represent all
line bundles on the possibly singular C_v. Only then
assemble `χ(C_v,L)=deg L+1−p_a(C_v)`.
Afterwards remain genuine surface adjunction, original
vertical intersection metric/determinant and global RR;
the wider gaps 4→3→2→1 remain untouched.

**Validation:** all nine new Lean source modules are
UNCOMPILED U, with nine unexecuted axiom probes.
The invalid auxiliary Mathlib import in the
rank-nullity source was repaired against the PINNED
Mathlib tree, and heavy imports of the new finite-field
branch were narrowed. No kernel/CI receipt was obtained,
no full RR certified, no fake degree defined from Euler,
and no donor branch was bulk-merged.


**Same-iteration donor refinement (2026-10-14):** the generic
`OriginalFiniteFieldSemilocalLineDegree` source now also proves
`originalFiniteField_finiteAlgebraInvertible_finrank_eq`:
for ANY finite-dimensional k-algebra A over a *finite* field k,
Mathlib's `IsArtinianRing.of_finite` makes A Artinian, so its
maximal spectrum is finite; the pinned Picard-triviality theorem
then produces `M ≃ₗ[k] A` for ANY genuine invertible A-module M.
**Do not continue rebuilding a separate semilocality proof.**
The first open geometric leaf is only the SAME original
`A=Γ(Z,O_Z)` being finite as a κ(v)-algebra and the SAME
`M=Γ(Z,a^*L)` being invertible over that A, including the
original k-scalar identification. This theorem remains source U
until Lean compiles and the focused audit executes.


## Reverse gap-5 continuation — actual finite Cartier zero-cycle degree (2026-10-14)

Full source, donor and acceptance ledger:
[ORIGINAL_VERTICAL_ACTUAL_CARTIER_ZERO_CYCLE_DEGREE_2026-10-14.md](Faltings/ORIGINAL_VERTICAL_ACTUAL_CARTIER_ZERO_CYCLE_DEGREE_2026-10-14.md).

**Seven new U source modules, no executed kernel acceptance:**

- `OriginalFiniteFieldActualAffineLineSections`: reuses DRR's genuine
  `chartSec_invertible` and the original `lineFrameIso` to
  derive invertibility of the **actual** affine scheme's
  line-sheaf global sections over its own coordinate ring.
  No auxiliary globally free basis.
- `OriginalVerticalComponentActualAffineCycle`: for an ACTUAL affine
  closed `Z→C_v`, properness of the original `C_v→Spec κ(v)`
  and pinned `IsFinite.iff_isProper_and_isAffineHom` prove the
  *same* cycle is finite over `κ(v)`. The actual
  `Γ(Z,O_Z)` is a FINITE ring (possibly nonreduced); and
  `Γ(Z,a^*L)` is an invertible module over that same ring.
- `OriginalVerticalComponentActualCycleDegree`: gives the
  genuine `κ(v)`-linear isomorphism
  `Γ(Z,a^*L) ≃ₗ[κ(v)] Γ(Z,O_Z)` via existing Mathlib
  finite-algebra Artinian / semilocal Picard triviality.
  The ORIGINAL base scalar map is used on both modules.
- `OriginalFiniteFieldDerivedH0Sections`: promotes the existing
  `SheafCoh.H0AddEquiv` (Ext-derived H⁰ equals sections)
  to an original-base-**linear** isomorphism using the
  existing exact `H0AddEquiv_comp_mk₀` naturality.
  No redefinition of sheaf cohomology.
- `OriginalVerticalComponentActualCycleH0Degree`: composing
  the existing DRR supported `H⁰` comparison with those
  two *actual* section isomorphisms identifies
  `dim_{κ(v)} H⁰(C_v,a_*a^*L)` with the **independent**
  scheme-theoretic degree `dim_{κ(v)} Γ(Z,O_Z)`. Therefore
  the previously authored genuine affine-Cartier insertion
  yields **source-level**
  `χ(C_v,L)-χ(C_v,L(-Z))=deg_{κ(v)}Z`, retaining
  potentially nonzero `H¹(C_v,L)`.
- `OriginalVerticalComponentActualCycleLogDegree`:
  upgrades the SAME original insertion to
  `Δ(log|H⁰|−log|H¹|)=deg_{κ(v)} Z·log(absNorm v)`,
  with no arbitrary cardinal or false H¹-vanishing.
- `OriginalVerticalComponentActualCycleLength`: uses pinned
  `Module.length_eq_finrank` to identify
  `deg_{κ(v)}Z=length_{κ(v)}Γ(Z,O_Z)`. The local
  surface-stalk intersection-length decomposition is
  not yet asserted.

**Next smallest mathematical leaf:** global Cartier divisor
generation/moving for arbitrary line bundles on the
LITERAL possibly singular original component `C_v`,
with correct preservation of the line-sheaf and divisor
degree; not every singular point is automatically Cartier.
Then telescope actual point-insertion Euler increments to
`χ(C_v,L)=deg(L)+1-p_a(C_v)`, prove the original
vertical adjunction/intersection link (including residue
degrees and possible fibre multiplicities), and finally
the metrized determinant/arithmetic-degree contribution.
Horizontal Green normalization and original terminal RR,
Noether/zeta and separate 2021 analytic statements remain
mathematically open; parent gap families 4,3,2,1 unchanged.

**Validation:** all seven new modules remain source U.
Their seven `#print axioms` audit files were committed but
NOT executed. No Lean/Lake/kernel/CI receipt is available,
no accepted end-to-end Faltings RR, and no donor branch
was bulk-merged. An independent typecheck is required
before counting the original Cartier point degree as R.
