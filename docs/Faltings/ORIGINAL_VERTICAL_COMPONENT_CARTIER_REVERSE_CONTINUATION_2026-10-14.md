# Faltings original vertical component — reverse continuation (2026-10-14)

**Branch:** `codex/faltings-branch`. **Starting HEAD:** `8c417d79f9d9399d2755a5a1c0c1490c41b683f9`.

## Exact new source contributions

This continuation keeps the original geometric vertical component
`originalVerticalComponentScheme C x v hx` and its **same immersion**
`i := originalVerticalComponentImmersion C x v hx`.
No auxiliary divisor, generic local-ring replacement, finite-flat-horizontal
assumption, or arbitrary regular equation is introduced.

1. `RequestProject/Faltings/Calculus/OriginalVerticalComponentStalkRankOne.lean`
   - `originalRegularModel_componentStalk_singletonBasis`: under explicit
     original model integrality, all-stalk regularity and dimension ≤2,
     reuses the checked generator
     `originalRegularModel_componentStalk_regularGenerator` and the
     **existing Mathlib** `Ideal.basisSpanSingleton` to give the actual
     native immersion stalk kernel a rank-one basis.
   - `originalRegularModel_componentStalk_free`: native free stalk module.
   - `originalRegularModel_componentAffineIdeal_localizedBasis`:
     transports precisely that basis backwards through the already existing
     `affineIdealLocalizedEquiv` to the **same original affine kernel's
     actual localized module**.
   - **Status U:** committed source only; audit probes created, not run.

2. `RequestProject/Faltings/Calculus/OriginalVerticalComponentIdealSheafDonor.lean`
   - `originalVerticalComponent_idealSheaf_isQuasicoherent`:
     directly instantiates the **existing Mumford/Archimedean donor**
     `ArithCoh.Archimedean.originalClosedImmersionIdeal_isQuasicoherent`
     on the literal original immersion kernel sheaf.
   - `originalVerticalComponent_idealSheaf_affineFinitePresentation`:
     reuses original projective-surface Noetherianity and the already
     proved inclusion-preserving affine section-kernel comparison/
     finite-presentation producer.
   - **Status U:** committed source only; audit probes not run.

3. `RequestProject/Faltings/Calculus/OriginalVerticalComponentAwayUnitIdeal.lean`
   - `originalVerticalComponent_idealOn_away_eq_top`: the literal
     immersion ideal sheaf is the unit ideal on an **actual affine
     neighborhood disjoint from the original prime closure**. Reuses
     `originalVerticalComponentImmersion_kernel_vanishingIdeal`
     and Mathlib's `PrimeSpectrum.vanishingIdeal_empty`.
   - `originalVerticalComponent_away_exists_affineUnitIdeal`:
     finds such an affine neighborhood at each original surface
     point not lying on the component. The regular generator there is
     the canonical unit `1`, not an added frame assumption.
   - **Status U:** committed source only; audit probes not run.

Each source has a corresponding
`Verification/FaltingsOriginalVerticalComponent{StalkRankOne,IdealSheafDonor,AwayUnitIdeal}Audit.lean`.
Their `#print axioms` statements are **source probes, not successful
kernel or compilation receipts**. No local `lean`/`lake` installation
or runnable CI was available to this session. Do not promote any U item
to an independently accepted R item.

## Exact donor-first dependency decisions

- **Faltings earlier checked:** real reduced vertical component and
  original closed immersion, height-one native prime kernel,
  nonzero regular stalk generator, affine ideal section module,
  actual ideal-module localization and the finite original
  horizontal–vertical meeting/length/residue sum.
- **Mathlib:** `Ideal.basisSpanSingleton` (rank-one actual local module)
  and `PrimeSpectrum.vanishingIdeal_empty` (away-from-support unit ideal).
- **Mumford/Archimedean donor:** `originalClosedImmersionIdeal_isQuasicoherent`,
  reused on the literal vertical immersion. No new quasicoherence proof.
- **Vasiu donor ready for next step:** `VasiuICM.regularPrincipalIdealEquiv`,
  `IdealSheafData.isFrameOn_regularEquationSection`, and
  `ArithCoh.Archimedean.invertibleIdeal_toModules_locallyRankOne`
  provide genuinely inclusion-compatible sheaf trivializations
  **once the regular equations on affine neighborhoods have been produced**.
  Do not rebuild these frame theorems.
- **DRR donor downstream:** `SheafLambdaExact.sheafLambdaClass_exact`
  handles H0/H1 with genuine cohomological hypotheses; positive twist
  `RelEffCartierDivisor` only handles **finite-flat horizontal**
  divisors, so its structure cannot be reused as a vertical component.
- **P1 cohomology donor:** `P1SheafDuality` gives actual O(n)
  on P1; it does not give RR on an arbitrary original finite-field
  component without an actual P1 identification.

## Updated first missing mathematical proof

**Gap 5 / vertical RR, local Cartier leaf:**

At every point *on* the original vertical component, local regular
generators now have actual rank-one native kernel bases; the global
ideal sheaf is source-proved quasicoherent and its affine section
modules are finitely presented. At every point *off* that component,
a unit-ideal affine neighborhood is source-proved.

**Next, and not yet proved:** for each point on the component, use
genuine affine localization/finite presentation and a principal-basic
neighborhood refinement to lift its **specific native stalk generator**
to an actual section of `i.ker` (equivalently, its module sheaf).
Prove that section generates the SAME ideal on the new neighborhood
and is a nonzerodivisor there, not just at the single stalk. Then
apply the already constructed Vasiu frame theorem and its
`IsInvertible` interface to obtain the globally invertible
original ideal. Identify `i.ker.toModules` with the existing
`immersionIdealSheaf i` without replacing the original inclusion.

**Following gap 5 interfaces, unchanged:** construct positive
vertical twist and **same-inclusion** exact restriction row;
identify actual component finite-field H0/H1 and cohomological degree;
obtain volume-exact arithmetic chi including component H1 and
metric normalization; finally prove vertical adjunction/global
intersection increment, then join original horizontal, infinite and
divisor-generation rules. The terminal original RR and subsequent
Noether/zeta/covering assertions remain open.

## Reverse-order bisection checkpoint

The 1984 original-RR parent gap (5) is **still open**; the work
narrows a leaf rather than declaring completion. Other parent
gaps (4 original Green/metric, 3 Sym² Cartier, 2 nonaffine
quotient, 1 arbitrary-open invariant sheaf gluing) are unchanged
in this pass. Do **not** count these three source modules as
three discharged parent gaps. There was no wholesale merge from
main, DRR, Mumford or Jorgenson; all donor use was by exact
declaration/import to avoid clobbering branch-local work.
