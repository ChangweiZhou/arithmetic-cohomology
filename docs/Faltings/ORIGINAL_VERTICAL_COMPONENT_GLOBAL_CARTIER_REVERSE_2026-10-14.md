# Faltings reverse gap-5 iteration: actual original vertical Cartier ideal and positive twist

**Date:** 2026-10-14 (New York). **Branch:** codex/faltings-branch.
**Starting HEAD:** 42116f955cfeef948eaa4a77194b99f44818806e.

## New mathematical source-level endpoint (NOT certified)

The original vertical component is the literal
`originalVerticalComponentScheme C x v hx`; its immersion into the
original arithmetic surface is
`i := originalVerticalComponentImmersion C x v hx`. All the new work
retains this same morphism and its `i.ker`. No auxiliary Cartier
divisor, independent local equation, synthetic local ring, horizontal
finite-flat hypothesis, or numerical RR statement is assumed.

The new endpoint is

- `originalRegularModel_componentIdeal_isInvertible` in
  `OriginalVerticalComponentGlobalCartier.lean`, producing
  `i.ker.IsInvertible` under the explicitly stated original integrality,
  regular local-ring embedding dimension, and dimension ≤2 conditions.
- `originalRegularModel_componentIdeal_toModules_locallyRankOne`:
  invokes the **existing Vasiu/Archimedean** regular-equation sheaf
  donor on this same ideal; it does not construct a replacement
  line module.
- `originalRegularModel_verticalPositiveTwist` and
  `originalRegularModel_verticalPositiveTwist_cancel`:
  specialize the **generic** DRR `CommonFrames` inverse-cocycle
  and tensor-cancellation machinery to the actual original vertical
  component ideal module. In particular, the component is **not**
  passed to the horizontal `RelEffCartierDivisor` record, since
  it is not finite flat over the number-ring base.

### Reverse proof chain (all new items U / uncompiled)

1. `OriginalVerticalComponentPrincipalOpenSquare.lean`:
   `originalAffinePrincipalLocalization_range`,
   `originalAffinePrincipalLocalizationOverOpenIso`, and
   `originalAffinePrincipalLocalizationOverOpenIso_hom_ι`
   show the true localization-to-X map is the SAME morphism as
   the original surface basic-open immersion after the canonical
   scheme isomorphism. The generic
   `originalAffinePrincipalLocalization_originalSheafSquare`
   transports arbitrary actual module sheaves through this square.
2. `OriginalVerticalComponentActualOpenLineFrame.lean`:
   `originalAffinePrincipalLocalization_descentLineFrame` pulls
   a principal-Spec frame back along the *inverse* of that
   over-X isomorphism, using Mathlib's pullback composition,
   congruence, identity and unit isomorphisms.
   `originalRegularModel_componentIdeal_existsActualOpenLineFrame`
   specializes it to the very same original vertical immersion ideal
   sheaf at each component point.
3. `OriginalVerticalComponentNativeIdealEquation.lean`:
   for an actual ideal with a singleton basis, derives
   `I = (b ())`. On a domain, if the actual ideal is nonzero,
   its equation is a nonzerodivisor. No regularity input is
   inserted here beyond the domain and nonzero ideal.
4. `OriginalVerticalComponentLineFrameEquation.lean`:
   `originalImmersionIdeal_nativeBasisOfLineFrame` transports the
   original sheaf frame to a singleton basis of
   `RingHom.ker (i.app U).hom` using the pre-existing *inclusion-
   preserving* `immersionIdealSectionsIso`; its equation theorem
   rewrites that exact ideal as `i.ker.ideal U`.
5. `OriginalVerticalComponentNonzeroAffineIdeal.lean`:
   the true component immersion kernel is the original affine
   prime `primeIdealOf x`; its height one excludes the zero
   ideal on EVERY affine open containing an actual component
   point. This uses the prior checked
   `originalHeightOne_affinePrime_height` and genuine
   `originalVerticalComponentImmersion_kernel_idealOn` donors.
6. `OriginalVerticalComponentGlobalCartier.lean`:
   builds nonzerodivisor principal equations on the original
   component from (1)–(5), then covers points off the component
   by the previously obtained **unit ideal** equations.
   Its theorem targets the exact pre-existing
   `Scheme.IdealSheafData.IsInvertible` type, rather than a
   conditional assertion that the component is Cartier.
7. `OriginalVerticalComponentPositiveTwist.lean`:
   reuses DRR `CommonFrames`, `invGF_locallyRankOne` and
   `tensorInvGFIso` for the original ideal module and any
   genuine locally rank-one sheaf N.

**Critical distinction:** These files are not successfully checked by
Lean in this session; they are authored proofs at the source level.
All seven corresponding `Verification/FaltingsOriginalVerticalComponent
...Audit.lean` files are unexecuted axiom probes. No claim of a
compiled new Cartier theorem or a successful full branch build is
made. The original prior accepted modules and pin remain the only
independently reported checked results.

## Corrected smallest remaining mathematical gap

**First missing original-RR bridge after validating this source:**

- Identify the original `immersionIdealSheaf i` and
  `i.ker.toModules` canonically, with compatibility of their
  **literal inclusions into the original O_X**, not just abstract
  isomorphic line modules.
- Build the original **normalized canonical insertion map**
  `N → N(C_v)` from that same ideal inclusion (or its dual),
  and the genuine quotient sheaf of the original component
  `i_* (N(C_v)|_{C_v})`. Establish the exact sequence as
  actual sheaves with the original maps.
- Invoke existing DRR long exact cohomology / determinant machinery
  while retaining **H¹ of the proper vertical component**, including
  torsion and finite-residue-field normalization. The supported
  finite-flat-horizontal H¹-vanishing donor does **not** imply
  H¹ vanishes for a full vertical component.
- Prove finite-field curve RR/adjunction on this actual component
  with the correct constant-field degree; then connect the
  determinant/metric Euler-characteristic increment to the global
  original vertical pairing
  `⟨C, 2D + C − ω⟩/2`.

The other original RR rules (horizontal same-insertion Green norm,
infinite scaling, arbitrary divisor-generation/principal relations)
remain open. Wider Faltings theorems (Noether, elliptic,
divisor-zeta, covering density), symmetric quotient and
Green/theta endpoints, and the separate 2021 degeneration
paper also remain open. Do not count the new source module
count as a theorem-gap closure until Lean verification and
the terminal consumer are obtained.

## Exact reuse — avoid duplicate proof work

- **Mathlib:** `IsOpenImmersion.isoOfRangeEq`,
  `Scheme.Modules.pullbackComp`, `pullbackCongr`,
  `pullbackId`, `IsLocalization` and the basis/ideal
  generators; all on the pinned Mathlib revision.
- **Faltings prior:** actual component, original affine prime
  height, nonzero regular *stalk* generator, affine ideal modules,
  preserved inclusion, finitely presented localized basis, and
  off-support original unit equation.
- **Mumford/Archimedean and Vasiu:** original ideal
  quasicoherence, affine sheaf-tilde comparison,
  `isFrameOn_regularEquationSection`, and
  `invertibleIdeal_toModules_locallyRankOne`.
- **DRR:** only generic `CommonFrames` positive-twist line
  construction and tensor cancellation. Do not infer an
  arithmetic determinant identity from a line isomorphism.

No bulk donor branch was merged. These are direct declaration-level
imports from infrastructure already in the Faltings tree.
