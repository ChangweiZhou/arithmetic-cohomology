# Actual algebraic-to-analytic cohomology maps

This checkpoint constructs the comparison maps from actual algebraic line sections to intrinsic holomorphic sheaf cohomology, then to the genuine Dolbeault complex. It proves that degree zero computes as the original evaluation on literal sections. Global bijectivity is still the GAGA theorem to be proved.

## Geometry and maps

Fix a number field K, a `ProjectiveFlatRelativeCurve K`, an embedding σ : K →+* ℂ, smooth relative dimension one for the generic fibre, and a module sheaf L on the arithmetic curve. The actual complex fibre and its actual complex rational points determine `complexFibreAnalytificationMap`. The openwise construction works on every scheme open U; it restricts the algebraic section to each frame intersection and evaluates there. Its analyticity is proved by principal localization, without assuming extension to a global section.

`complexFibreAlgebraicLineSheafEvaluation` is the resulting additive sheaf morphism from `modAb (complexLine C σ L)` to the direct image of the intrinsic holomorphic line sheaf. It respects restriction and actual constant scalar endomorphisms. At the top open it agrees with the existing global algebraic line realization into the actual dbar kernel.

For any continuous map, `continuousSheafPullback` is the actual exact inverse-image functor on additive sheaves. `continuousPullbackFreeYonedaIso` identifies the pulled-back free open generator with the generator of the inverse-image open using the adjunction and its literal section representation. `continuousSheafCohomologyMap` uses the exact-functor Ext map and actual pre/postcomposition to construct the cohomology map in every degree.

Applying this construction gives `complexFibreAlgebraicAnalyticCohomologyMap` in every degree/open and `complexFibreGlobalAlgebraicAnalyticCohomologyMap` globally. The checked analytic comparison yields `complexFibreAlgebraicToDolbeaultH0` and `complexFibreAlgebraicToDolbeaultH1`. The latter additionally takes `LocallyRankOne L`, as required by the genuine analytic short exact sequence. Their realization theorems identify exactly the analytic cohomology classes they represent.

`continuousSheafCohomologyMap_degree_zero` proves the literal formula

    H0AddEquiv G (f⁻¹U) (continuousSheafCohomologyMap f F G φ 0 U x)
      = φ.app U (H0AddEquiv F U x).

The proof includes exact-functor compatibility with degree-zero morphisms and general Ext composition. The comparison is therefore derived from the actual sheaf map, with its degree-zero behavior proved rather than supplied as an interface assumption.

## Checked scope and remaining work

Ten new source/audit modules passed focused Lean 4.28.0 checks. All 34 named axiom queries use only `propext`, `Classical.choice` and `Quot.sound`. The verification JSON records accepted per-module exits and hashes; the text companion contains their actual output. Earlier failed preparations remain historical and are not counted as passing batches. No full shared-tree build is claimed.

These are genuine comparison maps, not GAGA isomorphisms. No injectivity or surjectivity is claimed here. In particular, a map of algebraic sections to holomorphic sections need not be surjective on a general nonproper open. Genuine global H0/H1 bijectivity, compatibility with the arithmetic S6 cohomology model, integrated Hodge metrics and spectral Quillen comparison remain. Smooth coefficient-sheaf H1 vanishing does not imply the full integral H1 vanishing required by Codex's acyclic insertion theorem; integral torsion must remain visible.

## Shared ownership

Codex continues the integral insertion/pairing and global Mumford side. Sparkie continues the analytic realization and its actual cohomology/metric comparison. This checkpoint preserves the Codex Hodge-patch and iterations VIII–X work already in the branch; its coefficient metric supplies no missing compact Hodge pairing, patch measure, node mass or integral basis index.
