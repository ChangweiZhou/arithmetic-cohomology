# CUBE-H: divisor insertion and the finite-flat norm line (class level)

**Status: machine-checked.** Every endpoint below is audited in
`RequestProject/DRR/Divisor/DivisorAudit.lean` and depends only on `propext`, `Classical.choice` and
`Quot.sound`. No `sorry`, user axiom, `unsafe`, `implemented_by` or `native_decide` occurs. This is
**CUBE-H**, not full CUBE: section 3 lists what is not claimed. No Čech complex is used, and no
file of the S6 round was modified.

**Update (CUBE-H4 to H6).** Both signs of horizontal CUBE are now sealed on projective flat curves,
with the actual sheaf tensor product and no finiteness hypotheses:

- `B(𝒪(-D), N) = N_{D/S}(N|_D)⁻¹` (`crossB_twistDownUnit`);
- `B(𝒪(D), N) = N_{D/S}(N|_D)` (`crossB_twistUpUnit_eq_normLine`);
- `N_{D/S}` is multiplicative on line bundles (`curveNormLine_tensor`).

Items 1, 2 and 6 of section 3 are therefore closed.

Setting: `R` is a Dedekind domain with fraction field `K`, `X : Scheme.{0}` lies over
`S = Spec R` via `p`, and `λ(L) = Det H⁰(X, L) · (Det H¹(X, L))⁻¹ ∈ Pic R` (`lambdaClass`, the
`R`-linear sheaf cohomology of `L`).

## 1. Modules and endpoints

| Step | Module | Endpoint |
|---|---|---|
| H1 | `DRR/Divisor/SheafLambdaExact.lean` | `sheafLambdaClass_exact_of_surjective`, `sheafLambdaClass_exact` (needs `H²(F₁) = 0`), `sheafLambdaClass_exact_of_H1_subsingleton` (needs only `H¹(F₃) = 0`): the six-term part of the `R`-linear sheaf-cohomology long exact sequence, fed to `modDet_six` |
| H2 (a) | `DRR/Divisor/ClosedUnitEpi.lean` | `closedImmersion_unit_epi`: for a closed immersion `ι : D ⟶ X` and `N` locally isomorphic to `𝒪_X`, the actual unit `N ⟶ ι_* ι^* N` is an epimorphism |
| H2 | `DRR/Divisor/Insertion.lean` | `RelEffCartierDivisor p`; `insertionSequence_shortExact`; `restrictQuot_linearEquiv`; `RelEffCartierDivisor.restrictQuot_H_subsingleton`; `finite_restrict_H0`; **`lambdaClass_insertion`** |
| H3 | `DRR/Divisor/NormLine.lean` | `twistDownUnitIso` (`𝒪(-D)` is the ideal sheaf of `D`); `locallyRankOne_twistDownUnit`; `normLineClass`; **`crossEffect_eq_normLine`** |
| H3 (b) | `DRR/Divisor/NormLineProjective.lean` | `H0_isTorsionFree`, `H0_projective`; **`normLineClass_eq_stClass`** |
| H4 | `DRR/Divisor/TwistTensor.lean` | **`twistDownTensorIso`**: `𝒪(-D) ⊗ N ≅ N(-D)` for a line bundle `N`; `locallyRankOne_twistDown` |
| H5 | `DRR/Divisor/CurveCrossEffect.lean` | `crossB`, `curveNormLine`; **`crossB_twistDownUnit`**: `B(𝒪(-D), N) = N_{D/S}(N|_D)⁻¹` on a projective flat curve, with no finiteness hypothesis |
| H6 (a) | `DRR/Divisor/PositiveTwist.lean` | `twistUpUnit = 𝒪(D)`, `twistUp = N(D)`, `twistUpTensorIso`; `crossB_twistUpUnit` (positive sign in norm form) |
| H6 (b) | `DRR/Divisor/NormMultiplicative.lean` | **`modDet_tensor_mul`**: `Det_R(P ⊗_B Q) · Det_R(B) = Det_R(P) · Det_R(Q)` for invertible modules over a finite `R`-algebra `B`; `normClass_tensor` |
| H6 (c1) | `DRR/Divisor/PullbackChart.lean` | **`pullbackChartIso`**: `f^* chartModule U g ≅ chartModule (f⁻¹ U) (f^♯ g)` for every morphism `f` |
| H6 (c2) | `DRR/Divisor/AffineChartSections.lean` | `chartLoc_isLocalizedModule` (chart sections localize on an affine scheme); **`chartMul_bijective`**; `chartSec_invertible` |
| H6 (c3) | `DRR/Divisor/NormLineTensor.lean` | `normLineClass_eq_normClass`; **`curveNormLine_tensor`**; **`crossB_twistUpUnit_eq_normLine`**; `curveNormLine_unit` |

## 2. Statements

**Divisors.** `RelEffCartierDivisor p` consists of a scheme `D`, a closed immersion `ι : D ⟶ X`,
the conditions `IsFinite (ι ≫ p)` and `Flat (ι ≫ p)`, and `LocallyRankOne (immersionIdealSheaf ι)`.
Then `D` is affine. Write `N(-D) := ker(N ⟶ ι_* ι^* N)` (`twistDown`).

**Insertion sequence (H2).** For `N` with `LocallyRankOne N`, the sequence
`0 ⟶ N(-D) ⟶ N ⟶ ι_* ι^* N ⟶ 0` is short exact. It is the actual kernel sequence of the actual unit
of Mathlib's pullback/pushforward adjunction.
- Surjectivity of the unit is proved locally. It is first proved at `𝒪_X`, where it is
  `𝒪_X ⟶ ι_* 𝒪_D` up to `ι^* 𝒪_X ≅ 𝒪_D`, which is surjective on affine opens.
- The general case is reduced to `𝒪_X` on trivialising opens. This uses the two factorisations of
  the unit of `(ι⁻¹U).ι ≫ ι = ι|_U ≫ U.ι` given by the existing pullback-unit coherence.

**Vanishing (H2).** `H^q(X, ι_* ι^* N) ≃ₗ[R] H^q(D, ι^* N)` in every degree, and both vanish for
`q > 0`: `D` is affine and `ι^* N` is quasi-coherent.

**Class-level insertion (H2).** If `H⁰`, `H¹` of `N` and `N(-D)` are finite, then

`λ(N) = λ(N(-D)) · Det_R H⁰(D, N|_D)` in `Pic R`.

No vanishing of `H²(X, N(-D))` is needed. Finiteness of `H⁰(D, N|_D)` is derived.

**Cross-effect (H3).** If `H⁰`, `H¹` of `N`, `N(-D)`, `𝒪_X`, `𝒪(-D)` are finite, then

`λ(N(-D)) · λ(N)⁻¹ · λ(𝒪(-D))⁻¹ · λ(𝒪_X) = N_{D/S}(N|_D)⁻¹`,

where `N_{D/S}(L) := Det_R H⁰(D, L) · (Det_R H⁰(D, 𝒪_D))⁻¹` (`normLineClass`). This is Deligne's
`⟨𝒪(-D), N⟩ = N_{D/S}(N|_D)⁻¹` at class level.

**The norm line is an actual line (H3 b).**
- For a line bundle `L` on `D`, `H⁰(D, L)` is `R`-torsion-free, by flatness of `D` over `S` and local
  frames, hence finite projective.
- Therefore `N_{D/S}(L) = St(H⁰(D, L)) · St(H⁰(D, 𝒪_D))⁻¹`, the class of the invertible module
  `Hom_R(det_R π_* 𝒪_D, det_R π_* L)`.
- Both conditions on `D` are used: finiteness for finiteness of `H⁰`, flatness for torsion-freeness.

## 3. The positive sign and multiplicativity (H4 to H6)

**Tensor form of the twist (H4).** For a line bundle `N`, multiplication `𝒪(-D) ⊗ N ⟶ N(-D)` is an
isomorphism, with the project's `sheafTensor`. So `N(-D)` is a line bundle. On a projective flat
curve every finiteness hypothesis of H2/H3 is then discharged by `arithmeticCurve_Hq_finite` (H5).

**Norm multiplicativity (H6).** For line bundles `L`, `M` on the curve,

`N_{D/S}((L ⊗ M)|_D) = N_{D/S}(L|_D) · N_{D/S}(M|_D)` in `Pic 𝓞_K`.

The proof has three parts.
- *Pullback of chart bundles (c1).* On a finite affine common cover, `L`, `M` and `L ⊗ M` are the
  chart line bundles of cocycles `g`, `h` and `g h`. Their pullbacks to `D` are the chart line
  bundles of `ι^♯ g`, `ι^♯ h` and `ι^♯ (g h)`. The isomorphism is built from the gluing map
  `chartMap` in both directions and the adjunction; no frame of a pullback is chosen.
- *Affine algebra on `D` (c2).* With `B = Γ(D, 𝒪_D)`, the coordinatewise product
  `Γ(ι^♯ g) ⊗_B Γ(ι^♯ h) ⟶ Γ(ι^♯ (g h))` is bijective, and each `Γ(ι^♯ g)` is an invertible
  `B`-module. Chart sections localize at every `r` whose basic open lies in a chart. The local–global
  principle `bijective_of_isLocalized_span` then applies.
- *Finite norm (b).* For invertible `B`-modules, `Det_R(P ⊗_B Q) · Det_R(B) = Det_R(P) · Det_R(Q)`.
  `Q` is an ideal `J` meeting `R` (Mathlib represents invertible modules over Noetherian rings by
  ideals); `B ⧸ J` is Artinian, so `Pic(B ⧸ J)` is trivial; tensoring `0 ⟶ J ⟶ B ⟶ B ⧸ J ⟶ 0` with
  `P` gives the identity. No flatness of `B` over `R` is needed for this step.

The comparison `Γ(D, (L ⊗ M)|_D) ≅ Γ(D, L|_D) ⊗_B Γ(D, M|_D)` is a canonical isomorphism of
`B`-modules. Only the final identity in `Pic 𝓞_K` is class-level.

**Positive sign.** `B(𝒪(D), N) = N_{D/S}(N(D)|_D) · N_{D/S}(𝒪(D)|_D)⁻¹` (H6 (a)),
`N(D) ≅ 𝒪(D) ⊗ N`, and multiplicativity together give `B(𝒪(D), N) = N_{D/S}(N|_D)`.
`curveNormLine_twistUpUnit_mul_twistDownUnit` checks that the two signs are inverse to each other on
`𝒪(±D)`.

## 4. Not claimed (full CUBE)

1. **General line bundles.** No extension from effective relative Cartier divisors to arbitrary
   line bundles. That needs the global horizontal moving lemma `L ≅ 𝒪(H₁ - H₂)`
   (`docs/MOVING_LEMMA_AUDIT_2026-10-04.md`: true with an elementary proof, but it needs Serre
   vanishing on `X`, which the repository lacks).
2. **Pairing properties.** No biadditivity or symmetry of `B` as a pairing on all line bundles; both
   follow from item 1 together with the results above.
3. **Isomorphisms of lines.** Everything is an equality of classes in `Pic 𝓞_K`, not a canonical
   isomorphism of lines. That is the determinant-coherence work on the SERRE side.
4. **Base change.** No compatibility of `N_{D/S}` with base change `𝓞_K ⟶ 𝓞_L`. It is not needed for
   the class-level CUBE extension.
5. **Ideal norms.** No comparison of `N_{D/S}` with ideal-theoretic norms.

## 5. Next steps

- Serre vanishing on `ℙᴺ_{𝓞_K}` and its transport to `X`.
- Then the global horizontal moving lemma, with an explicit `S₁`-fibre hypothesis.
- Then CUBE-class: biadditivity, symmetry, and identification with the Deligne pairing class.
