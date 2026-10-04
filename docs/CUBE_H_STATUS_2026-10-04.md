# CUBE-H: divisor insertion and the finite-flat norm line (class level)

**Status: machine-checked.** Every endpoint below is audited in
`RequestProject/DRR/Divisor/DivisorAudit.lean` and depends only on `propext`, `Classical.choice` and
`Quot.sound`. No `sorry`, user axiom, `unsafe`, `implemented_by` or `native_decide` occurs. This is
**CUBE-H**, not full CUBE: section 3 lists what is not claimed. No Čech complex is used, and no
file of the S6 round was modified.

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

## 3. Not claimed (full CUBE)

1. **`N(-D) ≅ 𝒪(-D) ⊗ N`** (with the project's `sheafTensor`). So far it is proved only for
   `N = 𝒪_X` (`twistDownUnitIso`). Until then:
   - the cross-effect is computed with `N(-D)` in place of the tensor product;
   - `N(-D)` is not yet shown to be a line bundle for general `N`.
2. **Finiteness hypotheses.** The finiteness of `H⁰`, `H¹` for `N(-D)` and `𝒪(-D)` is assumed as
   instance hypotheses. For a projective flat curve it should follow from global finiteness, once
   `N(-D)` is known to be a line bundle (item 1).
3. **General line bundles.** No extension from effective relative Cartier divisors to arbitrary
   line bundles. That needs a moving lemma: writing `M = 𝒪(D₁ - D₂)` with `Dᵢ` finite flat over `S`.
4. **Pairing properties.** No biadditivity or symmetry of the cross-effect as a pairing.
5. **Isomorphisms.** No statement at the level of isomorphisms of lines. Everything here is an
   equality of classes in `Pic R`, not an isomorphism of lines. Over `𝓞_ℚ` it is therefore empty
   (see the route memo).
6. **Norms.** No multiplicativity `N(L ⊗ L') = N(L) · N(L')`, and no comparison with ideal norms.

## 4. Next steps

- (a) `LocallyRankOne (twistDown ι N)`: restrict the insertion sequence to a trivialising open, using
  exactness of restriction.
- (b) `twistDown ι N ≅ sheafTensor (immersionIdealSheaf ι) N`.
- (c) The moving lemma for relative curves over `Spec 𝓞_K`, then biadditivity.
