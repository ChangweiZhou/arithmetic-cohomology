# Faltings 1984 — Forward Sweep XV: genuine vertical Weil multiplicities

**Date:** 2026-10-11  
**Isolated branch:** `codex/faltings-forward-vertical-components-20261011`  
**Base:** `codex/faltings-forward-surface-local-transport-20261011` at `7a5cb6287951de58eb69ffe0a559e78034a1d5a6`  
**Upstream:** `codex/faltings-branch` at `3a5e076362973c22f2c41097ca33964f65a6a639`

**Status:** source-level Lean proof candidates; compilation deliberately skipped as instructed. The repo does not contain a checked Lean kernel receipt for the new modules. No GitHub Actions, umbrella-import changes, updates to `main`, or mutations of the upstream and other agents' branches were made. Do not count these modules as verified Lean proofs.

## Existing source geometry reused

- `C : ProjectiveFlatRelativeCurve K`, an ACTUAL projective-flat relative arithmetic curve, with true morphism `C.f : X -> Spec(O_K)`.
- `E : DRR.Divisor.RelEffCartierDivisor C.f`, with actual closed immersion `E.ι`, and a **finite-flat** structural morphism `E.ι ≫ C.f`.
- The true special fibre `W_v=(E.ι≫C.f).fiber(v)`, with finite original points, finite original surface residue fields and original local ideal kernels `I_E,I_v`.
- Earlier original H×whole-special-fibre arithmetic contribution, defined using actual `O_(X,x)/(I_E+I_v)` lengths and `log #κ(x)`, not an artificial divisor-pairing value.
- Faltings `FiniteCartierIntersectionAdditivity.lean`: the original source exact sequence
  `0 → A/(e,t) --×g→ A/(e,tg) → A/(e,g) → 0`
  conditional on the mathematically necessary nonzerodivisor condition; gives exact ℕ∞ length additivity.
- Forward Sweep XIV's candidate comparison
  `source H×X_v finite contribution = log #Γ(W_v)`, conditional on the precise genuine scheme-stalk `hKernel`. Neither Sweep XIV nor the earlier hKernel candidate has passed pinned Lean compilation.

## A. Arithmetic component equation, no assumed intersection additivity

`ForwardVerticalComponentCartierLength.lean` builds:

- `finiteCartierIntersectionLength_one_right`
- `finiteCartierIntersectionLength_prod_right`
- `finiteCartierIntersectionLength_pow_right`
- `finiteCartier_isRegular_of_prod_factor`
- `finiteCartierIntersectionLength_verticalComponentSum`

Main local formula, as an equality in **ℕ∞**:

```
π = u * ∏_(i∈s) t_i ^ m_i
IsRegular (π mod (e))
  -->
length_A(A/(e,π)) =
    ∑_(i∈s) (m_i : ℕ∞) * length_A(A/(e,t_i)).
```

**No assumption of factor-by-factor regularity:** if the whole product is regular in `A/(e)`, every factor with positive multiplicity is regular there. Thus the exact sequence can be iterated safely. No use of `toNat(⊤)=0` in this algebraic identity.

## B. The original finite-flat horizontal divisor supplies regularity

`ForwardOriginalHorizontalFlatRegularity.lean` proves:

- `flatAlgebra_regular_scalar`: a regular base scalar acts regularly on a flat algebra;
- `originalHorizontal_flatBaseStalk_regular`: pinned `Flat.stalkMap` on the actual `E.ι≫C.f`, using **E.flat from the original DRR source**, yields regularity of an original base-stalk uniformizer in `O_(E,e)`;
- `originalHorizontal_stalkQuotientEquiv`: actual closed-immersion stalk quotient `O_(X,x)/(e)≃O_(E,e)`, once the true Cartier ideal is shown to equal `(e)`;
- `originalHorizontal_baseUniformizer_regular_modCartier`: the vertical fibre equation π is regular modulo the horizontal equation e from its ACTUAL base action.

`ForwardOriginalVerticalComponentLocalLength.lean` instantiates the preceding local length formula on the ORIGINAL arithmetic surface, with `I_E` and `I_v` equal to the true immersion-stalk kernels. The remaining inputs (local generators and vertical factorization) are precisely surface Cartier/Weil geometry, NOT assumed numerical intersection values.

## C. Producing the local factors and their vertical Weil support

`ForwardVerticalPrimeUFDFactorization.lean` uses pinned Mathlib `WfDvdMonoid.exists_factors` when the actual stalk is an integral UFD and π≠0 to PRODUCE an irreducible `Multiset A` and equality of genuine intersection lengths; factor multiplicity is the number of occurrences.

`ForwardOriginalVerticalUFDFactorSum.lean` specializes to the original projective surface point and genuine DRR divisor.

`ForwardOriginalVerticalHeightOneFactors.lean` uses Krull's principal ideal theorem and the ACTUAL original Noetherian surface stalk (from `projectiveCurve_stalk_noetherian`) to prove that irreducible t generates a height-one prime ideal `(t)`.

`ForwardOriginalVerticalHeightOneDecomposition.lean` combines UFD factorization and the height-one result to produce actual height-one ideal factors giving the original whole-fibre local intersection length.

`ForwardOriginalVerticalWeilPrimeSupport.lean` proves additionally **t divides π** for each produced irreducible t, hence **`(π)⊆(t)`**, so every height-one factor lies in the support of the ORIGINAL vertical fibre, not merely somewhere on the surface.

None of these claims promotes an arbitrary projective-flat scheme to a regular or factorial surface. The truthful local `IsDomain` and `UniqueFactorizationMonoid` hypotheses remain visible. Mathlib's pinned library does not currently supply regular-local-UFD automatically.

## D. Correct finite natural multiplicities and original arithmetic weights

`ForwardVerticalComponentFiniteMultiplicity.lean` derives:

```
if whole_fibre_length != ⊤:
  whole_fibre_length.toNat =
     ∑_(i∈s) m_i * (component_length_i).toNat.
```

In particular every positive-multiplicity component has finite local length. The finiteness of the whole intersection follows from the *previous genuine finite-flat fibre stalk* under its original geometric `hKernel`.

`ForwardOriginalVerticalComponentWeightedMass.lean` commutes the two genuine finite sums and gets, for a globally indexed finite set of candidate vertical component labels with chart equations at each original meeting z,

```
H ⋅ X_v (finite) =
  Σ_i m_i · [
     Σ_(z∈W_v) length_(O_(X,xz)) O_(X,xz)/(e_z,t_(i,z))
                    · log #κ(x_z)
  ].
```

This is proved by the local exact-sequence identity and finite-sum algebra, NOT by assuming a bilinear arithmetic intersection pairing.

`ForwardOriginalVerticalComponentArithmeticDegree.lean` joins this result with Sweep XIV's separately derived original-fibre log-cardinality identity to obtain the source-shaped candidate

```
Σ_i m_i Σ_(z∈W_v)
      length_(O_(X,xz)) O_(X,xz)/(e_z,t_(i,z)) · log #κ(x_z)
 = log #Γ(W_v,O_Wv),
```

with `hKernel` and the original true Cartier charts/factorization as **geometric** premises; no numerical pairing conclusion is an assumption.

## E. The multiplicities are canonical only modulo ASSOCIATES

`ForwardVerticalWeilMultiplicityCanonical.lean` makes the necessary local Weil normalization explicit:

- `originalVerticalWeilLocalPrimeClasses`: map canonical UFD factors to the multiset of `Associates A` classes;
- `originalVerticalWeilLocalPrimeClasses_associated`: changing the vertical uniformizer by a UNIT leaves that multiset unchanged;
- `originalVerticalWeil_irreducibleFactorClasses_unique`: any two irreducible factorizations of associated uniformizers yield the SAME multiset of factor associate classes (including multiplicities), by pinned `UniqueFactorizationMonoid.factors_unique`;
- `originalVerticalWeil_localCartierLength_associated`: original Cartier quotient intersection length of a factor is independent of which unit multiple represents its local prime.

Thus the **local** Weil coefficients are canonical as associated prime factor classes. This is a new mathematical bridge beyond a mere arbitrary list of local equations.

## Precise geometric critical path after Sweep XV

1. Produce **local Cartier generators** of the original true immersion stalk ideals `I_E` and `I_v`. `RelEffCartierDivisor.cartier` is an invertible ideal sheaf, and a nonzero finite base prime becomes principal in its Dedekind local ring. Formalize the germ/principal ideal comparison, and the original compatibility of `π` with the base local uniformizer. Avoid inserting these as numerical assumptions.
2. Establish the appropriate **regular integral original arithmetic surface** context as a genuine hypothesis, and derive `IsDomain` and local UFD where mathematically warranted. Projective-flat relative curve data *alone* is not sufficient; this is a real additional model-geometry condition, not a Mathlib elaboration trick.
3. Identify each produced **height-one stalk prime ideal** `(t)` with the actual local germ of a unique codimension-one SCHEME point of the original vertical fibre, and prove the local UFD multiplicities glue to a constant coefficient of that global vertical Weil component.
4. Reindex the actual component-weighted intersection by those global Weil primes and thereby upgrade the local formula to a genuine global Cartier–Weil component pairing. The local number-field residue weights `log #κ(x)` and nonreduced multiplicities must be preserved.
5. Verify the separate actual ambient-sheaf `hKernel` candidate from Sweep XII, then promote the source H×X_v log-cardinality equality, eliminating that conditional field.
6. Extend principal-divisor vanishing from the already source-proved *base* product formula to the ORIGINAL arithmetic surface pairing, with archimedean Green normalization. Only then advance Faltings RR/adjunction, determinant insertion, Hodge and Noether.

This sweep does NOT claim that the full Faltings paper, its Weil–Cartier theory, principal-product vanishing, or metric normalization has been proved in Lean. User requested mathematical iteration without compiler builds, so no compilation or Actions jobs were attempted.
