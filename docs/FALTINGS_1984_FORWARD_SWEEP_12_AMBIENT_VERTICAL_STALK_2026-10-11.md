# Faltings 1984 — forward sweep XII: original ambient vertical prime and H×V stalk closure

Date: October 11, 2026. Branch: `codex/faltings-forward-ambient-prime-stalk-20261011`, created from Faltings upstream `3a5e076362973c22f2c41097ca33964f65a6a639`.

**IMPORTANT STATUS: all declarations below are Lean SOURCE DRAFTS, not compiled or kernel-certified.**
No Lean/Lake toolchain is installed in the agent's execution container, and external GitHub clones are not available. No GitHub Actions jobs were triggered, no accepted root imports added, and no changes were made to upstream `codex/faltings-branch` or `main`. Focused `#check` and `#print axioms` are committed as an audit driver but were NOT executed. The user should not regard the claimed Lean proof term as kernel-accepted before this verification succeeds.

## Synchronization / avoid duplication

The original Faltings branch had already established:
- original finite-flat DRR horizontal Cartier immersion `E.ι:E.D→X`, and genuine fibre `W_v = (E.ι ≫ C.f).fiber(v)`;
- vertical surface immersion `X_v→X` and its actual local ideal `I_v(x)`;
- finite points, true surface residue fields, and original finite-fibre local Artinianity;
- original global affine vertical ideal `ker(Γ(E)→Γ(W_v)) = v Γ(E)`;
- `ForwardAffineClosedImmersionStalkKernel`: localization of that original global ideal identifies `ker(O_E,e→O_W,z)`;
- `ForwardVerticalStalkKernelFinalCriterion`: exact `hKernel` iff the image of the ORIGINAL surface vertical ideal equals that localized ideal.

The parallel `codex/faltings-forward-fibre-degree-20261011` branch has a separate fibre-local arithmetic mass producer. We did not reimplement its Artinian decomposition, local-degree sum, or logarithmic weights.

## A. Original surface `v\mathcal O_{X,x} ⊆ I_v(x)`

File: `RequestProject/Faltings/Calculus/ForwardAmbientVerticalPrimeStalk.lean`.

The actual pullback square is

```
X_v = X ×_(Spec O_K) Spec κ(v)  ---> Spec κ(v)
 |                                      |
 v                                      v
 X  --------------------------------> Spec O_K.
```

The original base evaluation `O_K→κ(v)` kills exactly `v`, from the already available `originalFinitePrime_baseResidueRingHom_ker`. Using `Scheme.ΓSpecIso_inv_naturality` and the above original pullback, the new `originalVerticalFibre_basePrime_zero_global` establishes that any `r∈v` acts as zero on `Γ(X_v,⊤)`, *without requiring X to be affine*.

Using the pinned `Scheme.Hom.germ_stalkMap_apply`, `originalVerticalFibre_basePrime_zero_stalk` transports that true vanishing to the original map of local rings at any `w∈X_v`. Then `Ideal.map_le_iff_le_comap` gives

```
v · O_(X,x) ⊆ ker(O_(X,x) -> O_(X_v,w)).
```

The last two declarations instantiate the actual horizontal/vertical point `z∈W_v` and carry this inclusion through `E.ι.stalkMap`.

This is a one-sided source theorem; no hKernel or numerical intersection multiplicity is passed as a parameter.

## B. Naturality of the original base scalar in the E stalk

File: `RequestProject/Faltings/Calculus/ForwardAmbientVerticalPrimeHorizontal.lean`.

The two actual structural paths

```
O_K -> Γ(X) -> O_(X,x) -> O_(E,e)
O_K -> Γ(E.D) ---------> O_(E,e)
```

are shown equal using the actual `E.ι`, `C.f` and `Scheme.Hom.germ_stalkMap_apply`. The resulting `originalHorizontalVertical_basePrimeGerm_le_verticalImage` gives

```
(v Γ(E)) O_(E,e) ⊆ image(I_v(X,x) -> O_(E,e)),
```

where the left side is expressly the *image* under the canonical global-section germ; no arbitrary action of `O_K` is inserted.

## C. Candidate unconditional original H×V kernel closure

File: `RequestProject/Faltings/Calculus/ForwardAmbientVerticalKernelClosure.lean`.

The new `originalHorizontalVertical_fibreKernel_localized_withGerm` reconstructs the original **canonical** affine-stalk equivalence supplied by pinned Mathlib `IsAffineOpen.arrowStalkMapIso`, rather than taking an arbitrary ring equivalence as a premise. It strengthens the existing upstream localized kernel computation by recording the natural germ compatibility

```
α : O_(E,e) ≃ (Γ(E))_p;
α(germ(b)) = localization(b).
```

The intended argument is:
1. upstream localized fibre kernel: `α(ker(O_E→O_W)) = (vΓ(E))_p`;
2. new ambient vertical inclusion and scalar naturality:
   `(vΓ(E))_p ⊆ α(image(I_v(X,x)→O_(E,e)))`;
3. upstream one-sided inclusion:
   `image(I_v(X,x)→O_(E,e)) ⊆ ker(O_E→O_W)`;
4. transport through the ring equivalence to obtain equality.

The candidate endpoint declarations are
`originalHorizontalVertical_kernelBaseChange_proved`,
`originalHorizontalVertical_localLength_finite_unconditional`, and
`originalHorizontalVertical_finiteContribution_unconditional`.
The final expression reuses the *existing source-shaped* contribution and true surface-residue-finiteness producer; no numeric intersection length, Green metric, or final RR identity is an assumption.

**CAVEAT:** The `change` step identifying the source arrow-isomorphism with `IsLocalization.algEquiv`, and the transported `▸` original vertical ideal, are especially sensitive to elaboration/definitional equality. These MUST be checked in Lean; this note does not assert they compile.

## Focused verification queue (not executed)

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardAmbientVerticalPrimeStalk.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardAmbientVerticalPrimeHorizontal.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardAmbientVerticalKernelClosure.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardAmbientVerticalKernelClosureAudit.lean
```

Pinned Lean 4.28.0; Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
Repair *only concrete compiler errors* in these small modules. Inspect the `#print axioms` output after each success. Do not promote the source candidate into the accepted umbrella until the complete narrow chain passes.

## Remaining forward route if and only if verified

1. Integrate the verified original H×V stalk kernel into the original §2 finite local intersection length and remove the conditional hKernel interface.
2. Compare the actual original surface quotient length with the Artinian local factor lengths of `Γ(W_v)`, including the proper `[κ(x):κ(v)]` weights. The separate finite-fibre arithmetic mass branch has made the opposite endpoint explicit.
3. Extend beyond the entire special fibre to *individual* vertical irreducible components and multiplicities; establish the needed regular-surface Weil–Cartier bridge.
4. Continue to principal divisor invariance, diagonal adjunction/Green normalization, source determinant insertion, and ultimately Faltings RR/Hodge/Noether. None of those endpoints is being declared established here.
