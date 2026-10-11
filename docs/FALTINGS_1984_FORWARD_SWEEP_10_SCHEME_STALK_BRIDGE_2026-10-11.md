# Faltings 1984 forward §2 — scheme-stalk bridge and original fibre projection

Date: October 11, 2026.
Branch: `codex/faltings-forward-scheme-stalk-20261011`.
Forked from Faltings working branch at `c36993db892e3acdbea1542234f3f8b3f00795a5`.
Scope: close the *geometric transport* gap in the horizontal/vertical finite local intersection, without overlapping the concurrent forward tensor-kernel development.

**Status: committed Lean source drafts; not compiler- or kernel-verified.**
There is no Lean/Lake toolchain in the active agent runtime. No GitHub Actions jobs were started. No blanket imports were changed. The two audit files must be executed by a compatible Lean 4.28 toolchain before these declarations can be considered formal proofs. The absence of a `sorry` is NOT a verification result.

## Existing work reused, not reproved

1. `ForwardOriginalHorizontalAffineFinite`: the *actual* DRR horizontal relative effective Cartier divisor `E.D` is affine, with `B=Γ(E.D,⊤)` finite over `O_K`.
2. `ForwardOriginalFinitePlaceResidueEquiv`: the original finite base point has `κ(v) ≃ O_K/v` and finite cardinality.
3. `ForwardOriginalFibreAffinePresentation`: the actual geometric fibre `W_v=(E.D→Spec O_K).fiber(v)` has canonical scheme iso `W_v ≅ Spec(B⊗_{O_K}κ(v))`.
4. Parallel commit `8588dff9685f08e6065c98a87639559c7921b2d2`: `originalSurjectiveAffine_localizedKernel` and the quotient-tensor specialization already derive

   `ker(B_p → T_q) = (ker(B→T))·B_p`

   for a surjective affine ring map and `p=f⁻¹(q)`. We do not duplicate this theorem.
5. `ForwardVerticalFibreStalkArtinian`: already constructs a conditional true local quotient, dependent on the exact geometric `originalHorizontalVertical_kernelBaseChangeCondition`.

## This iteration: two focused steps

### A. Affine localized kernel to *actual scheme stalks*

File: `RequestProject/Faltings/Calculus/ForwardSpecStalkKernelBridge.lean`.

- `originalSurjectiveAffine_specStalkKernel`: uses pinned `Scheme.localRingHom_comp_stalkIso` (in `Mathlib/AlgebraicGeometry/AffineScheme.lean`) to transport the known localized kernel equality to the canonical structure-sheaf stalks of `Spec(B)` and `Spec(T)`. The source-stalk ideal is an *inverse image* under `Spec.stalkIso.hom.hom`, not an unsupported direct equality between different ring types.
- `originalAffineVerticalTensor_specStalkKernel`: specializes to the quotient-tensor map `B→B⊗_R(R/I)`, using the existing *derived* surjectivity and exact kernel identity; the theorem statement does not accept `hKernel`.

### B. Natural projection of the original geometric fibre

File: `RequestProject/Faltings/Calculus/ForwardOriginalFibreProjection.lean`.

- `originalHorizontal_fibreAffinePullbackIso_firstProjection`: asserts the first-projection square for the original fibre compared to its affine presentation.
- `originalHorizontal_fibreTensorSpecIso_firstProjection`: asserts the commuting scheme diagram

```
W_v  --------- canonical iso -------->  Spec(B tensor_R kappa(v))
 |                                           |
 | genuine W_v -> E.D                       | Spec(includeLeft)
 v                                           v
E.D  --------- E.D.isoSpec -------->      Spec(B)
```

  Here `R=O_K` and `B=Γ(E.D,⊤)`; no synthetic horizontal divisor or chosen auxiliary fibre is introduced.

This avoids a common logical error: a bare scheme iso `W_v ≅ Spec(T)` does not prove that the *particular* immersion `W_v→E.D` agrees with `Spec(B→T)`.

## Still-open gate before unconditional H×V

The two categories of equations must be combined at the **same original point** `z∈W_v`.

1. For `q` the point obtained from `z` by `originalHorizontal_fibreTensorSpecIso`, use `Scheme.Hom.stalkMap_comp` and the stalk maps of both scheme isomorphisms to identify the true morphism

   `(W_v→E.D).stalkMap(z)`

   with the affine `Spec(includeLeft).stalkMap(q)`.

2. The quotient tensor theorem presently uses `B⊗_R(R/v)`, while the *actual geometric fibre* uses `B⊗_R κ(v)`. Transfer the algebra, map and localized ideal compatibly using the existing canonical `κ(v)≃R/v`. A ring equivalence without compatibility with `B` is insufficient.
3. On the ORIGINAL surface, identify the map of the genuine vertical fibre ideal sheaf into `O_(E,e)` with the image of the base prime `v` under the original `O_K→O_(E,e)`. Reuse the established global IdealSheafData.comap equality; do not introduce a numerical intersection premise.

Only after all three steps can one prove, without a hypothesis,

`ker(O_(E,e)→O_(W_v,z)) = (I_v at X,x)·O_(E,e)`

and eliminate `originalHorizontalVertical_kernelBaseChangeCondition` from the existing finite local intersection producer.

**Beyond this H×V gate**: genuine vertical component multiplicities, arbitrary Weil-to-Cartier passage under regularity, principal divisor invariance, and the separate diagonal/metric and analytic insertions remain open. Nothing here proves full Faltings RR/Noether.

## Verification queue — not executed

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardSpecStalkKernelBridge.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardSpecStalkKernelBridgeAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreProjection.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreProjectionAudit.lean
```

Pinned mathlib revision: `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Do not import these modules into the umbrella until the focused checks succeed. Source-level tactics should be repaired *in place* if Lean exposes elaboration errors; avoid root rebuilds and avoid inventing replacement infrastructure.
