# Faltings 1984 — forward sweep XI: actual E_v→E stalk kernel

Date: 2026-10-11. Branch: `codex/faltings-branch`. No merge
to `main`, no full umbrella build and no GitHub Actions runs.

## Branch reuse rescan

Both `main` and Faltings branch were freshly inspected. Main
continues to have the analytic/Kähler/GAGA sources already imported
selectively into the Faltings branch. The other Faltings agents'
Theorem 1/Bergman and §§7–8 Poisson work is independent of this
finite §2 local intersection step; none was duplicated.

Existing source milestones, reused:
1. DRR's actual relative effective Cartier closed immersion
   `E.ι : E.D → X`, with E finite flat over Spec O_K;
2. original vertical prime-fibre closed immersion `X_v→X`;
3. original scheme fibre `W=E_v→E.D` and its affine
   coordinate model from `E.D.isoSpec` and `pullbackSpecIso`;
4. exact original **global** Cartier kernel
   `ker(Γ(E.D,⊤)→Γ(E_v,⊤)) = v·Γ(E.D,⊤)`;
5. source-specific finite meeting point support, Artinian
   fibre local rings and finite surface residue fields;
6. Mathlib's `IsLocalization.ker_map` and previous forward
   `originalSurjectiveAffine_localizedKernel`.

## New actual local geometric step

`ForwardAffineClosedImmersionStalkKernel.lean` reuses the
pinned Mathlib `IsAffineOpen.arrowStalkMapIso`, which
identifies the REAL scheme map on local rings of an affine
closed immersion with the corresponding localized
`Scheme.Hom.appTop` ring homomorphism.

The generic `ringHom_ker_map_of_equiv_square` proves
transport of ring-hom kernels through a commuting square
of two actual ring equivalences. Then, on the ORIGINAL
`j:E_v→E` and at each TRUE meeting point z, the module
constructs a canonical prime p of `B=Γ(E.D,⊤)` and the
actual affine-stalk ring equivalence
`α:O_(E,jz) ≃+* B_p`, with

```
   map_α ker(O_(E,jz) → O_(E_v,z))
     = (ker(B→Γ(E_v))) B_p
     = (v B) B_p.
```

The ring equivalence is PRODUCED from `j` and z using
the pinned scheme affine-stalk arrow iso, not supplied
as an auxiliary local chart or numeric intersection
hypothesis. The full result holds for a possibly
nonreduced bad special fibre: regularity, reducedness,
transversality or residue degree one are NOT needed.

## Exact surviving ambient-surface Cartier comparison

`ForwardVerticalStalkKernelFinalCriterion.lean` proves
that equality of two ideals in an actual local ring is
equivalent to equality after transport through the
already constructed ring equivalence. It gives the
precise equivalence of:

```
hKernel:
  ker(O_(E,e)→O_(E_v,z))
     = image(I_v(x)→O_(E,e))
```

and the *only remaining* geometric equality

```
map_α(image(I_v(x)→O_(E,e))) = (v B) B_p.
```

This criterion does NOT assert that the second equality
is already established. It isolates the final
compatibility of the vertical fibre ideal sheaf from X
with its image on E under localizing the true affine
Cartier pullback. The needed API is
`Scheme.IdealSheafData.comap` and
`IsAffineOpen.isLocalization_stalk`, rather than
another numerical pairing or RR theorem.

With that last input proved, the already written
`originalHorizontalVertical_localLength_finite_of_fibreKernel`
and `originalHorizontalVertical_finiteContribution_of_onlyFibreKernel`
will supply the finite original H×V arithmetic intersection,
with no separate length/dimension/residue-cardinality assumption.

Vertical irreducible components with multiplicity,
arbitrary Weil-to-Cartier comparison on the regular
surface, self-adjunction / diagonal Green normalization
and principal-divisor invariance remain separate §2
critical-path obligations.

## Honest verification status

**WIP source only**: no `lean` or `lake` executable exists
in the current runtime and the repository cannot be cloned
over the runtime network. The implementation files were
inspected statically but NOT compiler elaborated or
kernel axiom-checked. In particular `#print axioms`
statements in the two new audit drivers remain UNEXECUTED.

No `sorry`, `admit`, or custom `axiom` is present in
the new source declarations, but this is NOT sufficient
to claim Lean verification or new unconditional Faltings
§3/§4/§5/§6 results.

Focused verification, each <=280 seconds:

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardAffineClosedImmersionStalkKernel.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardAffineClosedImmersionStalkKernelAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalStalkKernelFinalCriterion.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalStalkKernelFinalCriterionAudit.lean
```
