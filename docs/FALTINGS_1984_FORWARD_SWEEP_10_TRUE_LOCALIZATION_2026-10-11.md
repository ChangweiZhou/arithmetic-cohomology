# Faltings 1984 — forward sweep X: original fibre projection and exact vertical Cartier affine ideal

Date: 2026-10-11. Working branch: `codex/faltings-branch`.
Scope: forward §1→§2 surface H×V intersection; no duplicate of
main's already imported Kähler/GAGA/conormal or separate
Theorem 1/Bergman and §§7–8 zeta/Poisson work.

**VERIFICATION GATE: WIP Lean source, not compiled or kernel checked.**
This runtime has no Lean/Lake compiler or pinned Mathlib checkout,
and no GitHub Actions jobs were started. The five `#check`/
`#print axioms` files are UNEXECUTED check drivers. Their
mere existence and a no-`sorry` static scan do not certify
formal proof correctness. None of the new modules was added to
the accepted umbrella import.

## Existing actual source geometry reused

`C : ProjectiveFlatRelativeCurve K`, the original
`E : DRR.Divisor.RelEffCartierDivisor C.f`, and a finite
prime `v : HeightOneSpectrum (O_K)`.

Already present on this branch, and NOT duplicated:
- genuine closed immersions `E.ι:E.D→X` and `X_v→X`;
- the original scheme-theoretic fibre
  `W_v=(E.ι≫C.f).fiber(v)`;
- true projective Noetherian surface stalks, actual
  finite horizontal/vertical support and horizontal/vertical
  immersion-stalk kernel ideals;
- source-specific affine model
  `W_v ≅ Spec(B⊗[O_K]κ(v))`, `B=Γ(E.D,⊤)`;
- `B` finite over `O_K`; tensor fibre, its local rings and
  surface residue fields finite;
- pinned `Algebra.TensorProduct.quotIdealMapEquivTensorQuot`
  and `IsLocalization.ker_map`.

## 1. True fibre-Spec projection commutes on the original scheme

`ForwardOriginalFibreProjectionStalk.lean` checks the
CANONICAL existing iso (not a new arbitrary affine model)
against the projection to `E.D`:

```
α.hom ≫ Spec.map (b ↦ b ⊗ 1)
    = W_v.fiberι ≫ E.D.isoSpec.hom.
```

The proof is the underlying `pullback.map`,
`pullback.lift_fst`, `pullback.congrHom` and pinned
`pullbackSpecIso_hom_fst` comparison. Applying the
true `Scheme.Hom.stalkMap` obtains the compatible
stalk-map square. This is the exact functoriality needed
to compare the LOCALIZED affine tensor inclusion
and the ORIGINAL horizontal-fibre immersion.

## 2. Original fibre immersion has the pulled-back vertical ideal SHEAF

`ForwardActualVerticalIdealAffine.lean` combines
the PREVIOUS sheaf base-change identity

```
ker(E ×_X X_v → E) = (ker(X_v→X)).comap(E.ι)
```

with the previously constructed `pullbackRightPullbackFstIso`
to derive the same equality for the actual fibre:

```
ker(W_v → E) = (ker(X_v → X)).comap(E.ι).
```

Since E is genuinely affine, Mathlib's
`Scheme.Hom.ker_apply` gives the exact ideal of
the TRUE affine ring restriction `Γ(E)→Γ(W_v)`.
No stalk-level kernel equality is assumed or claimed.

## 3. Actual global restriction map = original tensor inclusion

`ForwardOriginalFibreGlobalTensorMap.lean` applies
global sections and the original `Scheme.ΓSpecIso`
naturality to the projection square, yielding

```
Γ(W_v,⊤) ≅ B ⊗[O_K] κ(v),
B=Γ(E.D,⊤),
```

and proving that under that isomorphism
the genuine original `Γ(E)→Γ(W_v)` map IS
`b ↦ b⊗1`. The resulting equality of global
kernels follows from the proved invertibility of
the target coordinate-map comparison, not from
an extra hKernel hypothesis.

## 4. Base evaluation has precisely the prime v as kernel

`ForwardOriginalBaseResidueKernel.lean` uses
`Scheme.Spec.algebraMap_residueFieldIso_inv`
to prove that the ACTUAL base map
`g_v:O_K→κ_Spec(O_K)(v)` is the original
ideal-residue map followed by the Spec residue iso.
Hence

```
ker(g_v)=v,     g_v surjective.
```

It also constructs the canonical quotient equivalence.
This is a BASE-place statement, not a false assertion
that the surface point has residue degree one.

## 5. Full actual affine Cartier vertical ideal = v B

`ForwardOriginalVerticalAffineIdeal.lean` upgrades the
bare ring equivalence `O_K/v≃κ(v)` to an
`O_K`-ALGEBRA equivalence respecting g_v, then
uses pinned `Algebra.TensorProduct.congr` to
transport the ORIGINAL `B/(vB)≃B⊗(O_K/v)`
kernel theorem to `B⊗κ(v)`.

Combined with the ACTUAL global restriction
in section 3 and the TRUE ideal-sheaf comparison
in section 2, this yields the source-shaped identity

```
ker(Γ(E.D,⊤) → Γ(W_v,⊤)) = v · Γ(E.D,⊤)

((ker(X_v→X)).comap E.ι).ideal(⊤)
    = v · Γ(E.D,⊤).
```

It is an equality of actual affine ideal sheaves,
not an assumed local intersection length, metric
isometry, or full source RR theorem.

## 6. Precisely remaining original LOCAL gate

The prior source already proves, for any finite fibre point z,
the ONE-SIDED inclusion

```
image(I_v(x_z) → O_(E,e_z))
  ⊆ ker(O_(E,e_z) → O_(W_v,z)).
```

The NEW global affine comparison gives the ideal in
`Γ(E)`, and the earlier pinned
`IsLocalization.ker_map` proves that localizing the
affine tensor map takes its kernel to the localized ideal.

To prove the REVERSE inclusion, and thereby the EXACT
`originalHorizontalVertical_kernelBaseChangeCondition`,
the next focused theorem must identify:

1. the stalk of the true fibre projection
   `W_v→E.D` with the localized `B→B⊗κ(v)`
   under `Scheme.localRingHom_comp_stalkIso`;
2. the image of the ORIGINAL surface-fibre ideal
   `I_v(x_z)=ker(O_(X,x_z)→O_(X_v,x'_z))`
   in `O_(E,e_z)` with the localization of
   the just-proved global ideal `v B`.
   This uses actual ideal-sheaf `comap` and affine
   restriction; it is NOT an extra numerical
   intersection-pairing premise.

After this exact local identification, the already
written `ForwardVerticalFibreStalkArtinian`
can derive the actual H×V finite local quotient
length without hKernel; residue finiteness was
already derived in forward sweep IX.

General height-one Weil→Cartier comparison including
vertical irreducible components with multiplicities,
the diagonal Green/adjunction normalization and the
source's principal-divisor product formula remain
independent §2 obligations. No unconditional §3
determinant insertion isometry, §4 RR, §5 Hodge,
or §6 Noether claim has been established here.

## 7. Narrow verification queue (unexecuted, each <=280s)

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreProjectionStalk.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardActualVerticalIdealAffine.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreGlobalTensorMap.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalBaseResidueKernel.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalVerticalAffineIdeal.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreProjectionStalkAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardActualVerticalIdealAffineAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreGlobalTensorMapAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalBaseResidueKernelAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalVerticalAffineIdealAudit.lean
```

Do not run a broad root build or claim kernel verification
from source review alone.
