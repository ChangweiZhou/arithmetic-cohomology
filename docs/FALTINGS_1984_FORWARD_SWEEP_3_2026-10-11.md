# Faltings 1984 — Forward sweep III: intrinsic Cartier ideals and original residue fields

Branch: `codex/faltings-branch` (same working branch, no merge).

**STATUS: WIP Lean sources, NOT compiler/kernel verified.** No `lean`/`lake`
is available in this execution environment; no GitHub Actions job was run.
The new implementation sources contain no syntactically detected
`sorry`, `admit`, or user-declared `axiom`; that scan is not a
substitute for typechecking, `#print axioms`, or geometric instantiation.
The accepted Faltings import root was not modified.

## New forward work

### A. Actual Cartier IDEALS rather than assumed local equations

`ForwardCartierIdealAtlas.lean` replaces the prior arbitrary local
equation tables by intrinsic ideals `I_p(x) : Ideal(O_{X,x})` attached
to divisor labels on genuine scheme stalks.

The geometric predecessor is explicitly
`hPrincipal : ∀ p x, (I_p(x)).IsPrincipal`. From it the code
CONSTRUCTS an equation using the pinned
`Submodule.IsPrincipal.generator` and derives

```
Ideal.span {f_p(x)} = I_p(x)
(f_p(x),f_q(x)) = I_p(x) ⊔ I_q(x).
```

This proves the actual quotient MODULE LENGTH agrees with the intrinsic
length of `O_{X,x}/(I_p(x)+I_q(x))`. For ANY two equation families
generating the SAME intrinsic ideals, it derives equality of the local
multiplicities, of the source-correct finite
`length*log #κ(x)` kernel, and of the complete formal Arakelov
pairing when the self-adjunction and Green contributions are fixed.
No global intersection isometry, self-intersection, or RR theorem is
an assumption. On integral-domain stalks the equality of principal
ideals also yields an actual invertible UNIT relating the two frames.

Important firewall: an arbitrary projective-flat model is NOT known
to be regular or locally factorial. The remaining geometry must
construct `I_p(x)` from the actual height-one Weil divisor and derive
the local-principality and regular-generator properties. Diagonal
self-intersection is NOT computed via `length O/(f,f)`.

### B. Intrinsic finite/archimedean kernel reaches the reverse branch

`ForwardCartierIdealReverseGlue.lean` defines the source-shaped
kernel without selecting local equations:

```
κ_fin(p,q) =
  selfFinite(p),                  if p=q;
  Σ_x length_{O_{X,x}} O_{X,x}/(I_p(x)+I_q(x)) · log #κ(x),
                                  if p≠q.
κ_total(p,q) = κ_fin(p,q) + archimedean Green contribution.
```

The code proves equality with the previous equation-based kernel
after CONSTRUCTING equations from the ideals.

`originalSurface_forward_reverse_glue_from_Cartier_ideals`
then derives the pairing agreement and symmetry on the actual
height-one Weil-divisor chart using the already written
Noetherian/Artinian producer. The predecessor geometric properness
condition is stated on the ideals, not assumed as finite length:

```
I_p(x)+I_q(x)=O_{X,x}
OR
radical(I_p(x)+I_q(x))=maximalIdeal(O_{X,x})     (p≠q).
```

The first case handles disjoint points; the second handles isolated
intersections of arbitrary multiplicity. The unit/generator
independence is a SEPARATELY proved theorem in the atlas file,
not hidden in the final bridge's hypotheses.

### C. Actual residue-field algebra map from the surface morphism

`ForwardSchemeResidueMap.lean` uses the genuine
`C.f.residueFieldMap x` for `C.f : X -> Spec O_K`:

```
κ(C.f x) -> κ(x).
```

The source proves this field homomorphism is injective and defines the
corresponding `Algebra` instead of assuming one. If the residue field
of a closed surface point is a FINITE SET, a finite spanning-set proof
gives finite dimension over the base residue field. The pinned
`Module.natCard_eq_pow_finrank` then deduces

```
#κ(x) = #κ(C.f x) ^ finrank_{κ(C.f x)} κ(x).
```

The remaining geometric predecessor is proving finiteness of
`κ(x)` for each original finite closed intersection point and
relating the base scheme residue field to `O_K/P` using the existing
`Spec.residueFieldIso`.

## Status and next real geometric gate

The forward chain now reaches:
projective-flat original scheme → actual local rings →
intrinsic locally principal Cartier ideals → constructed equations →
quotient length → correct point-residue weight →
full finite/infinite §2 pairing → reverse height-one Weil chart.

This is not a proof of global Arakelov intersection, Faltings
Theorem 1(iii), RR, Hodge or Noether. Remaining:

1. Construct original height-one Weil divisor IDEAL SHEAVES on regular
   charts, derive their principal regular stalk generators and overlap
   compatibility; connect to the existing geometric
   `DRR.Divisor.RelEffCartierDivisor` where applicable.
2. Produce finite support of proper closed intersections and prove
   isolation geometrically, rather than simply requiring the radical
   alternative.
3. Produce self-adjunction and the *genuine* diagonal Green residue
   metric, then principal invariance under all `K(X)^×`.
4. Bridge the actual original insertion map
   `DRR.Divisor.arithmeticInsertion` to Faltings's determinant metric,
   thereby joining §2 to conditional §3 and §4.

## Narrow verification queue (each <=280 seconds)

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardCartierIdealAtlas.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardCartierIdealAtlasAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardCartierIdealReverseGlue.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardCartierIdealReverseGlueAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardSchemeResidueMap.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardSchemeResidueMapAudit.lean
```

Do not merge these unverified drafts into the umbrella import root.
