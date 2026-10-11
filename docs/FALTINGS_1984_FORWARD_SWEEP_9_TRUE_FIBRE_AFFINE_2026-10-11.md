# Faltings 1984 — Forward sweep IX: actual finite Cartier fibre, residue fields, and localized kernel

Date: 2026-10-11. Working branch: `codex/faltings-branch`.
Scope: forward §1 → §2 arithmetic-surface geometry, not duplicate
Theorem 1 analytic/Bergman or §§7–8 Poisson/zeta work.

**VERIFICATION STATUS: WIP Lean SOURCES, not compiled or kernel checked.**
No `lean` / `lake` executable is available in this runtime; no GitHub
Actions jobs were launched (the Actions minutes budget had been exhausted).
The source-committed `#check` and `#print axioms` drivers are a
verification QUEUE, not successful receipts. An absence of syntactically
detected `sorry` / `admit` / `axiom` declarations is insufficient to
claim successful elaboration, kernel checking, or a proved Faltings theorem.
Do not add these WIP files to the umbrella import until focused builds pass.

## Main and concurrent work reuse

Initial scan: `main` remained at `bfffb76655daef8c6facff1809e00f7b209`.
The preexisting selective 187-file import from main had already brought
the genuine Archimedean Kähler, conormal, determinant and GAGA geometry
into the Faltings branch. Parallel agents are advancing the analytic
insertion/Bergman and Z07/Poisson sides. This sweep does **not** rebuild
their machinery or create a second divisor category.

Reused actual project-specific and pinned Mathlib inputs:
- `DRR.Divisor.RelEffCartierDivisor C.f` with its `E.isAffine`
  and `IsFinite (E.ι ≫ C.f)` instances;
- `IsFinite.finite_app`, `Scheme.ΓSpecIso`,
  `Scheme.isoSpec_hom_naturality`, `pullback.map_isIso`,
  `pullbackSpecIso`, `Spec.stalkIso` and
  `Scheme.Spec.residueFieldIso`;
- `Ideal.bijective_algebraMap_quotient_residueField` for the actual
  maximal ideal at a finite number-field place;
- `Algebra.TensorProduct.quotIdealMapEquivTensorQuot`,
  `IsLocalization.ker_map` and the genuine
  surjective-quotient localization theorem;
- DRR's already constructed finite arithmetic algebra geometry
  and the earlier forward H×V quotient comparison.

## 1. Construct the true finite original horizontal coordinate algebra

`ForwardOriginalHorizontalAffineFinite.lean` takes
`C : ProjectiveFlatRelativeCurve K` and the *existing*
`E : DRR.Divisor.RelEffCartierDivisor C.f`. The original coordinate
algebra is no longer supplied independently:

```
B := Γ(E.D, ⊤)
O_K --ΓSpecIso.inv--> Γ(Spec O_K,⊤) --(E.ι ≫ C.f).appTop--> B.
```

`originalHorizontalGlobalBaseRingHom_finite` derives finiteness
of this ring homomorphism from the original finite **scheme**
morphism's `finite_app` and the invertible ΓSpec map.
It produces `Module.Finite O_K B`, the actual
`E.D.isoSpec`, and original scheme naturality. Therefore the
previously established tensor kernel/finiteness facts are now
applied to the **original** `B`, rather than an arbitrary
finite O_K algebra.

## 2. Construct the actual finite-place residue field identification

`ForwardOriginalFinitePlaceResidueEquiv.lean` proves the
ring equivalences

```
κ_Spec(O_K)(v) ≃+* v.ResidueField ≃+* O_K/v
```

for `v:HeightOneSpectrum (O_K)`.
The second equivalence is the actual quotient residue
map, bijective because v is maximal. In particular the base
scheme residue field is a FINITE SET and its natural
cardinality exactly agrees with `#(O_K/v)`.
This replaces any numeric `hCard` assumption and does not
silently set residue-extension degree to one at SURFACE points.

## 3. Genuine geometric finite-fibre Spec presentation

`ForwardOriginalFibreAffinePresentation.lean` constructs
the actual scheme residue algebra map `O_K→κ(v)` via
`Scheme.Γevaluation` and ΓSpecIso and identifies its
`Spec.map` with the original
`Spec(O_K).fromSpecResidueField v`.

Using the **actual** E.D affine isomorphism and
`Scheme.isoSpec_hom_naturality`, it constructs the canonical
fibre-product map between original E_v and the affine
pullback. The map is an iso by Mathlib's
`pullback.map_isIso` and the already available
isomorphism `E.D.isoSpec`. Composing with
`pullback.congrHom` and `pullbackSpecIso` gives

```
W_v = (E.ι ≫ C.f).fiber(v)
       ≅ Spec(Γ(E.D,⊤) ⊗[O_K] κ_Spec(O_K)(v)).
```

For each nonzero base prime v the right-hand affine tensor
ring is FINITE by the actual finite coordinate algebra
and finite κ(v). No `hSpecIso`, arbitrary field-algebra
structure, chosen affine model, finite point index or
final arithmetic pairing hypothesis is supplied.

## 4. Finite **surface-point** residue rings are now derived

`ForwardOriginalFibreResidueFinite.lean` uses that
finite affine tensor ring T_v to derive finite localizations
`T_v,q` using Artinian localization surjectivity.
Through the **constructed** genuine scheme iso and the
original `Spec.stalkIso` it derives:

```
Finite O_(W_v,z)
Finite κ(W_v,z)
Finite κ(X,x_z)  (via injection κ(X,x_z) -> κ(W_v,z)).
```

The final lemma
`originalHorizontalVertical_finiteContribution_of_onlyFibreKernel`
constructs the previous source-shaped finite arithmetic
contribution with NO supplied residue-field finiteness or
local Krull-dimension/length hypothesis. Its **single**
visible remaining local condition is the exact geometric
stalk base-change kernel identity from sweep VII:

```
ker(O_(E,e) -> O_(W_v,z)) =
  image(ker(O_(X,x) -> O_(X_v,x_v)) -> O_(E,e)).
```

The finite residue hypothesis was previously necessary to avoid
the incorrect interpretation of `Nat.card` on an infinite
residue field. It is now derived for nonzero finite places only.

## 5. FULL affine-localized vertical tensor kernel

`ForwardVerticalAffineLocalizedKernel.lean` reuses
`IsLocalization.ker_map` and the actual surjectivity of
the original affine tensor map
`B→B⊗[R](R/I)`, proved by factoring it through
`B/(IB)` and Mathlib's existing quotient–tensor iso.

For every prime q in the *actual* fibre tensor ring
and p=q.comap(f), it derives

```
ker(B_p -> (B⊗[R]R/I)_q) = (I B) B_p
```

with no additional arbitrary kernel equality premise.
The invertible denominator subsets are matched using
surjectivity of the original quotient/tensor map.
This is the actual commutative ALGEBRA prerequisite
for the still-open geometric stalk equation.

## 6. Exact remaining noncircular geometric gate

At this checkpoint BOTH sides of the affine/stalk comparison
are constructed:
1. The original **scheme** iso
   `W_v ≅ Spec(Γ(E.D) ⊗ κ(v))`.
2. The localized affine tensor **kernel equality**.

The next lemma must identify the **stalk ring map of the true
fibre immersion `W_v→E.D`**, under those scheme
isomorphisms, with the localized affine tensor ring map.
The pinned `Scheme.localRingHom_comp_stalkIso` and the
first-projection compatibility `pullbackSpecIso_inv_fst`
are the relevant already-available Mathlib results.

It must also identify the extended vertical **surface**
ideal with the image of the original base-prime ideal
under the genuine `C.f.stalkMap`, via actual affine
base change, NOT by restating hKernel as an axiom.
Only then can we discharge
`originalHorizontalVertical_kernelBaseChangeCondition`
and accept the H×V local contribution unconditionally.

After §2 H×V there remain vertical irreducible component
multiplicities, general Weil→Cartier on the regular
surface, principal invariance for all K(X)^×,
diagonal adjunction/Green residue and the genuine
determinant insertion/metric comparison for §3.
There is no unconditional full Faltings arithmetic RR,
Hodge or Noether conclusion in this checkpoint.

## 7. Narrow verification queue (each <=280s, not run)

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalHorizontalAffineFinite.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFinitePlaceResidueEquiv.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreAffinePresentation.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreResidueFinite.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalAffineLocalizedKernel.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalHorizontalAffineFiniteAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFinitePlaceResidueEquivAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreAffinePresentationAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreResidueFiniteAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalAffineLocalizedKernelAudit.lean
```

Do not run a root all-project build merely for this
local intersection calculation; no compilation/axiom receipts
exist for these new declarations yet.
