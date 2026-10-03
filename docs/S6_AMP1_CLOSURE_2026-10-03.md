# S6A: general arithmetic amplitude (AMP1) is closed

Status: **proved in Lean** against the pinned toolchain (Lean 4.28.0, the pinned Mathlib).
The five new modules were built with `lake build` in the local pinned environment and
their eighteen named endpoints were audited: all use only `propext`, `Classical.choice`,
`Quot.sound`. No whole-repository build and no GitHub CI run is claimed for this delta.

## The theorem

`ArithCoh.SerreLambda.arithmetic_HR_subsingleton`

```
theorem arithmetic_HR_subsingleton {K} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)
    (hL : LocallyRankOne L) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (HR (baseHom C.f) L q)
```

For every actual projective flat relative curve over `Spec 𝓞_K` and every genuinely locally
free rank-one `L`, `H^q(X, L) = 0` for all `q ≥ 2`. There is no embedding-into-`P¹`
hypothesis, no two-affine hypothesis and no cohomological premise. The inputs are the
fibre-dimension field `relDimOne` and properness (which follows from the closed projective
embedding).

## Route (a departure from the roadmap order C → B → residue-fibre Čech)

The roadmap proposed to prove the fibre-base-change lemma C, the changing-ring restriction
square B and a residue-fibre Čech isomorphism before AMP1. None of those is needed.
The proof is Zariski-local on the base and never leaves the total space `X`:

1. `FibrePrincipalCover.lean`. For any base point `s`, the whole fibre `π⁻¹(s)` lies in the
   union of two affine opens `U, V` of `X` (the finite-complement dimension argument applied
   to the fibre scheme, with the affine neighbourhoods taken in `X` through the canonical
   `Proj` embedding). Properness gives a closed map, so there is `a ∉ s` with
   `X.basicOpen (π^* a) ≤ U ⊔ V`.
2. `ArithmeticAmplitude.lean`. On `W = X.basicOpen (π^* a)` the sheaf cohomology of `L`
   vanishes in degrees `≥ 2` (the checked two-affine Mayer–Vietoris argument, since `W` is a
   principal open of `U ⊔ V`). The Čech complex of the restricted atlas `W ⊓ U_I` computes it
   (the cover and acyclicity hypotheses of the existing comparison, now on the principal
   open), so every cycle of the restricted complex is a boundary.
3. Sections of `L` on `W ⊓ U_I` are the `a`-localization of the sections on the affine atlas
   intersection `U_I`, from the checked `LocalizesOn` property of a quasicoherent module.
   `CechPowerKilling.lean` then shows abstractly that a Čech cocycle whose restriction is a
   coboundary is killed by a power of `a` (uniform exponent over the finitely many index sets).
4. A class killed, at every maximal ideal `p`, by a power of an element outside `p`, is zero.

## Also added

`RequestProject/DRR/Formality.lean`: over a Dedekind domain, any two isomorphisms
`H⁰(P) ≃ H⁰(Q)` and `H¹(P) ≃ H¹(Q)` from a finite projective two-term complex `P` are induced
by an actual `TwoTermHom`. This is a purely algebraic bridge from module-level cohomology
isomorphisms to chain-level quasi-isomorphisms. It does not say that a chain map is canonical:
only its maps on cohomology are prescribed.

## What this does not do

AMP2 (the S4 two-term model against the full alternating Čech complex), TAIL, the Ext gluing,
the chosen-embedding derived Serre map and the canonical determinant-line isomorphism remain
open. Nothing here proves duality; it removes the "amplitude" obstruction only.
