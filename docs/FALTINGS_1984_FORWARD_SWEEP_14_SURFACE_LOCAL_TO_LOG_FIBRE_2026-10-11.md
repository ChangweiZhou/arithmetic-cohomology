# Faltings 1984 — Forward sweep XIV: true surface H×V lengths to finite-fibre logarithmic mass

Date: Sunday, October 11, 2026.
Isolated branch: `codex/faltings-forward-surface-local-transport-20261011`.
Base: `codex/faltings-forward-local-length-weight-20261011` at `cac3e05f3f305fb3853adb679788f1206d82ead2`.

**VERIFICATION GATE: all new Lean declarations are SOURCE WIP, not compiled, not checked by the kernel, and not accepted in the umbrella.**
The working runtime has no Lean/Lake/elān executable and no access to download/clone the private repository. GitHub Actions were not run, and `main`, `codex/faltings-branch`, the independent ambient-stalk branch and the earlier fibre-degree branch were not modified. This branch records focused proof candidates and unexecuted `#check`/`#print axioms` audit drivers; their presence does NOT certify the proofs.

## 1. Repository synchronization and missing source dependency

`codex/faltings-branch` still has head `3a5e076362973c22f2c41097ca33964f65a6a639`. Reused without duplicating:

- the ORIGINAL effective relative Cartier horizontal immersion `E.ι : E.D→C.X`;
- genuine closed special fibre `X_v` and actual horizontal meeting `W_v=(E.ι≫C.f).fiber(v)`;
- true `W_v≅Spec(T_v)`, with `T_v=Γ(E.D,⊤)⊗[O_K]κ(v)`;
- the original surface-stalk quotient ring equivalence `O_X,x/(I_H+I_v) ≃ O_W,z` **conditional only on `hKernel`**;
- finite surface residue fields and finite local Artinian geometry.

The separate branch `codex/faltings-forward-ambient-prime-stalk-20261011` contains a candidate discharge of `hKernel`; it remains UNVERIFIED, so the present branch keeps `hKernel` explicit.

The immediately preceding finite-degree branch already had `dim_F T=Σ_q dim_F(T_q)` and the pinned-version finite-local composition-series result `dim_F(T_q)=length_(T_q)(T_q)[κ(q):F]`. We imported those, not reimplemented them.

## 2. New genuine quotient-module length transport

File: `RequestProject/Faltings/Calculus/ForwardOriginalLengthQuotientTransport.lean`.

Four declarations:

1. `originalLength_eq_of_surjective_algebraMap` uses the PINNED `Submodule.orderIsoMapComapOfBijective` with the actual semilinear identity and the `Module.coe_length`/Krull-dimension definition. This is a local equivalent of a newer general Mathlib lemma absent at the pinned revision.
2. `originalLength_quotient_eq_self` specializes that to the real surjective ideal quotient `A→A/J`.
3. `originalRingEquiv_selfLength_eq` transports the regular-module composition length along an actual ring equivalence using `RingEquiv.toSemilinearEquiv`.
4. `originalLength_quotient_eq_ringEquivSelf` combines these steps:
   `length_A(A/J)=length_B(B)` whenever `A/J≃+*B`.

This matters: a ring equivalence `A/J≃B` does NOT, on its own, justify silently equating lengths taken over **different coefficient rings**.

## 3. Actual original surface quotient = genuine finite-fibre local ring

File: `RequestProject/Faltings/Calculus/ForwardOriginalSurfaceFibreLocalLength.lean`.

For each true original meeting point `z∈W_v`, let `q` be its image under the already constructed canonical `α:W_v≅Spec(T_v)`. The source conditional quotient equivalence is composed with:

- `(α.hom.stalkMap z)`, an isomorphism of actual scheme stalks;
- the pinned `Spec.stalkIso` to obtain the true localization `(T_v)_q`.

Candidate conclusions:

```
O_(X,x_z)/(I_H(z)+I_v(z)) ≃+* (T_v)_q
length_(O_X,x_z)(O_X,x_z/(I_H+I_v))
  = length_((T_v)_q)((T_v)_q).
```

The only remaining geometric premise is the precise existing `hKernel`—not a requested numerical length or arbitrary affine model.

## 4. Source residue fields and original logarithmic weights

File: `RequestProject/Faltings/Calculus/ForwardOriginalSurfaceFibreResidue.lean`.

Proves the intermediate generic residue result: surjectivity of a *genuine scheme stalk map* implies surjectivity of its induced map of residue fields.

The original geometric map `W_v→X` is a composite of two closed immersions `W_v→E.D→X`; therefore its residue map is an isomorphism (surjective from stalks and injective as a field map). Composing the residue-field maps induced by the true `W_v≅Spec T_v` and `Spec.stalkIso` yields

```
κ(X,x_z) ≃+* κ((T_v)_q)
Nat.card κ(X,x_z) = Nat.card κ((T_v)_q).
```

This **does not** set `[κ(x_z):κ(v)] = 1`. Nontrivial residue extensions are retained exactly.

## 5. Pointwise and global finite arithmetic source equality

Files:

- `RequestProject/Faltings/Calculus/ForwardOriginalSurfaceFibreWeightedSum.lean`;
- `RequestProject/Faltings/Calculus/ForwardOriginalSourceFiniteContributionTransport.lean`.

The first constructs the point equivalence from the actual original scheme isomorphism `W_v≅Spec T_v`, then reindexes the genuine source-weighted sum and applies the two previous pointwise equalities.

The second attaches that result **to the pre-existing original source definition** `originalHorizontalVertical_finiteContribution_of_onlyFibreKernel`—no new arithmetic pairing or numeric model is invented:

```
source finite H×V contribution
  = Σ_(q∈Spec T_v) length_((T_v)_q)((T_v)_q) * log #κ(q).
```

It remains conditional only on `hKernel`.

## 6. Finite Artinian logarithmic identity, no reducedness hypothesis

File: `RequestProject/Faltings/Calculus/ForwardFiniteFibreLocalLogLength.lean`.

For any finite field F and finite (possibly nonreduced) commutative F-algebra A:

```
#A_q = (#κ(q)) ^ length_(A_q)(A_q),
log #A = Σ_(q∈Spec A) length_(A_q)(A_q) * log #κ(q).
```

The local length was explicitly proved **finite** before converting `ℕ∞` length to a natural exponent. The proof combines the existing pinned `Module.natCard_eq_pow_finrank`, the earlier finite-local composition-series formula, `PrimeSpectrum.toPiLocalization_bijective` (via the prior actual local-product module) and `Real.log_prod`. Each cardinal factor is nonzero.

Specializing to the true original `T_v` and the canonical original global sections ring isomorphism gives

```
log #Γ(W_v,⊤)
  = Σ_q length_((T_v)_q)((T_v)_q) * log #κ(q).
```

Thus, conditioned only on `hKernel`, the existing original H×whole-vertical-fibre arithmetic finite contribution equals

```
   log #Γ(W_v,⊤).
```

This is **not** the archimedean self-Green normalization, not a statement about individual irreducible components and their multiplicities, not the entire arithmetic intersection pairing, and not a proof of Faltings Riemann–Roch or Noether.

## 7. Verification and next critical path

Unexecuted focused audit:
`RequestProject/Faltings/Calculus/ForwardFiniteFibreLocalLogLengthAudit.lean`.
Its header records an individual 280-second cap for each of seven narrow files, in dependency order. Avoid GitHub Actions, broad imports and root builds. Repair any concrete elaboration errors by bisection; do not insert a `sorry`, postulate numerical equality, or claim `#print axioms` has succeeded.

After actual kernel verification, the next work is:

1. Verify the ambient source `hKernel` closure from the isolated branch, then selectively reconcile without duplicating upstream modules.
2. Convert the verified whole-fibre equality into the original finite vertical intersection pairing; **separate fibre-wide Cartier divisor from individual irreducible vertical components** and prove the multiplicity-correct Weil–Cartier comparison on the regular surface.
3. Prove principal-divisor invariance/product formula of the original pairing.
4. Continue to diagonal adjunction / Green function normalization, then determinant insertion, Faltings RR/Hodge and Noether. Check what analytic/Kähler/GAGA has already been merged from `main` and avoid rederiving it.

No numerical theorem should be counted as formalized before the pinned compiler and kernel audit pass.
