# Coordinate fractions on a Weierstrass cubic: from `x_t = A/D`, `y_t = B/D²` to a morphism

Scope: this is a new, separate construction kernel. It does **not** construct the original marked
model, a line-power marking, N-sheet descent, an all-level action, a canonical E, or SAME-E hJoint.
No earlier artifact is reused, restated or republished. The report has three layers, kept apart:
**[F]** formal Lean (compiled), **[M]** informal mathematical derivation (not formalized),
**[S]** facts that depend on the original source and stay open locally.

## Versions and audit

* Compiler: Lean `4.28.0` (commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`). Mathlib tag `v4.28.0`,
  commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
* **Not verified under Lean/Mathlib 4.32.** This environment only has 4.28, so the local 4.32
  check you require is still to be done on your side. Mathlib API names may need adjusting there:
  `AdjoinRoot.lift`, `AdjoinRoot.ringHom_ext`, `IsLocalization.Away.invSelf`/`mul_invSelf`,
  `powers_le_nonZeroDivisors_of_noZeroDivisors`, `AlgebraicGeometry.basicOpenIsoSpecAway`.
* File: `RequestProject/TateFractionMorphism.lean` (223 lines), namespace
  `GateAKernels.TateFraction`. SHA256 `82fd2c163aff006887f769853041262dc26b6feca330cbe94918a87051c2e8b9`.
* Imports, exactly: `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point`,
  `Mathlib.AlgebraicGeometry.Restrict`, `Mathlib.RingTheory.Localization.Away.Basic`.
* `lake build RequestProject.TateFractionMorphism` succeeds with no errors and no warnings. The file
  contains no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.
* `#print axioms`: every declaration listed below depends only on `[propext, Classical.choice, Quot.sound]`.
  The exception is `pow_four_mul_cubicAt`, which depends only on `[propext, Quot.sound]`.

## 1. [F] The algebra map `R_t → R_s[1/D]` and the scheme morphism

Notation: `R_s = Ws.toAffine.CoordinateRing = K[X][Y]/(W_s)`. This is a domain (Mathlib instance).
`L = Localization.Away D`, and `u = invSelf D`, so `D·u = 1` in `L`.

**Derived cleared identity.** Substitute `x = A·u`, `y = B·u²` into the target cubic
`y² + a₁xy + a₃y − (x³ + a₂x² + a₄x + a₆)`. The terms have degrees `u⁴, u³, u², u³, u², u, 1`.
Multiplying by `D⁴` (the smallest power that clears every term) gives

```
clearedRel Wt A B D = B² + a₁·A·B·D + a₃·B·D² − (A³·D + a₂·A²·D² + a₄·A·D³ + a₆·D⁴).
```

The key identity `D⁴ · cubic_t(A/D, B/D²) = clearedRel` (`pow_four_mul_cubicAt`) holds whenever
`D·u = 1`. Note the weights: with this choice (`x ↦ A/D`, `y ↦ B/D²`), the cleared relation is not
weighted-homogeneous. The usual normalisation `x = A/D²`, `y = B/D³` would give the `D⁶`-cleared
weighted-homogeneous relation instead. We kept your normalisation.

| Declaration | Statement |
|---|---|
| `cubicAt Wt x y` | target cubic evaluated in any `K`-algebra |
| `clearedRel Wt A B D` | the cleared relation above |
| `xFrac`, `yFrac` | `A·D⁻¹`, `B·D⁻²` in `R_s[1/D]` |
| `cubicAt_frac_eq_zero_iff (hD : D ≠ 0)` | `cubic_t(A/D, B/D²) = 0` in `R_s[1/D]` ↔ `clearedRel Wt A B D = 0` in `R_s` |
| `exists_fractionMap_iff (hD)` | a `K`-algebra map `g : R_t →ₐ[K] R_s[1/D]` with `g x = A/D`, `g y = B/D²` exists ↔ `clearedRel = 0` (**necessary and sufficient**) |
| `fractionMap Wt Ws A B D h hD` | the constructed map; `fractionMap_xGen`, `fractionMap_yGen` give the generator images |
| `fractionMap_unique` | every map with these generator images equals `fractionMap` |
| `liftPoint`, `algHom_ext`, `cubicAt_gen`, `cubicAt_map` | universal property of `R_t`: `K`-algebra maps `R_t → L` correspond exactly to points of the target cubic over `L` |
| `specMorphism` | `Spec R_s[1/D] ⟶ Spec R_t`, defined as `Spec.map` of `fractionMap` |
| `basicOpenMorphism` | the same morphism with source the basic open `D(D) ⊆ Spec R_s` (that is, `U`), via Mathlib's `basicOpenIsoSpecAway` |
| `clearedRel_eq_zero_of_eval` | faithful-evaluation criterion (used in §3) |

Hypotheses actually used: `K` a field and `D ≠ 0`. Nonsingularity and characteristic zero are not
needed for part 1. The step `cubic = 0 ⇔ clearedRel = 0` cancels the unit `D⁴` inside `R_s[1/D]` and
then uses injectivity of `R_s → R_s[1/D]`, which holds because `R_s` is a domain. Nothing is divided
in `R_s`.

**Missing formal API.** Mathlib (4.28) has no projective Weierstrass curve as a *scheme*, and no
isomorphism between its affine chart and `Spec R_t`. So "`U → E_t ∖ {O_t}`" is formalized only as
`U ⟶ Spec R_t`. Identifying `Spec R_t` with `E_t ∖ {O_t}` is the standard chart `Z ≠ 0` of the
projective cubic. This identification is **informal**.

## 2. [M] Nonconstancy, extension to `E_s → E_t`, and the valuation test

From here on, `R_s` is assumed to satisfy `clearedRel = 0`, `D ≠ 0` and `E_s, E_t` nonsingular.
`K(E_s) = Frac R_s`.

**Nonconstancy (minimal condition).** The map is nonconstant ⇔ there is no `c ∈ K` with `A = c·D`
in `R_s` ⇔ there is no `c ∈ K` with `B = c·D²`.

* Suppose `x_t = c ∈ K`. Then `y_t` is a root of `y² + (a₁c + a₃)y − f(c)`, so it is algebraic over `K`.
* `K` is algebraically closed in `K(E_s)`, because `E_s` is smooth with a rational point and hence
  geometrically integral. So `y_t ∈ K` and the map is constant.
* Symmetrically, `y_t ∈ K` forces `x_t ∈ K`, since `x_t` is then a root of a monic cubic over `K`.
* Because `R_s` is a domain, `x_t = c` in `K(E_s)` iff `A = cD` in `R_s`.

No coprimality of `A, B, D` is assumed.

**Unique extension.** Each closed point `P` of the smooth projective curve `E_s` has a DVR `O_P` with
valuation `v_P` and uniformizer `π`. Write the map as `[x_t : y_t : 1]` and let
`n = min(v_P x_t, v_P y_t, 0)`. Then `[π^{-n}x_t : π^{-n}y_t : π^{-n}]` has entries in `O_P`, at
least one of them a unit, and reducing it gives `φ(P)`. This is the valuative criterion: `E_t` is
proper. The extension is unique because `E_t` is separated and `E_s` is reduced, and two extensions
agree on the dense open `U`.

**Valuation test for `O_t = [0:1:0]`.** `φ(P) = O_t ⇔ v_P(x_t) < 0 ⇔ v_P(y_t) < 0`, and then
`v_P(x_t) = −2k`, `v_P(y_t) = −3k` with `k ≥ 1`. Proof from the cubic
`y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆`:

* Let `v(x) = −α < 0`. The right side has valuation `−3α`.
* If `v(y) > −3α/2`, every term on the left has valuation `> −3α`. Contradiction.
* If `v(y) < −3α/2`, the term `y²` dominates the left side with valuation `2v(y) < −3α`. Contradiction.
* So `2v(y) = 3v(x)`.
* If instead `v(y) < 0 ≤ v(x)`, the term `y²` alone has the smallest valuation on the left, while the
  right side is integral. Contradiction.
* With `n = −3k`, the reduced point is `[0 : unit : 0] = O_t`.

When `v_P(x_t), v_P(y_t) ≥ 0`, `φ(P) = (x_t(P), y_t(P))` is an affine point.

**Cancellation and the points where `D = 0`.** In terms of the data,
`v_P(x_t) = v_P(A) − v_P(D)` and `v_P(y_t) = v_P(B) − 2v_P(D)`.

* If `D(P) = 0` but `v_P(A) ≥ v_P(D)`, then `P` is **not** a preimage of `O_t`. Its image is the
  affine point obtained after cancelling, so `D = 0` does not by itself give `φ⁻¹(O_t)`.
* The preimage is exactly `{P : v_P(A) < v_P(D)}`, possibly including `O_s`.
* At `O_s`, write `f ∈ R_s` uniquely as `p(x) + q(x)·y`, since `R_s` is free over `K[x]` with basis
  `1, y`. Then `v_{O_s}(f) = −max(2 deg p, 2 deg q + 3)`. The two candidates have different parity,
  so they cannot cancel.
* Hence `φ(O_s) = O_t ⇔ wdeg(A) > wdeg(D)`, where `wdeg(p + qy) = max(2 deg p, 2 deg q + 3)`.

**Divisor and degree.** `x` has a double pole at `O_t`, so the ramification index is
`e_P = −v_P(x_t)/2 = k_P`. Therefore

```
φ*(O_t) = Σ_P k_P [κ(P):K] · P   and   deg φ = Σ_P k_P [κ(P):K] = ½ · deg(pole divisor of x_t).
```

**Using an analytic cusp-preimage comparison.** Suppose a separate proof gives a local analytic
parametrization `u ↦ P(u)` that is a local isomorphism (for Tate uniformization it is an
isomorphism `G_m/c^ℤ ≅ E_s`). Then `v_P(f) = ord_{u=u_P} f(X_c(u), Y_c(u))`. So `k_P` is half the
pole order of `X_q(u^m)` at `u_P`. The divisor is therefore read off from the **exact** pole set of
`X_q(u^m)`. A zero of `D(X_c(u), Y_c(u))` where `A` vanishes to at least the same order is not a
pole, and it must not be declared a puncture or an extra preimage. Faithful evaluation (§3)
guarantees that these analytic orders are orders of the algebraic functions.

## 3. [M] Analytic instance: what suffices

Setting: `q = c^m`, `m ≥ 1`. The source is the Tate curve `E_c` with coordinates `X_c, Y_c`. The
target is `E_q`, where `a₁ = 1`, `a₂ = a₃ = 0`, `a₄ = a₄(q)`, `a₆ = a₆(q)`.

**Sufficient facts for the cleared relation.** This is the content of
`clearedRel_eq_zero_of_eval` **[F]**, which needs no invertibility of `ev D`.

1. *Target relation:* `Y_q² + X_qY_q = X_q³ + a₄(q)X_q + a₆(q)`, the standard Tate identity. Hence
   `cubicAt Wt (X_q(u^m)) (Y_q(u^m)) = 0`.
2. *Source evaluation is a `K`-algebra homomorphism:* `ev : R_s → F`, `f ↦ f(X_c(u), Y_c(u))`, where
   `F` is a ring of meromorphic functions on a connected domain, or a Laurent-series field. `ev` is
   well defined by the source Tate identity.
3. *Injectivity of `ev`:* `ker ev` is a prime ideal of the 1-dimensional domain `R_s`. If it were
   nonzero, `R_s/ker` would be a finite field extension of `K`, so `X_c(u)` would be algebraic over
   `K` and hence constant. So **`X_c` nonconstant ⇒ `ev` injective**.
4. *The two identities* `A(X_c, Y_c) = X_q(u^m)·D(X_c, Y_c)` and
   `B(X_c, Y_c) = Y_q(u^m)·D(X_c, Y_c)²` in `F`. If they are proved only on a dense subset of the
   cusp complement, they extend to equalities in `F` by the identity theorem, using connectedness.

From 1–4: `clearedRel Wt A B D = 0` in `R_s`, so `fractionMap` and `specMorphism` exist (§1).

**Normalization at the origin.** `O_s` corresponds to `u ∈ c^ℤ`. Since `1^m = 1 ∈ q^ℤ`, `X_q(u^m)`
has a pole there (order 2 for `m ≥ 1`, because `u ↦ u^m` is étale at `u = 1` in characteristic 0).
So `v_{O_s}(x_t) = −2 < 0` and `φ(O_s) = O_t`. Algebraic equivalent: `wdeg A > wdeg D`.

**Isogeny.** A nonconstant morphism `φ : E_s → E_t` with `φ(O_s) = O_t` is a group homomorphism
(rigidity, e.g. Silverman, *AEC* III.4.8). So it is an isogeny once it is nonconstant (§2) and
normalized.

**Degree `m` and kernel `μ_m`.** Additional facts needed:

* **(a)** The uniformizations `G_m/c^ℤ ≅ E_c` and `G_m/q^ℤ ≅ E_q` are group isomorphisms
  (Tate's theorem). Through them, `φ` is `u ↦ u^m`. This holds because the two maps agree on a
  dense set by item 4, and the extension is unique (§2).
* **(b)** Kernel: `u^m ∈ q^ℤ = c^{mℤ}` ⇔ `u ∈ μ_m·c^ℤ`. So `ker φ ≅ μ_m`, which has order `m` over `K̄`.
* **(c)** In characteristic 0, `φ` is separable, so `deg φ = #ker φ(K̄) = m`.
  Independent check from §2: the poles of `X_q(u^m)` modulo `c^ℤ` are the `m` points `u ∈ μ_m`,
  each with `k_P = 1`, so `deg φ = m`.

This is **not** `[m]`. The map `[m]` is `u ↦ u^m` from `G_m/c^ℤ` to *itself*: its kernel is
`μ_m × c^{ℤ/m}`-type and has order `m²`. Here the target is `G_m/c^{mℤ}`.

## [S] Open locally (source-specific)

* The exact polynomials `A, B, D` for the original source.
* The proof of item 4 on the specified dense cusp complement.
* The exact cusp-preimage comparison.
* The 4.32 recompilation.
* The projective-scheme chart, valuation and degree statements of §2–3, which are informal here.
