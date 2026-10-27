# PART 1 — theta-duplication: exact duplication and coarse identity-divisor factorization

Kernel: `RequestProject/ThetaDuplication.lean` (namespace `GateAKernels.ThetaDuplication`).
It depends on the shared core `RequestProject/ThetaTripleProduct.lean` (namespace
`GateAKernels.ThetaTriple`). The core proves the Jacobi triple product for the pinned theta.
That theta is the existing public definition `GateAKernels.Task1.theta` in
`RequestProject/GateATask1.lean`; it is reused, not redefined.

## Versions

* Lean `4.28.0` (commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`).
* Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). Nothing was checked against a 4.32 pin.
* Imports: `Mathlib`, `RequestProject.GateATask1`, `RequestProject.ThetaTripleProduct`.

## Build and audit

`lake build RequestProject.ThetaTripleProduct RequestProject.ThetaDuplication` finishes with no
errors and no warnings.

The files contain no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`. No exported statement takes the target identity as a hypothesis.

SHA256:

| file | SHA256 |
|---|---|
| `RequestProject/ThetaTripleProduct.lean` | `8bbe8d705477b5836d21ea3bdbadf48712dca73882db1d5dc334995816966c68` |
| `RequestProject/ThetaDuplication.lean` | `3ae7e794fb32c1b2611d2bda3889c7a7b8738e4330bb36aff2db300689d83973` |
| `RequestProject/GateATask1.lean` (pinned theta, unchanged) | `79842c052de6d6e890040eabc5f282d6bf83e688b138f6cf90a751dfe8f1bbdb` |

`#print axioms` gives exactly `[propext, Classical.choice, Quot.sound]` for every exported result:
`ThetaTriple.jacobi_triple_product`, `ThetaTriple.finite_triple_product`, `ThetaTriple.qbinomial_theorem`,
`ThetaTriple.euler_ne_zero`, `ThetaTriple.norm_euler`, `ThetaDuplication.theta_duplication`,
`ThetaDuplication.H_D_relation`, `ThetaDuplication.theta_eq_zero_iff`, `ThetaDuplication.theta_dup_eq_zero_iff`,
`ThetaDuplication.H_eq_zero_iff`, `ThetaDuplication.norm_theta_annulus`.

## Setting (as formalized)

`K` is any field with `[NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]`, with
`Q ≠ 0`, `‖Q‖ < 1` and `q := Q^2` (written literally as `Q ^ 2`).

* `θ_t(z) = ∑_{n∈ℤ} t^(n(n+1)/2) z^n` (`theta`)
* `C_t = ∏'_{m≥0} (1 - t^(m+1))` (`euler`), a genuine infinite product (`tprod`)
* `H_q(u) = u θ_q(-u²)` (`thetaOdd`)
* `D_Q(u) = u θ_Q(-u)` (`Dsig`)

Characteristic zero is not needed and is not assumed. That is a weakening of the hypotheses, not of
the conclusion.

## Results (all machine-checked)

| Lean name | statement |
|---|---|
| `ThetaTriple.norm_euler`, `ThetaTriple.euler_ne_zero` | `‖C_t‖ = 1`, hence `C_t ≠ 0`, for `‖t‖ < 1` |
| `ThetaTriple.jacobi_triple_product` | `θ_t(z) = C_t · ∏'_{m≥0} (1 + t^(m+1) z)(1 + t^m z⁻¹)` for `t ≠ 0`, `‖t‖ < 1`, `z ≠ 0` |
| `theta_duplication` | **`C_q · θ_Q(u) · θ_Q(-u) = C_Q² · θ_q(-u²)`** for every `u ≠ 0` |
| `H_D_relation` | **`C_q · D_Q(u) · D_Q(-u) = -(C_Q²) · u · H_q(u)`** for every `u ≠ 0` |
| `theta_eq_zero_iff` | `θ_Q(v) = 0 ↔ ∃ k ∈ ℤ, v = -Q^k` (for `v ≠ 0`) |
| `theta_annulus_factor`, `norm_theta_annulus` | on `‖Q‖ < ‖w‖ ≤ 1`: `θ_Q(w) = (1 + w⁻¹)·G` with `‖G‖ = 1`, so `‖θ_Q(w)‖ = ‖1 + w⁻¹‖` |
| `theta_dup_eq_zero_iff` | **`θ_q(-u²) = 0 ↔ ∃ k ∈ ℤ, u = Q^k ∨ u = -Q^k`** (for `u ≠ 0`) |
| `H_eq_zero_iff` | the same zero set for `H_q(u)` |

The proposed formula is true exactly as stated, so no correction is needed. Both identities are
multiplied forms. Nothing is ever divided by a theta value, so they hold at the zeros too.

## Mathematical proof

**1. Euler constants.** Take `‖t‖ < 1`. In an ultrametric field, `‖1 - t^m‖ = 1` for every `m ≥ 1`,
so every partial product `(t;t)_n` has norm 1. The factors are `1 + a_m` with `‖a_m‖ ≤ ‖t‖^m`, which
is summable, so the product converges in the complete field. The set `{‖x‖ = 1}` is closed, so the
limit `C_t` also has norm 1 and is nonzero. The ultrametric estimate
`‖(t;t)_M - (t;t)_N‖ ≤ ‖t‖^(N+1)` for `M ≥ N` passes to the limit:
`‖C_t - (t;t)_N‖ ≤ ‖t‖^(N+1)`.

**2. Jacobi triple product for the pinned normalization.**

1. *Gaussian binomials and the q-binomial theorem.* Define `[n,k]` by the Pascal recursion
   `[n+1,k+1] = [n,k] + t^(k+1)[n,k+1]`. Then
   `∏_{j<n}(1 + t^j x) = ∑_{k≤n} t^(k choose 2)[n,k] x^k`, and
   `[n,k](t;t)_k(t;t)_(n-k) = (t;t)_n`.
2. *Finite triple product.* Put `x = (t^N z)⁻¹` in the q-binomial theorem with `n = 2N`. Reflecting
   the first half of the factors gives
   `∏_{m<N}(1 + t^(m+1) z)(1 + t^m z⁻¹) = ∑_{j=0}^{2N} [2N,j] t^(T(N-j)) z^(N-j)`,
   with `T(n) = n(n+1)/2`. The exponent identity `T(N-k) = C(k,2) + N(N-k) - C(N,2)` makes this
   exact.
3. *Limit.* By step 1, `‖[2N,j] - C_t⁻¹‖ ≤ ‖t‖^(min(j,2N-j)+1)`, and `‖[n,k]‖ ≤ 1`. The theta terms
   satisfy `‖t^(T(n)) z^n‖ ≤ ‖t‖^|n|` for `|n| ≥ 2M+3`, where `max(‖z‖,‖z‖⁻¹) ≤ ‖t‖^(-M)`. So the
   theta series converges absolutely.
   - A nonarchimedean dominated-convergence step then gives
     `∑_j [2N,j] b(N-j) → C_t⁻¹ ∑_n b(n)`.
   - Near the centre the coefficient error is at most `‖t‖^(N-K₀+1)`.
   - In the tail the terms themselves are small.
   - The ultrametric bound on finite sums combines the two.
   The left side converges to the infinite product, so `θ_t(z) = C_t ∏(…)`.

**3. Duplication (pairing the ± factors).** Set `q = Q²`. For each `m`,

`(1 + Q^(m+1)u)(1 + Q^m u⁻¹) · (1 - Q^(m+1)u)(1 - Q^m u⁻¹) = (1 - Q^(2m+2)u²)(1 - Q^(2m)u⁻²)`
`= (1 + q^(m+1)(-u²))(1 + q^m(-u²)⁻¹)`.

Both families are convergent products, so `∏'(f·g) = ∏'f · ∏'g`; this justifies the rearrangement.
Applying the triple product three times then gives

`θ_Q(u) θ_Q(-u) = C_Q² ∏'(…)(…) = C_Q² · C_q⁻¹ · θ_q(-u²)`.

Multiplying by `C_q`, which is nonzero by step 1, gives the identity with no division. The relation
for `H` follows from `D_Q(u) D_Q(-u) = -u² θ_Q(u) θ_Q(-u)` and `u θ_q(-u²) = H_q(u)`, keeping
every Euler factor, the monomial `u` and the sign.

**4. Zero divisor.**

1. *Shift.* `θ_Q(Q v) = (Q v)⁻¹ θ_Q(v)` (pinned `theta_shift`), so `θ_Q(Q^k v) = 0 ↔ θ_Q(v) = 0` for
   all `k ∈ ℤ`.
2. *Reduction to the annulus.* Any `v ≠ 0` can be moved to the annulus `‖Q‖ < ‖w‖ ≤ 1` by such a
   shift.
3. *Annulus.* Factor the `m = 0` term out of the triple product:
   `θ_Q(w) = C_Q (1 + Q w)(1 + w⁻¹) ∏'_{m≥1}(…)`.
   - Every remaining factor has the form `(1 + x)(1 + y)` with `‖x‖, ‖y‖ < 1`, so it has norm 1.
   - Their product therefore has norm 1, and `‖1 + Q w‖ = 1`.
   - Hence `‖θ_Q(w)‖ = ‖1 + w⁻¹‖`, which vanishes exactly at `w = -1`.
4. *Conclusion.* Shifting back gives `θ_Q(v) = 0 ↔ v ∈ -Q^ℤ`.
5. *Pullback under `u ↦ u²`.* By the duplication identity (with `C_Q, C_q ≠ 0`),
   `θ_q(-u²) = 0 ↔ θ_Q(u) = 0 ∨ θ_Q(-u) = 0 ↔ u ∈ -Q^ℤ ∪ Q^ℤ`.
   This is the coarse identity divisor `Q^ℤ` together with its nonzero two-torsion translate
   `-Q^ℤ`. It is **not** just the identity divisor.

**Multiplicities.** Lean proves the exact norm identity `‖θ_Q(w)‖ = ‖1 + w⁻¹‖` on the fundamental
annulus. This quantitative statement says each zero of `θ_Q` is simple in the norm sense, and the
same holds for the two factors of `θ_q(-u²)`. A formal analytic order-of-vanishing statement (a
power-series order) is **not** formalized.

## Remaining obligations / scope boundary

* Analytic multiplicity as an order of vanishing is not formalized; only the norm identity above is.
* Application: with the retained source parameters `Q = r^ℓ` and `q = r^(2ℓ) = Q²`, the theorem
  applies verbatim, since `q` is literally `Q ^ 2` and `(r^ℓ)^2 = r^(2ℓ)`.
* This is a scalar/analytic divisor comparison only. It does not assert that any original source
  line or section equals the coarse identity-divisor frame. It identifies no deck action, original
  cover, canonical `E` or marked fibre. It does not touch the Laurent normal-form, injectivity,
  Weierstrass-ring or integral-section tasks.
