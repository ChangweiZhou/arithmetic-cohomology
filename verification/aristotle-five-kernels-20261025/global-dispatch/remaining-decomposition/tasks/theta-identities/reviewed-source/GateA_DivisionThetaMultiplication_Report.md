# PART 2 — division-theta-multiplication: odd division polynomial and exact Tate theta multiplication

Kernel: `RequestProject/DivisionThetaMultiplication.lean` (namespace `GateAKernels.DivisionThetaMultiplication`).
Shared core: `RequestProject/ThetaTripleProduct.lean`, the Jacobi triple product for the pinned theta.
Pinned theta and odd theta: `GateAKernels.Task1.theta` and `GateAKernels.Task1.thetaOdd`, reused.
Part 2 does **not** import the Part 1 kernel.

## Versions

* Lean `4.28.0` (commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`).
* Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). Nothing was checked against a 4.32 pin.
* Imports: `Mathlib`, `RequestProject.GateATask1`, `RequestProject.ThetaTripleProduct`.

## Build and audit

`lake build RequestProject.ThetaTripleProduct RequestProject.DivisionThetaMultiplication` finishes
with no errors and no warnings.

The files contain no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.

SHA256:

| file | SHA256 |
|---|---|
| `RequestProject/DivisionThetaMultiplication.lean` | `a6f57d8e1a520cfb93d20d874e7007ea5a95ea301496030a68ac8464d95eb7a1` |
| `RequestProject/ThetaTripleProduct.lean` | `8bbe8d705477b5836d21ea3bdbadf48712dca73882db1d5dc334995816966c68` |
| `RequestProject/GateATask1.lean` (unchanged) | `79842c052de6d6e890040eabc5f282d6bf83e688b138f6cf90a751dfe8f1bbdb` |

`#print axioms` gives exactly `[propext, Classical.choice, Quot.sound]` for every result listed below.

## Verdict on the proposed identity

For odd `n` and every unit `u` with `u² ∉ q^ℤ` (in particular every `u` with `‖u‖ = 1` and `u² ≠ 1`),

  **`C_q^(3(n²-1)) · H_q(u^n) = ψ_n(P(u)) · H_q(u)^(n²)`**

holds **exactly as proposed, with no correction to the normalization**. Here `ψ_n` is the standard
algebraic division polynomial (Mathlib's `WeierstrassCurve.ψ`), and `P(u) = (X_q(u²), Y_q(u²))`.
When `nP(u) = O`, both sides vanish. The written proof below establishes this. The **identity itself is not machine-checked**. Mathlib has no Tate curve, no Tate uniformization and no rigid-analytic function theory. What *is* machine-checked is every normalization constant and every scalar step around it, listed next.

## Machine-checked results

| Lean name | statement |
|---|---|
| `theta_neg_eq` | `θ_q(-w) = C_q (1 - w⁻¹) Π_q(w)`, with `Π_q(w) = ∏'_{m≥1}(1 - q^m w)(1 - q^m w⁻¹)` |
| `H_eq_sigma` | `H_q(u) = C_q (u - u⁻¹) Π_q(u²)` |
| `D_eq_sigma` | `D_q(t) = C_q (t - 1) Π_q(t)`, with `D_q(t) = t θ_q(-t)` |
| `sigmaProd_one` | `Π_q(1) = C_q²` |
| `continuousAt_sigmaProd_one` | `Π_q` is continuous at `1` (uniform convergence on `‖w - 1‖ < 1`) |
| `hasDerivAt_D_one` | **`HasDerivAt D_q (C_q³) 1`**, i.e. `D_q'(1) = C_q³` |
| `D_shift` | `D_q(q t) = -t⁻¹ D_q(t)` |
| `H_div_p`, `H_div_p_pow` | for `p² = q`: `H_q(u/p) = -p⁻¹u² H_q(u)` and `H_q(u/p^j) = (-1)^j p^(-j²) u^(2j) H_q(u)` |
| `psi_two_eval` | `ψ₂(x,y) = 2y + a₁x + a₃`, which is `2Y + X` on the pinned curve (`a₁ = 1`, `a₃ = 0`) |
| `psi_odd_eval_on_curve` | at any affine point `(x,y)` of the curve and odd `n`: `ψ_n(x,y) = preΨ_n(x)` |
| `leadingCoeff_preΨ_odd`, `natDegree_preΨ_odd` | for odd `n` with `n ≠ 0` in the field: `preΨ_n` has leading coefficient `n` and degree `(n²-1)/2` |
| `chart_automorphy` | `H_q(x_j^ℓ) = (-1)^j p^(-j²) (v_j^ℓ)^(2j) H_q(v_j^ℓ)` (the reused identity, proved here) |
| `chart_prefactor`, `chart_automorphy_simplified` | `(-1)^j p^(-j²) (v_j^ℓ)^(2j) = p^(j²)`, hence `H_q(x_j^ℓ) = p^(j²) H_q(v_j^ℓ)` |
| `chart_point_affine` | `v_j² ∉ q^ℤ` (needs `2 ≠ 0` and `0 < ‖z‖ < 1`), so `P_j` is never the identity |
| `chart_value_of_multiplication` | consumer: see below |
| `halfPeriod_sign_sq`, `chart_value_tau_corrected` | tau-frame corrected value: see below |

## Original chart consumer

Take `ℓ` odd, `r^(2ℓ) = z^(2ℓ) = q` and `τ² = -1`, with `r` and `z` independent root choices. Set
`p = r^ℓ`, `v_j = τ^ℓ z^j`, `x_j = v_j/r^j` and `P_j = P(v_j)`.

* *Specializing the multiplication theorem.* The theorem at `n = ℓ`, `u = v_j` is legitimate:
  `chart_point_affine` shows `v_j² ∉ q^ℤ`. It reads
  `C_q^(3(ℓ²-1)) H_q(v_j^ℓ) = ψ_ℓ(P_j) H_q(v_j)^(ℓ²)`.
* *Combining with the automorphy identity.* `chart_value_of_multiplication` combines this with
  `chart_automorphy`. It takes the multiplication identity at the single point `v_j` as a named
  hypothesis `hMult`, with `psiVal` standing for `ψ_ℓ(P_j)`. Every factor is kept:

  `C_q^(3(ℓ²-1)) · H_q(x_j^ℓ) = (-1)^j · p^(-j²) · (v_j^ℓ)^(2j) · ψ_ℓ(P_j) · H_q(v_j)^(ℓ²)`
  `= p^(j²) · ψ_ℓ(P_j) · H_q(v_j)^(ℓ²)`.

* *Why the prefactor simplifies.* The simplification is exact. Because `ℓ` is odd,
  `τ^(2ℓ²j) = (-1)^j`. Also `z^(2ℓj²) = q^(j²) = p^(2j²)`. **`P(x_j)` is never substituted for
  `P_j`.**
* *Relative values.* With the same zero label `j₀ = 0` and the same `r, z, τ`, the value at `j = 0`
  is `C_q^(3(ℓ²-1)) H_q(x_0^ℓ) = ψ_ℓ(P_0) H_q(v_0)^(ℓ²)`.
* *Tau-frame correction (`chart_value_tau_corrected`).* Take the separately derived correction
  `(-1)^j (τAt₀/τAt_j)^ℓ = q^j z^(-ℓj²)` (hypothesis `hcorr`). Then

  `(-1)^j (τAt₀/τAt_j)^ℓ · C_q^(3(ℓ²-1)) H_q(x_j^ℓ) = q^j · ε^(j²) · ψ_ℓ(P_j) · H_q(v_j)^(ℓ²)`,
  where `ε = r^ℓ / z^ℓ` and `ε² = 1`.

  Also `ε^(j²) = ε^j`. The residual `q^j` is kept. The sign `ε`, which measures the discrepancy
  between the two half-period choices `r^ℓ` and `z^ℓ`, is **not** set to `+1`, and `r = z` is
  **not** assumed. Both `hcorr` and `hMult` are named inputs, not derived.

## Mathematical proof of the multiplication theorem (written; not machine-checked)

**Notation.** `t = u²`. Define `σ(u) = H_q(u)/C_q³`. By `H_eq_sigma` and `sigmaProd_one`,
`σ(u) = (t - 1) u⁻¹ Π_q(t)/Π_q(1)`. For `u` with `H_q(u) ≠ 0`, i.e. `t ∉ q^ℤ`, put
`F_n(u) = σ(u^n)/σ(u)^(n²) = C_q^(3(n²-1)) H_q(u^n)/H_q(u)^(n²)`.

1. ***`F_n` is a function on `E_q`.***
   - *Under `u ↦ -u`:* `σ` is odd, `n` is odd and `n²` is odd, so `F_n(-u) = F_n(u)`.
   - *Under `u ↦ p u` (i.e. `t ↦ q t`, with `p² = q`):* inverting `H_div_p_pow` gives
     `H_q(p^k v) = (-1)^k p^(-k²) v^(-2k) H_q(v)`. Hence
     `F_n(p u) = (-1)^(n - n²) F_n(u) = F_n(u)`, since `n - n² = n(1-n)` is even.
   - So `F_n` depends only on the class of `t` in `K^*/q^ℤ`. Through Tate's uniformization
     `K̄^*/q^ℤ ≅ E_q(K̄)`, `t ↦ (X_q(t), Y_q(t))`, `F_n` is a meromorphic function on `E_q`.
2. ***Divisor.***
   - From `H_eq_sigma` alone (no Part 1 result is used): `H_q(u) = C_q (u - u⁻¹) Π_q(t)`.
     After a `q`-shift of `t`, all but finitely many factors of `Π_q` have norm 1, and a factor
     `(1 - q^m t)(1 - q^m t⁻¹)` vanishes exactly at `t = q^(∓m)`. Hence
     `H_q(u) = 0 ↔ t ∈ q^ℤ ↔ P(u) = O`, with simple zeros in `t`.
   - Likewise `H_q(u^n) = 0 ↔ t^n ∈ q^ℤ ↔ nP(u) = O`. These zeros are simple because `t ↦ t^n` is
     étale in characteristic 0.
   - Hence `div F_n = [n]^*(O) - n²(O) = ∑_{T∈E[n]} (T) - n²(O)`, with `#E[n](K̄) = n²` in
     characteristic 0.
   - This is the standard divisor of the odd division polynomial `ψ_n(P)`.
3. ***Constancy.***
   - `G(t) = F_n / ψ_n(P(u))` is analytic and zero-free on `C_K^*` and invariant under `t ↦ q t`.
   - A zero-free Laurent series on `C_K^*` is a monomial `c t^k`, by the Newton polygon /
     Weierstrass preparation on annuli.
   - `q`-invariance forces `k = 0`, so `G` is a constant `c`.
4. ***`c = 1` (normalization).***
   - Near `t = 1`, the `m = 0` terms of Tate's series dominate: `X_q(t) = (t-1)^(-2)(1 + O(t-1))`
     and `Y_q(t) = -(t-1)^(-3)(1 + O(t-1))`. So the standard parameter `s = -X/Y` satisfies
     `s = (t-1)(1 + O(t-1))`.
   - On the division-polynomial side: for odd `n`, `ψ_n(P) = preΨ_n(X)` (`psi_odd_eval_on_curve`),
     with leading coefficient `n` and degree `(n²-1)/2` (`leadingCoeff_preΨ_odd`,
     `natDegree_preΨ_odd`). Hence `ψ_n(P) = n s^(-(n²-1))(1 + O(s))`. This is the leading Laurent
     coefficient `(-1)^(n-1)n = n`.
   - On the theta side: `σ(u)/(t-1) → 1` as `u → 1`, by continuity of `Π_q` at 1 and `Π_q(1) = C_q²`
     (both proved), or equivalently by `D_q'(1) = C_q³`. Likewise `σ(u^n)/(t^n - 1) → 1`. So
     `F_n = n (t-1)^(-(n²-1))(1 + o(1))`.
   - Comparing the two expansions gives `c = 1`.
5. ***Multiplied form.*** The only division used is by `H_q(u)`, which is nonzero exactly when
   `t ∉ q^ℤ`, i.e. when `P(u)` is affine. So `C_q^(3(n²-1)) H_q(u^n) = ψ_n(P(u)) H_q(u)^(n²)`
   holds for every such `u`. That includes `‖u‖ = 1` and the points with `nP(u) = O`, where both
   sides are `0`.

**Unformalized inputs (APIs not in Mathlib).**

* (a) Tate's parametrization: the definitions of `a₄(q), a₆(q), X_q, Y_q`, that `P(u)` lies on
  `E_q`, and the group isomorphism `K̄^*/q^ℤ ≅ E_q(K̄)`.
* (b) Zero-free `q`-periodic analytic functions on `C_K^*` are constant.
* (c) The divisor of `ψ_n`.
* (d) The local expansions of `X_q` and `Y_q` at `t = 1`.
* (e) Order-of-vanishing statements (multiplicities).

Every scalar normalization entering the comparison is machine-checked. This includes
`D_q'(1) = C_q³`, the product forms of `H` and `D`, the automorphy factors, and the leading
coefficient and degree of the standard odd `ψ_n` (with `ψ₁ = 1`, `ψ₂ = 2Y + a₁X + a₃` and Mathlib's
standard recurrences).

## Scope boundary

This establishes no original canonical source action and no cover, model or frame identification.
It does not establish all-`N` class `E` or `hJoint`; those require their actual maps. It does not
touch the formal Laurent injectivity, Weierstrass ring-relation or integral-section tasks.
