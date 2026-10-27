# Round 2, Part 4 (finish): odd Tate division multiplication

New file: `RequestProject/Round2OddDivisionFinish.lean`, namespace
`GateAKernels.Round2.OddDivisionFinish`. All earlier files and the toolchain are unchanged.

## Versions, build, axioms, hash

* Lean **4.28.0** (`leanprover/lean4:v4.28.0`). Mathlib tag `v4.28.0`, commit
  `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. This is **not** your 4.32 pin, so the file needs a
  separate 4.32 check.
* `lake build RequestProject.Round2OddDivisionFinish` succeeds with no errors and no warnings.
  The module's imports are `Mathlib` and `RequestProject.Round2Division`; the latter brings in
  `GateATask1`, `ThetaTripleProduct`, `ThetaDuplication` and `DivisionThetaMultiplication`.
* The file contains no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.
* `#print axioms` reports exactly `[propext, Classical.choice, Quot.sound]` for each of:
  `odd_multiplication`, `mult_generic_odd`, `mult_generic_even`, `tate_psi3`, `tate_psi4`,
  `Wn_four_eq_mul`, `Wn_eq_normEDS`, `Wn_eq_normEDS_psi`, `generic_compl_countable`,
  `odd_multiplication_norm_one`, `odd_psi_eq_zero_of_torsion`, `odd_multiplication_two_torsion`,
  `chart_value_odd_multiplication`, `chart_value_odd_multiplication_tau`.
* SHA256 of `RequestProject/Round2OddDivisionFinish.lean`:
  `ac25e32f77c2e231b7c1436350d42c2e32a8859e67265b73f70f995c3bff1d56`.

## Fixed objects (reused, nothing redefined)

* `θ_q(z) = Σ q^(m(m+1)/2) z^m` is `Task1.theta`. `H_q(u) = u θ_q(-u²)` is `thetaOdd`.
  `C_q = Π(1-q^k)` is `euler`.
* The literal `X_q`, `Y_q` series are `Round2.Division.Xq` and `Yq`.
* `sPow k q = Σ_{n≥1} n^k qⁿ/(1-qⁿ)`, `a4q = -5 s₃`, `a6q = -(5 s₃ + 7 s₅)/12`.
* `tateCurve q` is Mathlib's `WeierstrassCurve` with `a₁ = 1`, `a₂ = a₃ = 0`, `a₄ = a4q q`,
  `a₆ = a6q q`. There is no short-model substitution.
* `ψ_n` is Mathlib's literal `WeierstrassCurve.ψ`: `ψ₁ = 1`, `ψ₂ = 2Y + a₁X + a₃` (here `2Y + X`),
  `ψ₃ = Ψ₃`, `ψ₄ = preΨ₄·ψ₂`, defined by the normalized EDS recurrences. It is never a theta quotient.
* The normalized sequence is `W_n(u) = C_q^(3(n²-1)) H_q(uⁿ)/H_q(u)^(n²)` (`Wn`). The file writes
  it as `(C_q³/H_q(u))^(n²) H_q(uⁿ)/C_q³`, and `Wn_mul` / `Wn_eq_div` prove the two forms agree.

## Exact assumptions

Every theorem assumes: `K` is a complete, nontrivially normed, ultrametric field, `q ≠ 0`, `‖q‖ < 1`,
and `T : TateInputs q`. The structure `TateInputs q` contains only the local Tate-library facts,
exposed so you can bind them locally:

* `P : K → (tateCurve q).toAffine.Point`, the parametrization into Mathlib's group of points;
* `P_mul : s ≠ 0 → t ≠ 0 → P (s*t) = P s + P t` (the group law);
* `P_coord`: for `t ≠ 0` with `q^m t ≠ 1` for all `m`, `P t` is the affine point
  `(X_q t, Y_q t)` with a nonsingularity proof (this includes the Weierstrass equation);
* `difference : DifferenceLemma q`, the supplied difference lemma that is already bound locally.

None of these fields is a division or multiplication identity. There is no `ψ₂ ≠ 0` assumption,
no non-torsion assumption at the final point, and no density assumption.

Three of the facts you listed turned out not to be needed and are **not** assumed: `P(1) = 0`,
`ker P = q^ℤ`, and continuity of `Y_q`. Continuity of `X_q` comes from the existing `hasDerivAt_Xq`.
`Y_q` drops out because odd `ψ_n` equals `preΨ_n(x)` on the curve
(`psi_odd_eval_on_curve`).

Characteristic 0 is assumed (`[CharZero K]`) only where it is used: in the `u² = -1` corollary
(to show `-1 ∉ q^ℤ`) and in the chart consumer (`2 ≠ 0` for `chart_point_affine`). The main
theorem does not need it.

## What is proved (all formal Lean results)

1. **Step 1.** `tate_psi3`: `Ψ₃(X_q t) = (2Y_q t + X_q t)² (X_q t - X_q(t²))` for `t, t² ∉ q^ℤ`.
   The proof takes `P(t²) = P(t) + P(t)`, applies Mathlib's doubling coordinates
   (`add_self_of_Y_ne`, `slope_of_Y_ne`), and uses the general field identity `doubling_psi3`,
   which holds for any Weierstrass curve. A point of order 2 is impossible here, because then
   `2P = 0` would contradict `P(t²)` being affine.
   `Wn_three_eq` then combines this with the proved `W3_formula` (no new `W₃` assumption) to give
   `W₃ = ψ₃(P_u)`.
2. **Step 2.**
   * `Wn_four_eq_mul`: `W₄(u) = W₂(u²) W₂(u)⁴`, by pure algebra.
   * `tate_psi4`: `ψ₂(P_{t²}) ψ₂(P_t)⁴ = preΨ₄(X_q t) ψ₂(P_t)`, i.e. `ψ₄(P) = ψ₂(2P)ψ₂(P)⁴`.
     It follows from the general identity `doubling_psi4` (`ψ₂³·ψ₂(2P) = preΨ₄(x)`, denominators
     cleared).
   * `Wn_two_eq`: `W₂ = -ψ₂`.
   * `Wn_four_eq`: `W₄ = -ψ₂·preΨ₄ = -ψ₄`.
   The signs are kept. `mult_generic_even` records the even case as
   `C^(3(n²-1))H(uⁿ) = -ψ_n(P_u)H(u)^(n²)`, i.e. `W_n = ψ_n(-P_u)`.
3. **Step 3.** Write `generic q` for the set of `u ≠ 0` with `u^(2k) ∉ q^ℤ` for every `k ≥ 1`.
   * `ellnet_pow` specializes the proved `three_term_H` to
     `H_{i+j}H_{i-j}H_1² = H_{i+1}H_{i-1}H_j² - H_{j+1}H_{j-1}H_i²`.
   * `Wn_odd` / `Wn_even` give the normalized recurrences for `W`, with the same form as Mathlib's
     `normEDS_odd` and `normEDS_even`.
   * `Wn_eq_normEDS` proves uniqueness from `W₁ = 1, W₂, W₃, W₄`, using `W₂ ≠ 0` on the generic set
     and Mathlib's `normEDSRec` induction.
   * `Wn_eq_normEDS_psi`: `W_n = normEDS(-ψ₂, Ψ₃(x), preΨ₄(x))(n)`.
   * `tate_psi_eval`: the literal `ψ_n(x, y) = normEDS(2y + x, Ψ₃(x), preΨ₄(x))(n)`.
   * `normEDS_neg_odd`: for odd `n` the sign of `b` drops out.
   Together these give `mult_generic_odd`.
4. **Step 4 (extension).**
   * `generic_compl_countable`: the complement of the generic set lies in
     `{0} ∪ ⋃_{k,m} nthRoots(2(k+1), q^(-m))`, a countable union of finite sets.
   * `generic_dense`: the generic set is dense, by Mathlib's `Set.Countable.dense_compl` (in a
     complete nontrivially normed field the complement of a countable set is dense).
   * In `odd_multiplication`, `f(v) = C^(3(n²-1))H(vⁿ) - preΨ_n(X_q(v²))H(v)^(n²)` is continuous
     at `u`. This uses `continuousAt_theta`, `hasDerivAt_Xq` and polynomial continuity. `f` vanishes
     on the dense generic set, so `f(u) = 0`.

**FINAL** `odd_multiplication`: for every odd `n` (so `n ≥ 1`) and every `u` with
`q^m u² ≠ 1` for all `m ∈ ℤ`,

    euler q ^ (3*(n^2-1)) * thetaOdd q (u^n)
      = ((tateCurve q).ψ n).evalEval (Xq q (u^2)) (Yq q (u^2)) * thetaOdd q u ^ (n^2).

The case `u = 0` is handled directly, since both sides are 0.

**Special cases.**
* `odd_multiplication_norm_one`: the case `‖u‖ = 1`, `u² ≠ 1`.
* `odd_psi_eq_zero_of_torsion`: if `nP_u = 0`, i.e. `u^(2n) ∈ q^ℤ`, then `ψ_n(P_u) = 0`.
* `odd_multiplication_two_torsion`: at `u² = -1` (char 0), `ψ₂(P_u) = 0` **and** the odd identity
  holds for every odd `n`. This is the original nonzero 2-torsion common-zero point, and it confirms
  that no `ψ₂ ≠ 0` condition is used.

**Original consumer.** `chart_value_odd_multiplication` keeps the original data:
`r^(2ℓ) = z^(2ℓ) = q`, `τ² = -1`, `ℓ` odd, `v_j = τ^ℓ z^j`, `x_j = v_j/r^j`,
`P_j = (X_q(v_j²), Y_q(v_j²))`. It proves the multiplication identity at `v_j`; this is no longer a
hypothesis. It then derives both chart-value forms:
`(-1)^j p^(-j²)(v_j^ℓ)^(2j)ψ_ℓ(P_j)H(v_j)^(ℓ²)` and `p^(j²)ψ_ℓ(P_j)H(v_j)^(ℓ²)`, with `p = r^ℓ`.

`chart_value_odd_multiplication_tau` keeps the residual `q^j` and the half-period sign
`ε^j = (r^ℓ/z^ℓ)^j`. Its separately derived frame correction `hcorr` remains an explicit input; it
is not a multiplication premise.

Nowhere does the file use `r = z`, `P(x_j) = P_j`, or drop a factor.

## Written mathematics versus formal kernels

Everything listed above is checked in Lean. The only material that is not proved in this file is
what `TateInputs` packages: the Tate parametrization facts and the difference lemma. You said these
are established in your local pinned Tate library. Here they are explicit structure fields, not
derived.

## Not covered

* The even multiplication identity is proved only on the generic set (`mult_generic_even`); it is
  not extended to all `u² ∉ q^ℤ`. That extension was not requested, and it would need continuity of
  `Y_q`.
* No canonical original `E`, hJoint, sheaf gluing, or Gate A closure follows from this analytic
  identity.
