# Picard Iteration XL-E: uniform wild good reduction at 3 and exact Hodge index

**Date:** 2026-10-09. **Repository baseline:** `ChangweiZhou/arithmetic-cohomology`, branch `codex/parshin-ramification`, commit `6c001800b01c2c1cac1692be222de809d771453f`. **Status:** new mathematical proof, independently checked exact polynomial certificates; NOT yet a new Lean kernel proof or a new GitHub commit.

## Theorem 1 (fixed-field potential good reduction)

Let `t ∈ Z_3^×` and let `C_t/Q_3` be the smooth plane quartic `y³=x⁴+x+t`. Set `α³=2`, `λ⁸=3`, and `L=Q_3(α,λ)`. Then `L/Q_3` is totally ramified of degree 24. Every `C_t` has good reduction over `L`. Indeed, there is a smooth plane quartic over `O_L` with generic fibre isomorphic to `C_t` and geometric special fibre

`W³ T + W T³ − X⁴ = 0`

in characteristic 3. Consequently the **normalized stable discriminant contribution** `D_3^st(C_t)=0` for every `t ∈ Z_3^×`. This statement concerns the stable-node-thickness discriminant, not the Artin conductor or the ground-field different.

### Proof: one finite extension for every parameter

`Z_3^×/(Z_3^×)^3` is cyclic of order 3 represented by `1,2,4`. The cube subgroup consists of the units congruent to `±1 mod 9`; the converse follows by Hensel applied to `(1+3q)^3=1+9(q+3q²+3q³)`, whose auxiliary derivative is 1 modulo 3. Since `1,2,4` and their negatives exhaust `(Z/9Z)^×`, any `t` can be written `2^k b³`, `k=0,1,2`, `b ∈ Z_3^×`. Choose `a=α^k b ∈ O_L^×`, so `a³=t`.

`α+1` satisfies the Eisenstein polynomial `U³−3U²+3U−3`; `λ` satisfies the Eisenstein polynomial `V⁸−3`. Thus the two totally ramified degrees are 3 and 8, the compositum has degree 24 (coprime degrees), and its ramification index is 24.

Take `c∈{1,-1}` with `t≡c mod3`. Since `a≡c` in the residue field, the identity

`(a−c)³ = t−c−3ac(a−c)`

shows `v_3(a−c) ≥ 1/3`: both terms on the right have `v_3≥1`. Moreover `a+c` is a unit, hence `v_3(1−a²) ≥ 1/3 > v_3(λ)=1/8`. In particular `(1−a²)/λ ∈ m_L`.

Use the invertible generic-fibre substitution

`x = −1 + λ³ X`,  `y = a + λ⁴ W − λ³ X`.

Since `λ⁸=3`, the original defining equation divided by `λ¹²` is exactly

```
P_t(X,W) = W³ − X⁴ + a² W + ((1−a²)/λ) X
         + λ²(a−2)X² − 2aλ³ XW + aλ⁴ W²
         + λ⁵ X³ + λ⁶ X²W − λ⁷ XW².
```

Every coefficient is integral. The projective homogenization has mod-maximal-ideal reduction

`F̄ = W³ T + W T³ − X⁴`.

Its partial derivatives in characteristic 3 are `−X³`, `T³`, and `W³`; no common nonzero projective solution exists. Thus the projective quartic is smooth, proper and flat over `O_L`, and has genus `(4−1)(4−2)/2=3`. Good reduction and `D_3^st=0` follow. QED.

**Scope:** `3∤t` is essential to the given proof. When `3|t`, the coefficient `a²` need not reduce to 1, and this particular smooth model is unavailable.

## Theorem 2 (exact normalized 3-adic Hodge index)

Let

`ω₁=dx/y²`, `ω₂=x dx/y²`, `ω₃=dx/y`

be the original generic-fibre differential frame. Let the smooth new plane quartic be `P_t=0`; its adjunction basis is

`ν₀=dX/P_W`, `ν₁=X dX/P_W`, `ν₂=W dX/P_W`.

Because `P_t=λ^(−12)(y³−x⁴−x−t)`, the chain rule gives

`P_W = λ^(−12) 3 y² λ⁴ = y²`  (using `λ⁸=3`).

Thus **as actual generic-fibre differentials**,

```
ω₁ = λ³ ν₀,
ω₂ = −λ³ ν₀ + λ⁶ ν₁,
ω₃ = aλ³ ν₀ − λ⁶ ν₁ + λ⁷ ν₂.
```

The transition matrix has determinant

`λ³ · λ⁶ · λ⁷ = λ¹⁶ = 9`.

By adjunction for a smooth family of plane quartics, `ν₀,ν₁,ν₂` form an `O_L`-basis of the Hodge lattice. Therefore

`ω₁∧ω₂∧ω₃ = 9(ν₀∧ν₁∧ν₂)`

and the **normalized order of the original determinant frame at 3 is exactly +2**. Accordingly, the contribution to its Arakelov degree is **`+2 log 3`** in the usual degree convention `deg(Λ)=sum(ord_p(s) log p)−log∥s∥∞`. It is independent of `t` on `Z_3^×`.

This is an equality of the actual Hodge lattices on the explicitly smooth local model, not a speculative local basis comparison. It still requires a Lean implementation of plane-curve adjunction / global Hodge pushforward for end-to-end certification.

## Independent discriminant / modular form consistency check

The projective linear change from `(X,W,T)` to `(x,y,T)` has determinant `λ⁷`. The quartic equation is then multiplied by `λ^(−12)`. In the standard ternary-quartic discriminant convention (degree 27 in coefficients, GL₃ weight 36),

`Disc(P_t^hom) = λ^(−12·27 + 7·36) Disc(F_old) = λ^(−72) Disc(F_old)`.

Bouw–Koutsianas–Sijsling–Wewers establish the Picard plane-quartic discriminant identity (in the stated normalization)

`Disc(F_old) = −3⁹(256t³−27)²`.

Since `3⁹=λ⁷²`, this gives

`Disc(P_t^hom)=−(256t³−27)²`,

which is a 3-adic unit for `3∤t`. This exactly corroborates smooth reduction. Furthermore, the original plane-residue Hodge frame is `ρ_i=ω_i/3`, so `ρ₀∧ρ₁∧ρ₂=(1/3)(ν₀∧ν₁∧ν₂)`. Hence the *coordinate-invariant* discriminant section

`Disc(F_old)(ρ₀∧ρ₁∧ρ₂)^9`

matches

`Disc(P_t^hom)(ν₀∧ν₁∧ν₂)^9`

without a parameter-dependent factor. The powers 9 (plane discriminant) and 2 (Hodge index) compensate exactly. This is a consistency check for the Teichmüller `χ₉` interpretation, not a new formalization of the global modular-form theorem.

## Corollary (A1 arithmetic saturation, conditional only on the previously described tame comparison)

Let `t→+∞` through integers `3∤t`, and `Δ_t=256t³−27`. At `p=2`, the original plane quartic has smooth reduction (its x-partial is a unit on the affine chart, and the point at infinity is smooth). At `p=3`, the new model proves potential good reduction with Hodge order `+2`. For `p≥5`, the previous tame stable-model / Hodge calculation predicts, and the paper-level chart argument supports,

`D_p^st=(v_p(Δ_t)/6)log p`, `ord_p(ω₁∧ω₂∧ω₃)=−v_p(Δ_t)/6`.

Assuming the last **tame model and global sheaf identification** are justified, we get

`D_fin^st=(1/6)log Δ_t`

and, by the Faltings metric of the determinant frame,

`h_F(C_t)=(2/3)log t−(1/6)log Δ_t+2log3+A(t)+C₀`,

where `A(t)` is the negative logarithm of the determinant L² norm for the rescaled complex family `Y³=X⁴+1+t^(−3/4)X`; it converges to a finite constant as `t→∞`. The complex Faltings delta invariant also converges because the rescaled family has a smooth limit.

The arithmetic Noether formula therefore yields

`W(C_t)−3(D_fin^st(C_t)+δ_F(C_t)) = 8log t−(8/3)log Δ_t+24log3+12A(t)−4δ_F(C_t)+C`,

and the right-hand side has a **finite limit**: `8log t−(8/3)log Δ_t=−(8/3)log(256−27/t³)`.

In particular the intrinsic coefficient-3 diagnostic is asymptotically saturated, and its defect is not merely `O(1)` but convergent. This remains a paper-level **conditional corollary** until the p≥5 proper stable model and Hodge sheaf are certified, and the exact metric/Noether conventions are fixed. Nothing here proves or refutes Parshin's original inequality with the number-field discriminant term.

## Crucial distinctions

* `D_3^st=0` does **not** imply the Artin conductor at 3 vanishes. Curves over `Q` in this Picard class generally have bad reduction at 3 before wild base extension; cf. Börner–Bouw–Wewers (2017), Bouw et al. (2020).
* The fixed local field `L` is not a fixed **global** number field containing cube roots of all integer `t`. Global field-discriminant costs remain material for Parshin's original inequality.
* The `+2 log3` local Hodge correction is constant across `3∤t`; it cannot produce unbounded `log log t` errors.
* The source of the theorem is elementary coefficient algebra, the residue-field Jacobian criterion, and smooth-plane adjunction. The exact checks in `verify_xle.py` supplement but do not replace these arguments.

## Suggested next certification (not a request for another round of open-ended experimentation)

1. Formalize the unit-cube quotient modulo 9 and the valuation bound `v_3(1−a²)≥1/3` over the fixed extension.
2. Formalize the coordinate identity modulo `λ⁸=3` and construct the actual projective quartic `P_t^hom` as a scheme over `O_L`.
3. Verify the characteristic-three Jacobian criterion and smoothness, then prove Hodge basis by plane-quartic adjunction and the exact determinant `λ¹⁶=9`.
4. Transport the result into the original Hodge / stable-discriminant interfaces; finish the existing p≥5 global proper stable model and metric comparisons.

## Sources

* Bouw, Koutsianas, Sijsling, Wewers, *Conductor and discriminant of Picard curves*, J. London Math. Soc. 102 (2020), 368–404. DOI: 10.1112/jlms.12323.
* Börner, Bouw, Wewers, *Picard curves with small conductor*, 2017, arXiv:1701.01986.
* `codex/parshin-ramification` commit `6c001800b01c2c1cac1692be222de809d771453f` and its `docs/Parshin/PICARD_XLD_2026-10-09.txt` scope note.
