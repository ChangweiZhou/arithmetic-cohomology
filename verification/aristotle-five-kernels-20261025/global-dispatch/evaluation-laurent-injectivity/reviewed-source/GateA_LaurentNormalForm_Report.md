# Formal Laurent normal form, injectivity, and the ring-level Tate Weierstrass relation

Scope: a new, separate kernel. It does **not** reprove local chart contraction, coefficient
boundedness or integral scaling, completion-limit existence or evaluation-limit arguments; those
are used only as the stated inputs. It makes no claim about a deck action, covering sheets,
line frames, monodromy, a canonical `E`, a native marked fibre, or `hJoint`.

The report keeps three layers apart:

* **[F]** formal Lean, compiled, with no `sorry`;
* **[M]** written mathematical proof, not formalized;
* **[R]** remaining theorem, isolated and **not** machine-checked.

## 0. Versions and audit

* Compiler: Lean `4.28.0` (commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`). Mathlib tag
  `v4.28.0`, commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
* **Not checked under Lean/Mathlib 4.32.** Only 4.28 is available here. Mathlib names that may
  move include `AdicCompletion.*`, `IsLocalizedModule.map_injective`,
  `IsLocalization.Away.of_associated`, `MvPolynomial.basisMonomials` and
  `LaurentPolynomial.single_eq_C_mul_T`.
* Files, namespaces, exact imports and SHA256:

| file | namespace | imports | SHA256 |
|---|---|---|---|
| `RequestProject/LaurentNormalForm.lean` (288 lines) | `GateAKernels.LaurentNormalForm` | `Mathlib` | `796a695209b4b45b32ef04ba9e49319dcf1f43a15473e623316ee51e1841e24c` |
| `RequestProject/LaurentCompletion.lean` (337 lines) | `GateAKernels.LaurentNormalForm` | `RequestProject.LaurentNormalForm` | `207eb17b4ee4c96caae1127e0b267ab9e7540b6a60b58c5120579376fffa7a86` |
| `RequestProject/TateRingRelation.lean` (227 lines) | `GateAKernels.TateRing` | `RequestProject.TateFractionMorphism`, `Mathlib` | `97b88487a6341a1562b5dcf4c1b3a890b6b0cef65dfc65baebfb43b0aaa8e38b` |
| `RequestProject/TateFractionMorphism.lean` (unchanged earlier kernel; dependency) | `GateAKernels.TateFraction` | (see file) | `82fd2c163aff006887f769853041262dc26b6feca330cbe94918a87051c2e8b9` |

* Build: `lake build RequestProject.LaurentNormalForm RequestProject.LaurentCompletion
  RequestProject.TateRingRelation` reports `Build completed successfully`, with no errors and
  no warnings. The three files contain no `sorry`, `admit`, `axiom`, `unsafe` or
  `implemented_by`.
* `#print axioms`: every exported declaration listed in §1 and §3 depends only on
  `[propext, Classical.choice, Quot.sound]`. The exception is `isUnit_theta_iff`, which depends
  only on `[propext, Quot.sound]`.

## 1. [F] TASK 1: what is machine-checked

Notation. `R` is any commutative ring, `Q : R` and `S_Q = R[x,y]/(xy − Q)` (`x = X 0`,
`y = X 1`). `I` is an ideal of `R`, and `Â = S_Q^∧_I` is Mathlib's `AdicCompletion I S_Q`
(the completion as an `R`-module).

### 1.1 Polynomial level (`LaurentNormalForm.lean`; all of it holds for every `Q`)

* `coord : R[x,y] →ₗ (ℤ →₀ R)`, `x^i y^j ↦ Q^{min(i,j)}·e_{i−j}`, and
  `nf : (ℤ →₀ R) →ₗ R[x,y]`, `a ↦ Σ_{n≥0} aₙxⁿ + Σ_{m≥1} a₋ₘyᵐ`.
* `coord_mul_rel`: `coord (p·(xy − Q)) = 0`. `coord_nf`: `coord ∘ nf = id`.
  `mk_nf_coord`: `p ≡ nf(coord p) mod (xy − Q)`.
* **`nfEquiv : (ℤ →₀ R) ≃ₗ[R] S_Q`**: `S_Q` is free with basis `{xⁿ}_{n≥0} ∪ {yᵐ}_{m≥1}`, and
  the inverse is induced by `coord`. `nf_injective_mod`: the normal form is unique.
  `coord_map`: everything is natural in ring maps `R → R'`, for example `R → R/Iᵏ`.
* `toLaurent : R[x,y] →ₐ R[T,T⁻¹]`, `x ↦ T`, `y ↦ Q·T⁻¹`.
  * `toLaurent_monomial`: `x^i y^j ↦ Q^j T^{i−j}`.
  * **`toLaurent_coeff_eq_sum`**: coefficient `n` is `Σ_{i−j=n} c_{ij} Q^j`, i.e.
    `Σ_{j ≥ max(0,−n)} c_{n+j,j} Q^j`.
  * **`toLaurent_apply_eq`**: coefficient `n` is `Q^{max(0,−n)} · coord(p)ₙ`.
* **`ker_toLaurent`**: if `Q` is a nonzerodivisor, `ker(toLaurent) = (xy − Q)`.
  `toLaurent_quot_injective` is the same statement for the induced map on `S_Q`.

### 1.2 Completed level (`LaurentCompletion.lean`)

* **`finsupp_coords_injective`**: an element of `(ι →₀ R)^∧_I` all of whose coordinates vanish
  is `0`. This holds for any `R` and `I`.
* `nullSeq I ι`: the families `c : ι → R` such that, for every `k`, only finitely many `cᵢ` lie
  outside `Iᵏ` (`I`-adically null).
* With `[IsAdicComplete I R]`:
  * **`nullEquiv : (ι →₀ R)^∧_I ≃ₗ[R] nullSeq I ι`**, given by the coordinates. Surjectivity
    is proved by explicit truncations `trunc`/`truncSeq`.
  * **`normalFormHat : Â ≃ₗ[R] nullSeq I ℤ`**: the completed normal form, valid for every `Q`.
    `normalFormHat_of`: on the class of a polynomial it is `coord`.
  * **`laurentHat : Â →ₗ[R] (ℤ → R)`**, with `laurentHat x n = Q^{max(0,−n)} · (normalFormHat x)ₙ`.
  * **`laurentHat_of`**: it extends `x ↦ T`, `y ↦ QT⁻¹` on polynomials.
  * **`laurentHat_injective`**: injective whenever `Q ∈ R⁰`.
  * **`range_laurentHat`**: the image is exactly `{a | ∃ b null, aₙ = Q^{max(0,−n)} bₙ}`.
  * **`laurentHatK_injective`**: after inverting `r` (module localization at powers of `r`,
    inverted only after completing), `Φ_K` is injective.
  * **`exists_laurentHat_eq_Q_mul_theta`** (needs `Q ∈ I`): the family `Q·(−1)ⁿQ^{n(n+1)/2}`
    is a Laurent image from `Â`. So `Θ = Φ_K^{-1}(θ_Q(−u))` exists in `A_K` with `Q·Θ ∈ A`.
  * **`isUnit_of_theta_mem_range`**: the θ family itself is integral only if `Q` is a unit. Its
    `T⁻¹` coefficient is `−1`, while integrality requires it to be divisible by `Q`. Hence
    `Θ ∉ A` in our setting, and `Q·Θ ∈ A` is the correct integral statement.

## 2. [M] TASK 1: precise mathematical proof (not formalized)

Setting. `R` is the complete DVR, `I = (π)`, `r ∈ I∖{0}`, `Q = rᵉ`, and `(r) = I^s` with
`s = ord(r) ≥ 1`, so the `r`-adic and `I`-adic topologies agree. `R<x,y>` is the `I`-adic
completion of `R[x,y]`, i.e. the restricted series `Σ c_{ij}xⁱyʲ` with `c_{ij} → 0`.

**(a) `A = R<x,y>/(xy−Q)` is the completion of `S_Q`.** `R[x,y]` is noetherian and `S_Q` is a
finite `R[x,y]`-module. So `R<x,y> ⊗_{R[x,y]} S_Q ≅ S_Q^∧`, and this is
`R<x,y>/(xy−Q)R<x,y>`. `R<x,y>` is noetherian and `I`-adically complete, so every ideal is
closed (Krull/Artin–Rees). In particular `(xy−Q)R<x,y>` is the closed ideal, and
`A = lim_k S_Q/IᵏS_Q`. Since `(I S_Q)ᵏ = Iᵏ S_Q`, the ring completion and Mathlib's
`R`-module completion `AdicCompletion I S_Q` coincide. This is the **only** identification
between the user's `A` and the Lean `Â`. Noetherian closedness is used exactly here.

**(b) Normal form.** By [F] `nfEquiv`, applied over each `R/Iᵏ` and natural in `k`
(`coord_map`), `S_Q/IᵏS_Q ≅ ⊕_{ℤ} R/Iᵏ`. Taking the limit gives
`A ≅ {b : ℤ → R I-adically null}` ([F] `normalFormHat`), and I-adically null means
`|bₙ| → 0`. No Laurent normal form or uniqueness is assumed: both are proved, the latter by
`coord`.

**(c) Coefficient map, convergence, continuity.** For `f = Σ c_{ij}xⁱyʲ ∈ R<x,y>` the
normal-form coordinates are:
* `bₙ = Σ_{j≥0} c_{n+j,j} Q^j` for `n ≥ 0`;
* `b₋ₘ = Σ_{i≥0} c_{i,i+m} Q^i` for `m ≥ 1`.

Hence the Laurent coefficients are `aₙ = Q^{max(0,−n)} bₙ = Σ_{j≥max(0,−n)} c_{n+j,j} Q^j`.
Each sum converges because its terms tend to `0`. We have `|bₙ| ≤ sup|c_{ij}|`, so the map is
1-Lipschitz and hence continuous. On polynomials it is [F] `toLaurent_coeff_eq_sum`, and the
general case follows by density and continuity. `bₙ → 0` as `|n| → ∞`: for each `k` only
finitely many `c_{ij}` lie outside `Iᵏ`.

**(d) Image `L_Q⁰` and isomorphism.** We have `‖a‖ = max(sup_{n≥0}|aₙ|, sup_{m≥1}|a₋ₘ/Qᵐ|) =
sup|bₙ|`, with the constant term counted once. So `L_Q⁰` is exactly
`{Q^{max(0,−n)}bₙ : b null, |bₙ| ≤ 1}` ([F] `range_laurentHat`). Hence `Φ : A → L_Q⁰` is
bijective, and it is isometric for the sup norm on normal-form coordinates.

**(e) `L_Q` as a ring by convergent convolution; `Φ` is multiplicative.** Write
`|a|_t = sup_n |aₙ| tⁿ` for `t ∈ {|Q|, 1}`. Then `‖a‖ = max(|a|_1, |a|_{|Q|})`: for `n = −m`,
`max(1, |Q|^{−m}) = |Q|^{−m}`, and for `n ≥ 0` it is `1`. `L_Q` is the set of `a` with
`|aₙ|tⁿ → 0` at both ends for both values of `t`.

Take `a, a' ∈ L_Q`. The terms of `(a*a')ₙ = Σ_k a_k a'_{n−k}` tend to `0` as `k → ±∞`.
* For `k → +∞`: `a_k → 0` and `|a'_{n−k}| ≤ |Q|^{k−n}‖a'‖` is bounded.
* For `k → −∞`: `|a_k| ≤ |Q|^{|k|}‖a‖` and `a'_{n−k} → 0`.

So the series converges. The nonarchimedean estimate `|a*a'|_t ≤ |a|_t|a'|_t` gives
`‖a*a'‖ ≤ ‖a‖‖a'‖` and membership of `a*a'` in `L_Q`. Associativity, commutativity and
distributivity follow by rearranging absolutely summable double series. So `L_Q` is a Banach
`K`-algebra and `L_Q⁰` is a subring.

On the dense subring (image of `R[x,y]`), `Φ` is the ring map `toLaurent` followed by the
inclusion `R[T,T⁻¹] ⊂ L_Q` (a finite convolution). Both multiplications are continuous and
`Φ` is continuous (`IᵏA ↦ {‖·‖ ≤ |π|ᵏ}`). Hence `Φ(fg) = Φ(f)Φ(g)`, and `Φ : A → L_Q⁰` is a
continuous ring isomorphism.

**(f) Kernel.** The kernel of `R<x,y> → L_Q⁰` is exactly the closed ideal `(xy−Q)`: this is (a)
plus [F] `laurentHat_injective`, using `Q ≠ 0`, i.e. `Q ∈ R⁰` in the domain `R`. Without
`Q ≠ 0`, the normal form still exists, but `aₙ = Q^{max(0,−n)}bₙ` loses the negative part.

**(g) Generic map.** `L_Q = L_Q⁰[1/r]`: if `|r|^N‖a‖ ≤ 1` then `r^N a ∈ L_Q⁰`. Localization
is exact, so `Φ_K : A_K = A[1/r] → L_Q` is injective ([F] `laurentHatK_injective`; the
ring-map form is [F] `awayMap_injective`) and surjective. Hence `Φ_K` is a `K`-algebra
isomorphism. `r` is inverted only after the formal sections exist; no completeness or
noetherian hypothesis is used for any other ring.

## 3. [F] TASK 2: what is machine-checked (`TateRingRelation.lean`)

* `ringRel a a₄ a₆ SX SY Θ := a·SY² + a·Θ·SX·SY − (SX³ + a₄a²·Θ⁴·SX + a₆a³·Θ⁶)`.
* **`ringRel_of_cubic`**: if `Y² + XY = X³ + a₄X + a₆`, then
  `ringRel(aXθ², aYθ³, θ) = 0`. The identity is `ringRel = a³θ⁶·(Y²+XY−X³−a₄X−a₆)`.
* **`ringRel_of_eval`** (TASK 2 relation inside `A_K`, conditional on [R]):
  * Hypotheses:
    * `Φ_K : A_K →ₐ[K] L` is injective;
    * `ev : L →ₐ[K] (U → K)` is **jointly injective** (`hev`);
    * `ev(Φ_K SX) = a·X·θ²`, `ev(Φ_K SY) = a·Y·θ³` and `ev(Φ_K Θ) = θ` on `U`;
    * the Tate cubic holds at every point of `U`.
  * Conclusion: `a·SY² + a·Θ·SX·SY = SX³ + a₄a²Θ⁴SX + a₆a³Θ⁶` in `A_K`.
  * `hev` is a **hypothesis**. It is exactly the analytic uniqueness theorem [R]. The ring
    relation itself is never assumed.
* **`tateMap`**: from `ringRel = 0`, the `K`-algebra map from
  `(tateCurve a₄ a₆).toAffine.CoordinateRing` (`Y² + XY = X³ + a₄X + a₆`) to
  `Localization.Away Θ`, with `X ↦ SX/(aΘ²)` and `Y ↦ SY/(aΘ³)` (`tateMap_x`, `tateMap_y`).
  * `tateMap_unique`: uniqueness.
  * `exists_tateMap_iff`: when `A_K → A_K[1/Θ]` is injective, such a map exists iff the
    relation holds.
  * Only `Θ` is inverted.
  * Supporting identity `clearing`: `a³Θ⁶ · cubic(SX/(aΘ²), SY/(aΘ³)) = ringRel` in
    `A_K[1/Θ]`.
* **`isUnit_theta_iff`**, **`away_theta_isLocalization_away_H`**: suppose `xy = Q`, `Q` and
  `C_Q` are units, and the exact identity `C_Q·H = −x·Θ` holds (sign, monomial `u ↦ x` and
  the constant `C_Q` all kept). Then `Θ` is a unit iff `H` is, and `A_K[1/Θ]` is also the
  localization away from `H`. So the generic open `Θ ≠ 0` is the cusp complement `H ≠ 0`, and
  no extra divisor is punctured.
* `awayMap_injective`: injectivity of a ring map passes to `A[1/r] → B[1/Φ r]`.

## 4. [M] TASK 2: derivation from TASK 1 and [R]

1. **Inputs (given).** `SX, SY ∈ A` with `Φ(SX) = a·bX` and `Φ(SY) = a·bY`, where
   `a = r^M` is the same for both. For every unit `u ∉ Q^ℤ`, the evaluations of `bX` and `bY`
   are `X_Q(u)θ_Q(−u)²` and `Y_Q(u)θ_Q(−u)³`.
2. **`Θ`.** The θ family `cₙ = (−1)ⁿQ^{n(n+1)/2}` lies in `L_Q`. Since `c₋ₘ/Qᵐ = ±Q^{m(m−3)/2}`,
   which tends to `0`, it lies in `L_Q` but not in `L_Q⁰` (`m = 1, 2` give `Q^{−1}`). We set
   `Θ := Φ_K^{-1}(c) ∈ A_K`. [F] `exists_laurentHat_eq_Q_mul_theta` gives `QΘ ∈ A`, and
   [F] `isUnit_of_theta_mem_range` gives `Θ ∉ A`. The normalization is unchanged.
3. **Evaluation is a ring map.** For `u ∈ K` with `|Q| ≤ |u| ≤ 1`, `ev_u(a) = Σ aₙuⁿ` converges
   because its terms `aₙuⁿ` tend to `0` at both ends (since `|Q| ≤ |u| ≤ 1`). It is multiplicative (Cauchy product of
   absolutely summable nonarchimedean series), so `ev : L_Q → (U → K)` is a `K`-algebra map.
   This holds at norm-1 points, including any common zero `u₀` off `Q^ℤ`; no strict expansion
   `1 < |u| < |Q|^{−1}` is used.
4. **Pointwise identity.** On `U` (all `K`-points of the closed annulus off `Q^ℤ`), [F]
   `ringRel_of_cubic` gives `ev(ringRel(aΦbX…))(u) = 0`.
5. **Uniqueness [R]** turns this into an identity in `L_Q`. [F] `ringRel_of_eval` together with
   the injectivity of `Φ_K` then gives the relation in `A_K`.
6. **Weierstrass map.** [F] `tateMap`. `Θ` is a nonzerodivisor because `L_Q` is a domain: if
   `gh = 0`, then by the zero-finiteness in [R] one of `g`, `h` has infinitely many zeros on
   `|u| = 1`, so it is `0`. Hence [F] `exists_tateMap_iff` applies.
7. **Comparison with `H`.** If `H ∈ A_K` with `C_Q·H(u) = −u·θ_Q(−u)` on `U`, then [R] and the
   injectivity of `Φ_K` give `C_Q·H = −x·Θ` in `A_K`, and [F] `isUnit_theta_iff` and
   `away_theta_isLocalization_away_H` apply. `x` is a unit in `A_K` because `xy = Q` is a unit
   of `K`. `C_Q = thetaProdFactor(−Q) ≠ 0` is kept.

## 5. [R] Remaining theorem (isolated, not machine-checked)

**Analytic uniqueness (AU).** Let `g ∈ L_Q` with `ev_u(g) = 0` for all `u ∈ R^×∖{1}`. In
particular this holds if `g` vanishes at all points of `U` of norm 1. Then `g = 0`.

*Written proof.*
1. `g ∈ K⟨T,T⁻¹⟩` because `|a₋ₘ| = |Q|ᵐ|b₋ₘ| → 0`.
2. Suppose `g ≠ 0` and scale so that `max|aₙ| = 1`. Let `n₁ ≤ n₂` be the extreme indices with
   `|aₙ| = 1`.
3. By the Weierstrass preparation theorem for `R⟨T,T⁻¹⟩` (cited as a standard theorem of
   rigid analysis, not formalized), `g = T^{n₁}·P(T)·E` with `P ∈ R[T]` of degree `n₂ − n₁`
   and `E` a unit of `R⟨T,T⁻¹⟩`.
4. So `g` has at most `n₂ − n₁` zeros with `|u| = 1`.
5. But `R^×∖{1} ⊇ (1+πR)∖{1}` is infinite (`R` is infinite in characteristic 0), and
   `Q^ℤ ∩ R^× = {1}`. This is a contradiction. ∎

In Lean, AU enters only as the explicit hypothesis `hev` of `ringRel_of_eval`. **TASK 2 is
therefore not claimed as machine-checked.** It is machine-checked conditionally on AU and on
the ring-structure facts of §2(e) and §4.3.

**Other unformalized parts.** All of these are written proofs in §2 and §4:
* the identification `R<x,y>/(xy−Q) ≅ AdicCompletion I S_Q` (noetherian closedness);
* the Banach-algebra structure of `L_Q` and the multiplicativity of `Φ` and `ev`;
* the equivalence "`I`-adically null ⇔ `|·| → 0`";
* the surjectivity of `Φ_K`.

The Lean `laurentHat` is `R`-linear. Its ring-map property is part of §2(e) and is not checked.

## 6. Boundary

* This is a kernel about `A = R<x,y>/(xy − Q)`, with `Q = rᵉ` the literal retained element
  (no root chosen), and the given sections `SX`, `SY`, `Θ`.
* The Tate coarse identity divisor is not identified with any separately prescribed source
  theta section.
* Nothing here concerns deck actions, covering sheets, line frames, monodromy, canonical `E`,
  native marked fibres or `hJoint`.
