# DRR normalization audit (S5-DRR-A)

**Status: mathematical audit, hand-derived and cross-checked against the supplied preprint source.
Nothing here is machine checked** (no Lean toolchain in this session; see
`docs/DRR_DETERMINANT_API_AUDIT.md`). Evidence tags: **[P]** supplied preprint
(arXiv 2509.05077v2, `DRR-arxiv.tex`, label given), **[T]** `zhou_arithmetic_cohomology.tex`,
**[S]** repository or Mathlib source, **[D]** derived below, **[M]** recalled, not checked.

Result in one line: **with the conventions of section 1 the exponent is `+6`**; the
introduction's `-6` in the preprint is inconsistent with the preprint's own detailed section and
with its own first-Chern-class formula; and, for the general arithmetic-surface setting, the formula
without the third factor `⟨c₂(T_π)⟩ = 𝒪(Δ_π)` is not the correct theorem (section 5).

> **Frozen target (project owner, after review of `4a73e6b`).**
> `λ_π(L)^{12} ≃ 𝒪(Δ_π) ⊗ ⟨ω_π,ω_π⟩ ⊗ ⟨L, L⊗ω_π^{-1}⟩^{6}`; for smooth `π`, `Δ_π = 0`.
> Authoritative statement of decisions: `docs/DRR_STAGE1_CONSTITUTION.md`.

---

## 1. Conventions, fixed once

| Id | Convention |
|---|---|
| C1 | Cohomological indexing. `P• = [P⁰ --d--> P¹]` sits in degrees `0, 1`. For a bounded complex `E•` of finite projective modules, `λ(E•) = ⊗ det(Eⁱ)^{(-1)^i}`. Hence `λ(P•) = det P⁰ ⊗ (det P¹)^∨`. |
| C2 | `det P := (Λ^r P, r)` is a **graded** line (rank `r`), with Koszul commutativity constraint. Its ungraded shadow is the class `[Λ^r P] ∈ Pic(𝓞_K)`. [P] §Virtual categories: "without the grading, `det` does not induce a functor of commutative Picard categories with values in `Pic(X)`". |
| C3 | Inverse line = dual line `M^∨ = Hom(M, 𝓞_K)`; the identification `M^∨ ⊗ M ≃ 𝓞_K` is evaluation (`Module.Invertible.linearEquiv`, [S] `PicardGroup.lean:84`). |
| C4 | Dual and shift. `(C^∨)^i = (C^{-i})^∨` and `(C[1])^i = C^{i+1}`. Then `det(C^∨) = det(C)^{-1}` and `det(C[1]) = det(C)^{-1}` ([D], section 4). |
| C5 | Duality input: `RHom_{𝓞_K}(Rπ_*L, 𝓞_K) ≃ Rπ_*(L^∨ ⊗ ω)[1]` with `ω = det T_π^∨`. This is [P] `eq:remainder-GD-2` with `d = n = 1`. |
| C6 | Deligne pairing, **norm convention**: for a relative effective Cartier divisor `D ⊂ X` finite flat over `S`, `⟨O(D), M⟩ := N_{D/S}(M|_D)` with `N_{D/S}(N) := det π_*N ⊗ (det π_*O_D)^{-1}`. Equivalently `c₁⟨L,M⟩ = π_*(c₁L · c₁M)` ([P] `eq:c1(L,M)`). |
| C7 | Determinant interpretation (Ducrot, [P] `eq:Ducrot-iso` for `n = 1`): `⟨L,M⟩ := λ((L-𝒪)⊗(M-𝒪)) = λ(L⊗M) ⊗ λ(L)^∨ ⊗ λ(M)^∨ ⊗ λ(𝒪)`. |
| C8 | `q(L) := λ(L) ⊗ λ(𝒪)^∨` and `b(L,M) := q(L⊗M) ⊗ q(L)^∨ ⊗ q(M)^∨` (the 4-term expression of C7). Written additively: `q(L+M) = q(L) + q(M) + b(L,M)`. |

C6 and C7 agree (section 2.1), which is what pins the sign of the pairing.

## 2. Deriving the exponent from the definitions

### 2.1 C7 = C6 [D]

Let `D ⊂ X` be finite flat over `S`. The exact sequence `0 → M → M(D) → M(D)|_D → 0` and
multiplicativity of `λ` give
`λ(M(D)) ≅ λ(M) ⊗ det π_*(M(D)|_D) = λ(M) ⊗ N_{D/S}(M(D)|_D) ⊗ det π_*O_D`
(`M(D)|_D` is a line bundle on a finite flat `S`-scheme, so `π_*` is projective in degree 0).
Taking `M = 𝒪`: `λ(𝒪(D)) = λ(𝒪) ⊗ N(𝒪(D)|_D) ⊗ det π_*O_D`. Then

`b(𝒪(D), M) = λ(M(D)) λ(M)^{-1} λ(𝒪(D))^{-1} λ(𝒪) = N(M(D)|_D) · N(𝒪(D)|_D)^{-1} = N(M|_D) = ⟨𝒪(D), M⟩`,

using multiplicativity of the norm functor. The `det π_*O_D` factors cancel. So the determinant
cross-effect is the Deligne pairing **with positive orientation** (`deg ⟨L,M⟩ = L·M`).

### 2.2 Quadratic algebra [D] (this is `relative_drr` in `Lattice/DeligneRR.lean`)

Assume `q(L+M) = q(L)+q(M)+b(L,M)` with `b` biadditive, `q(0)=0`, and the Serre symmetry
`q(ω-L) = q(L)` (from C5, section 4). Then:

1. `L = 0` in Serre: `q(ω) = q(0) = 0`.
2. `q(0) = q(L) + q(-L) + b(L,-L)` gives `q(-L) = -q(L) + b(L,L)`.
3. Serre at `L`: `q(L) = q(ω-L) = q(ω) + q(-L) + b(ω,-L) = -q(L) + b(L,L) - b(ω,L)`.

Hence `2 q(L) = b(L,L) - b(ω,L) = b(L, L-ω)`, i.e. **`λ(L-𝒪)^{⊗2} ≅ ⟨L, L⊗ω^{-1}⟩`** (VAR1), with the
sign inherited from C6/C7.

### 2.3 The twelfth power [D]

`12 q(L) = 6 · 2q(L) = 6 b(L, L-ω)`. If Mumford holds in the form `12 λ(𝒪) = b(ω,ω) + [Δ]`
(`[Δ] = 0` for smooth `π`, section 5), then

`12 λ(L) = 12 λ(𝒪) + 12 q(L) = b(ω,ω) + 6 b(L, L-ω) + [Δ]`,

that is `λ(L)^{12} ≅ ⟨ω,ω⟩ ⊗ ⟨L, L⊗ω^{-1}⟩^{+6} ⊗ 𝒪(Δ)` (VAR2). **The exponent is `+6`.** If one instead
used the inverse determinant `λ' = λ^{-1}`, every term flips together and the statement reads
`λ'^{12} ≅ ⟨ω,ω⟩^{-1} ⊗ ⟨L,Lω^{-1}⟩^{-6}`; the pair of exponents `(+1, -6)` printed in the
preprint's introduction is not such a global inversion.

### 2.4 Settling the preprint's `+6 / -6` discrepancy [P]

| Location | Exponent on `⟨L, L⊗ω^{-1}⟩` |
|---|---|
| Introduction, `eq:DeligneIsoCurvesintro` | `-6` |
| §6.1 "The Deligne–Riemann–Roch isomorphism for curves", `eq:DRRforcurvesgeneral` (smooth proper `f`) | `+6` |

Three internal checks decide it:

1. **Construction.** §6.1 builds the formula from (1) `λ(𝒪)^{12} ≅ ⟨ω,ω⟩` and (2)
   `λ(L-𝒪)^2 ≅ ⟨L, L⊗ω^{-1}⟩`. Raising (2) to the sixth power and multiplying by (1) gives `+6`.
2. **First Chern class.** The preprint's own `eq:c1(L,M)` (`c₁⟨L,M⟩ = f_*(c₁L·c₁M)`) and
   `eq:GRR-equality1` (`c₁λ_f(E) = f_*(ch(E) td(T_f))^{(1)}`) give, for a line bundle,
   `12 c₁λ(L) = f_*(6L² - 6L·ω + ω² + c₂(T_f))`, with `td₂ = (c₁² + c₂)/12`, `c₁(T_f) = -c₁(ω)`.
   Taking `c₁` of the introduction's formula would give `ω² - 6L(L-ω)`, contradicting this.
3. **Independent derivation** of sections 2.1–2.3.

All three give `+6`. We use **`+6`**. The introduction's display is a typographical or
orientation slip in the preprint.

### 2.5 Consistency with the project's own formal shadow [S]

`Lattice/DeligneRR.lean`: `relative_drr : 2 • q L = b L L - b ω L`, and `absolute_drr_degree :
12 * degL = 6 * LL - 6 * Lω + ωω + degΔ - d * logC` (hypothesis `12 degO = ωω + degΔ - d logC`).
Both use `+6`. The TeX ([T] lines 668–751) uses `+6` and carries `O(Δ_f)` in F.03. So the
manuscript, the formal shadow and this derivation agree; only the preprint's introduction
differs.

## 3. Graded versus ungraded determinant lines

* [P] defines `det E = (Λ^r E, r)` in the Picard category of **graded** line bundles (Koszul rule) and
  says that without the grading `det` is not a functor of commutative Picard categories. [P]
  §"Signs and rationalization" explains that after rationalisation signs disappear, and that
  Ducrot's isomorphism has a "delicate" sign control that is ignored there.
* Concrete source of the sign [D]: for `p₁..p_a ∈ P`, `q₁..q_b ∈ Q`,
  `p₁∧…∧p_a∧q₁∧…∧q_b = (-1)^{ab} q₁∧…∧q_b∧p₁∧…∧p_a`. So the two natural isomorphisms
  `det(P⊕Q) ≅ det P ⊗ det Q` and `≅ det Q ⊗ det P` differ by `(-1)^{ab}` relative to the swap.
* Mathlib fact [S]: for **ungraded** invertible `M`, `TensorProduct.comm R M M = refl`
  (`PicardGroup.lean:605`). So the sign lives entirely in the grading, not in `Pic`.
* A useful simplification [D]: the 4-term line `b(L,M)` has graded degree
  `χ(LM) - χ(L) - χ(M) + χ(𝒪) = 0` because `χ(L) = deg L + χ(𝒪)` on a fibre. So the **Deligne pairing
  is a degree-0 line and is insensitive to the grading.** `λ(L)` has degree `χ(L)`, but the final
  identities involve only `λ(L)^{12}` and `λ(L-𝒪)^2` (degrees `12χ(L)` and `2 deg L`), both even.

**Policy for the Lean statements.**
Level 0 (equations in `Pic(𝓞_K)` = `CommRing.Pic (𝓞 K)`): signs are irrelevant; this is a non-vacuous
statement because `Pic(𝓞_K) = Cl(K)` is finite but nontrivial. **It is necessary but not sufficient for
the final DRR endpoint**, which needs an actual canonical identification (equivalently, equality after a
genuinely canonical identification of the ambient `K`-lines). The canonical-sublattice device is a tool
for the determinant layer; it does not construct the generic-fibre identification that the Mumford step
requires (that is part of `MUM-glob`).
Level 1 (canonical isomorphisms): either carry the rank in the type and state coherence for the
Koszul constraint, or state "canonical up to the sign `(-1)^{...}`" with the exponent given. No
commutative diagram of ungraded isomorphisms may be claimed where a grading intervenes.

## 4. The duality shift, audited [D]

For a bounded complex `C` of finite projective modules:
`det(C^∨) = ⊗_i det((C^{-i})^∨)^{(-1)^i} = ⊗_j (det C^j)^{-(-1)^j} = det(C)^{-1}` (parity of `-j` equals
that of `j`), and `det(C[1]) = ⊗_i det(C^{i+1})^{(-1)^i} = det(C)^{-1}`.

For `P_L = [P⁰ → P¹]` (degrees 0,1): `P_L^∨ = [(P¹)^∨ → (P⁰)^∨]` in degrees `-1, 0`, and
`P_{L'}[1] = [P'⁰ → P'¹]` in degrees `-1, 0`. The chain-level GD1 is therefore a quasi-isomorphism
`(P¹)^∨ → P'⁰`, `(P⁰)^∨ → P'¹` with `L' = L^∨ ⊗ ω`. Check on cohomology:
`H^{-1}(P_L^∨) = ker((P¹)^∨ → (P⁰)^∨) = (H¹(L))^∨` and `H^{-1}(P_{L'}[1]) = H⁰(L')`: this is classical
Serre duality `H⁰(L^∨ω) ≅ H¹(L)^∨`; the torsion of `H¹(L)` appears as `Ext¹(H¹(L), 𝓞_K)` in degree 0.

Determinants: `det(P_L^∨) = det(P¹)·det(P⁰)^{-1} = λ(P_L)^{-1}` and
`det(P_{L'}[1]) = det(P'⁰)^{-1}·det(P'¹) = λ(P_{L'})^{-1}`. A quasi-isomorphism gives
`λ(L)^{-1} ≅ λ(L')^{-1}`, so

**`λ(L) ≅ λ(L^∨ ⊗ ω)`** (exponent `+1`), matching [P] `eq:GD-det`
(`λ_f(E^∨⊗ω)^{(-1)^n} ≃ λ_f(E)^{-1}`) and `thm:Groth-duality`
(`λ_f(E) ≃ λ_f(E^∨⊗ω)^{(-1)^{n+1}}`) at `n = 1`. This is the Serre symmetry `q(ω-L) = q(L)` used in 2.2.

Twisting remark [D]. For invertible `M`, `det(P ⊗ M) = det(P) ⊗ M^{⊗ rk P}` (because the swap on `M⊗M`
is the identity), so `λ(P• ⊗ M) = λ(P•) ⊗ M^{⊗ χ}` with `χ = rk P⁰ - rk P¹`. In particular the
codifferent version `RHom(P_L, d_K^{-1})` changes `λ` by `(d_K^{-1})^{χ(L)}`.

## 5. Scope of the Mumford factor, and the discriminant (where the uncorrected formula fails)

[P] Theorem A is for **flat lci** `f` and is an isomorphism of **ℚ-line bundles**
`λ_f(E) ≅ ⟨ch(E)·td(T_f)⟩`, where `T_f` is the *virtual* tangent complex. The curve formula
`eq:DRRforcurvesgeneral` is stated only for **smooth** proper `f`, where `T_f` is a line bundle and
`c₂(T_f) = 0`. For lci `f` that is not smooth, `td₂(T_f) = (c₁² + c₂(T_f))/12` has `c₂(T_f) ≠ 0`
supported on the singular points of fibres. So for an lci arithmetic surface (e.g. a regular one, via the lci data of `LCIArithmeticSurface`):

`λ(L)^{12} ≅ ⟨ω,ω⟩ ⊗ ⟨L, L⊗ω^{-1}⟩^{6} ⊗ ⟨c₂(T_π)⟩`,

and `⟨c₂(T_π)⟩ =: 𝒪(Δ_π)` is the correction line. Its identification with local discriminant data
(node counts in the semistable case, `-Art_p` in general, positivity) is a separate set of obligations
(`DRR_MUMFORD_ROUTE_AUDIT.md`, 2.2), not part of the definition. The semistable case agrees with [T] F.03
(`𝒪(Δ_f)`, "not the reduced bad-prime divisor") and with Mumford's `κ₁ = 12λ - δ` on `M̄_g` [M].

> A remark on a sentence that circulates in the project's planning notes: "for a line bundle,
> `c₂(L) = 0`, so the target collapses to the two Deligne-pairing factors". `c₂(L) = 0` is true and
> is what removes the `⟨c₂(E)⟩^{-12}` term of [P] `eq:DRRforcurvesgeneral`. It does **not** remove
> `c₂(T_π)`, which is a different class (of the relative tangent complex) and is the discriminant.
> The "collapse" is valid only for smooth `π`.

Consequences:
* VAR1 and the first two factors of VAR2 are insensitive to singular fibres (Ducrot and Grothendieck
  duality hold for flat lci families; no `c₂(T_π)` enters). **S5-DRR-A's principal exit
  (`λ(L)^{12} ≅ λ(𝒪)^{12} ⊗ ⟨L,Lω^{-1}⟩^6`) is unaffected.**
* Only the Mumford step carries `Δ_π`. See `DRR_MUMFORD_ROUTE_AUDIT.md`.

## 6. Regressions worked out by hand (all [D])

Notation: line bundles on `ℙ¹_{𝓞_K}` are `(n, M) := 𝒪(n) ⊗ π^*M`, `M` an invertible `𝓞_K`-module; `ω = (-2, 𝒪)`.
Everything below is computed from `p1OKModel` (free terms, zero differential [S]) and
`projectiveCoefficient` / `P1TwistCoeff` [S] with `C1` and `det(P⊗M) = det P ⊗ M^{⊗ rk}`.

**6.1** `P•(𝒪(n)⊗M) = [M^{(n+1)₊} → M^{(-n-1)₊}]`, so
`λ(n, M) ≅ M^{⊗((n+1)₊ - (-n-1)₊)} = M^{⊗(n+1)}` (using `det 𝓞^a = 𝓞`).

**6.2** Directly from C8: `b((a,M),(c,M')) = (MM')^{a+c+1} M^{-(a+1)} M'^{-(c+1)} = M^{c} M'^{a}`.
This reproduces `⟨π^*M, 𝒪(c)⟩ = M^{c}` (fibre degree) and `⟨π^*M, π^*M'⟩ = 𝒪`, `⟨𝒪(a),𝒪(c)⟩ = 𝒪`.

**6.3 VAR1.** `q(n,M) = M^{n+1}`; `b(L,L) = M^{2n}`; `b(ω,L) = M^{-2}`; so
`b(L,L) - b(ω,L) = M^{2n+2} = (M^{n+1})^{2} = q(L)^2`. ✓

**6.4 VAR2 and Mumford.** `λ(𝒪)^{12} = 𝒪`, `⟨ω,ω⟩ = b((-2,𝒪),(-2,𝒪)) = 𝒪`, `⟨L, Lω^{-1}⟩ = b((n,M),(n+2,M)) = M^{2n+2}`,
so `λ(L)^{12} = M^{12(n+1)} = 𝒪 ⊗ 𝒪 ⊗ (M^{2n+2})^{6}`. ✓ with exponent `+6`. No discriminant: `ℙ¹` is smooth.

**6.5 Sign test.** With `-6` the same computation requires `M^{24(n+1)} ≅ 𝓞_K` for **every** invertible
`M`. This fails when `Cl(K)` has an element whose order does not divide `24(n+1)`, e.g. `K = ℚ(√-47)`,
`Cl(K) ≅ ℤ/5` [M], `n = 0`, `M` a non-principal ideal. So `-6` is refuted already at the level of
`Pic(𝓞_K)`, independently of the preprint. (For a universal version take the base to be a curve
over a field and `M` of infinite order in `Pic`.)

**6.6 Torsion in `H¹`.** `P• = [𝓞 --a--> 𝓞]`, `a ≠ 0` a nonunit: `H⁰ = 0`, `H¹ = 𝓞/a`. Then
`λ(P•) = det 𝓞 ⊗ (det 𝓞)^∨ ≅ 𝓞` (evaluation), and the trivialisation over `K` by `det(d_K)` maps
`λ(P•)` onto the ideal `(a) = Fitt₀(H¹) ⊂ K`, of arithmetic degree `-log N(a)`: this is the R.01
calibration `Lattice/Determinant.lean` [S]. `det H⁰ ⊗ (det H¹)^{-1}` is not even defined for the
torsion module `H¹`; the perfect-complex determinant is. Stabilisation `P• ⊕ [𝓞 --id--> 𝓞]` (the repository's
`stabilize`, [S] `Round4DTests.lean:79`) multiplies `λ` by `𝓞 ⊗ 𝓞^∨ ≅ 𝓞`: invariant.

**6.7 `L = 𝒪`, `L = ω`, `L` versus `L^{-1}`.** `q(𝒪) = 0` by construction; `q(ω) = 0` is Serre at `L = 0`
(2.2 step 1); `q(L^{-1}) = -q(L) + b(L,L)` (2.2 step 2) is checked on `ℙ¹` for `L = (n, M)`:
`L^{-1} = (-n, M^{-1})`, so `q(L^{-1}) = (M^{-1})^{-n+1} = M^{n-1}`, while
`-q(L) + b(L,L) = M^{-(n+1)} · M^{2n} = M^{n-1}`. ✓

## 7. Open normalization items

| Id | Item | Where it bites |
|---|---|---|
| N1 | Koszul sign in the horseshoe/additivity isomorphism for short exact sequences of two-term models | coherence of DET1, level 1 |
| N2 | Sign of the chain-level GD1 map and its effect on the induced `λ(L) ≅ λ(L^∨ω)` | VAR1 as a canonical isomorphism |
| N3 | Symmetry `b(L,M) ≅ b(M,L)`: canonical swap on the 4-term expression; degree 0 so sign-free (section 3) | DP1 symmetry |
| N4 | Whether the canonical Mumford isomorphism is `⟨ω,ω⟩ → λ(𝒪)^{12}` (vanishing along `Δ`) or its inverse; fix: the algebraic map vanishes on `Δ` (elliptic case: `1 ↦ Δ ∈ ℒ^{12}`) | DRR-B M1 |
| N5 | Integral versus ℚ-line-bundle statement: [P] Theorem A is only rational; the integral statement is Deligne's (smooth case) | what "canonical" can mean over `Spec 𝓞_K` |
