# Stage 1B reference: the constant in the metrized Deligne isomorphism (Jorgenson)

**Status: reading notes for later use. Nothing here is formalized and nothing here is needed for
Stage 1A** (the canonical algebraic isomorphism
`λ_π(L)^{12} ≃ 𝒪(Δ_π) ⊗ ⟨ω_π,ω_π⟩ ⊗ ⟨L, L⊗ω_π^{-1}⟩^{6}`). Use it when the archimedean metrics are
defined (Stage 1B).

Source: J. Jorgenson, *Degenerating hyperbolic Riemann surfaces and an evaluation of the constant
in Deligne's arithmetic Riemann–Roch theorem*, manuscript dated 30 May 2019 (written 1992; an appendix
by R. Wentworth is mentioned in the introduction). The PDF was supplied by the project owner on
2026-10-04. It is not committed to the repository. Equation and theorem numbers below are the paper's.

## Why it matters for us

Deligne ("Le déterminant de la cohomologie", Contemp. Math. 67, p. 175) proves that his algebraic
isomorphism (0.4)

`det H(E)^{12} ≅ 𝒪(Δ)^r ⊗ ⟨K,K⟩^r ⊗ ⟨det E, det E ⊗ K^{-1}⟩^6 ⊗ IC₂(E)^{-12}`

is an isometry for Quillen metrics only **up to a universal constant** `exp(r·a(g) + b(g)·deg E)`
(0.9). Here `b(g) = 0` because the isomorphism is compatible with Serre duality. For `r = 1`,
`IC₂` is trivial and (0.4) is our frozen target. The paper determines `a(g)`, and so it fixes the
normalization that Stage 1B must adopt.

## Main statements

| Ref | Statement |
|---|---|
| Thm 3.13 | `a(g) = (1-g)·a(0)` (Deligne's conjecture). `a(0)` is the value for which (0.3) holds on `ℙ¹`. |
| Thm 6.3 | `a(0) = 6·c_{Δ^c,μ_Ar}(ℙ¹) = -24 ζ'(-1) + 1 - 2 log 2 - 2 log 2π`. |
| Thm 1.2 / (1.14) | `a(g)/4 = log(det Δ_{S,ρ^{1/2}} / ‖θ‖²(0,Ω)) + ½·c_{Δ,ρ}(X)`. Here `S` is the theta characteristic with `S² ≅ K` attached to the theta divisor, and `c_{Δ,μ}(X) = log(det*Δ_{𝒪,μ} / vol_μ(X))` (1.5). Proved by metrizing Mumford's `det H(S) → det H(𝒪)^{-1/2}` (1.6) with Moret-Bailly's Thm 2.9. |
| Thm 7.3 | `δ(X) + 8 log 2π = -6·c_{Δ,Ar}(X) + a(g)` (`δ` is Faltings' delta). |
| Thm 7.4 | Faltings and Quillen norms: `h_F = -c_{Δ,Ar}(X) - 2 log 2π + h_Q` for every line bundle with Arakelov metric. |
| Thm 8.2 | `a(1) = 0`. For genus 1: `δ(X) + 8 log 2π = -log‖Δ‖(τ)` with `‖Δ‖(τ) = (Im τ)^6 |Δ(τ)|` (8.8), and `c_{Δ,fl} = log‖η‖⁴(τ)` (Kronecker's second limit formula) (8.3). |
| Def 9.1, Thm 9.2 | **Riemann–Roch metric** `H_RR = H_Q · exp(a(g)/6)`. With `H_RR` on all determinant lines, Deligne's isomorphism is an **exact isometry**. |
| Thm 9.3, Cor 9.4 | On `ℙ¹` with the Arakelov metric: `6 h_RR(1_𝒪) = 4 log 2π` and `6 h_RR(1_{𝒪(-1)}) = -2 log 2π`. With the `d^c`-Laplacian both vanish. This suggests the convention `δ(ℙ¹) := -4 log 2π`, and (9.8) `δ(X) + (4-2g) log 2π = 6 h_{RR,𝒪,Ar,Δ^c}(1_𝒪)`. |

## Conventions to fix before any Stage 1B statement

These are where published values of `a(0)` disagree. The paper's footnote records that its value
agrees with Wentworth's 2008 and 2012 papers and disagrees with Soulé (Astérisque 177–178).

1. **Determinant line**: `det H(E) = det H⁰ ⊗ (det H¹)^{-1}` (0.1). This is the same as our `λ`.
2. **Quillen metric**: `H_Q = H_{L²} · (det*Δ)^{-1}` (0.7), with `det*Δ = exp(-ζ'(0))` (0.6) and the
   zero eigenvalues omitted.
3. **Which Laplacian**: the `d`-Laplacian `Δ = dd* + d*d` satisfies `Δ_d = 2Δ_∂̄`. The `d^c`-Laplacian is
   `Δ^c = Δ/(2π)` (1.4). The constants change with this choice, via the anomaly formula Prop 1.1:
   `log H_{Q,K^j,μ₁} - log H_{Q,K^j,μ₀} = (j² - j + 1/6) ∫ φ·½(c₁(μ₁) + c₁(μ₀))` for `μ₁ = e^φ μ₀`.
4. **Factors of 2π**: Serre duality contributes a factor `2π` to `L²` norms ((1.12) and p. 98 of
   Deligne). Residue maps contribute another, which is the source of the `2 log 2π` in Thm 7.4. With
   `Δ^c`, residue maps are isometries.
5. **Arakelov data**: the canonical form is `μ_ca = (i/2g) Σ ω_j ∧ ω̄_j` (7.1). The Green function
   satisfies `dd^c log G(·,Q) = μ_ca - δ_Q` and `∫ log G·μ_ca = 0` (Lang's normalization). Then
   `‖1_P(Q)‖² = G(P,Q)` (7.2) and `‖dz‖²(P) = lim_{Q→P} |z(Q) - z(P)|² / G(P,Q)` (7.3). The residue
   map `K(Q)|_Q → ℂ` is an isometry.
6. **Faltings metric**: it is characterized up to one global scale by Prop 7.1 (i)–(iii), and that
   scale is fixed by (7.6).

## Use in the project (later)

* Stage 1B states that the Stage 1A isomorphism becomes an isometry for **one fixed choice of
  metrics**. The candidate from this paper is `H_RR` with the `Δ^c` convention, where the `ℙ¹`
  normalizations vanish (Cor 9.4). The alternative is Quillen metrics with the explicit constant
  `exp(a(g))`, where `a(g) = (1-g)·a(0)`.
* Regression fixtures for any metrized statement: `ℙ¹` (Thm 9.3, Cor 9.4) and genus 1
  (Thm 8.2, (8.8)).
* The analytic inputs (zeta-regularized determinants, the anomaly formula, theta functions) are far
  outside current Mathlib. How Stage 1B handles them is a later decision. The project rule against
  smuggling the target in as hypotheses or structure fields applies there as well. Stage 1A stays
  purely algebraic.
