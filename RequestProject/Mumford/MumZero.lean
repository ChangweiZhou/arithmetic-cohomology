module

public import RequestProject.Lattice.DeligneRR

/-!
# MUM-0: the formal reduction of the Mumford relation

In the abstract setting of `ArithCoh.relative_drr`:
- `P` is the group of line bundles, written additively;
- `G` is the group of values, for instance `Pic 𝓞_K` written additively;
- `q(L) = λ(L) - λ(𝒪)` is quadratic with bilinear cross-effect `b(L, M) = ⟨L, M⟩`;
- the Serre symmetry is `q(ω - L) = q(L)`.

Write `λ(L) = λ(𝒪) + q(L)`. Then:

* `mum_zero`: the Mumford relation `12 λ(𝒪) = ⟨ω, ω⟩ + Δ` holds iff `λ(ω²) = 13 λ(𝒪) - Δ`. The sign
  of `Δ` here corrects `DRR_MUMFORD_ROUTE_AUDIT.md`, section 6, `MUM-0`.
* `mumford_lambda_n`: the Mumford relation gives Mumford's formula for all powers of `ω`,
  `2 λ(ωⁿ) = 2(6n² - 6n + 1) λ(𝒪) - n(n - 1) Δ`, that is `λ_n = (6n² - 6n + 1) λ - C(n, 2) δ`.

These are formal consequences only. The Mumford relation itself (MUM-glob) is not proved here.
-/

@[expose] public section

namespace ArithCoh.Mumford

variable {P G : Type*} [AddCommGroup P] [AddCommGroup G]

/-- Serre symmetry and quadraticity force `q(ω) = 0`. -/
lemma quad_omega (q : P → G) (b : P →+ P →+ G) (ω : P)
    (hq : ∀ L M, q (L + M) = q L + q M + b L M) (hS : ∀ L, q (ω - L) = q L) : q ω = 0 := by
  simpa [quad_zero q b hq] using hS 0

/-- `λ(ω²) = λ(𝒪) + ⟨ω, ω⟩`. -/
lemma lambda_omega_sq (q : P → G) (b : P →+ P →+ G) (ω : P)
    (hq : ∀ L M, q (L + M) = q L + q M + b L M) (hS : ∀ L, q (ω - L) = q L) (lam0 : G) :
    lam0 + q (2 • ω) = lam0 + b ω ω := by
  rw [two_nsmul, hq, quad_omega q b ω hq hS, zero_add, zero_add]

/-- **MUM-0 (corrected sign).** Given quadraticity and Serre symmetry,
`12 λ(𝒪) = ⟨ω, ω⟩ + Δ  ⟺  λ(ω²) = 13 λ(𝒪) - Δ`. -/
theorem mum_zero (q : P → G) (b : P →+ P →+ G) (ω : P)
    (hq : ∀ L M, q (L + M) = q L + q M + b L M) (hS : ∀ L, q (ω - L) = q L) (lam0 Δ : G) :
    (12 : ℤ) • lam0 = b ω ω + Δ ↔ lam0 + q (2 • ω) = (13 : ℤ) • lam0 - Δ := by
  rw [lambda_omega_sq q b ω hq hS]
  constructor
  · intro h
    rw [show (13 : ℤ) • lam0 = lam0 + (12 : ℤ) • lam0 by
      rw [show (13 : ℤ) = 1 + 12 by norm_num, add_zsmul, one_zsmul], h]
    abel
  · intro h
    have h13 : (13 : ℤ) • lam0 = lam0 + (12 : ℤ) • lam0 := by
      rw [show (13 : ℤ) = 1 + 12 by norm_num, add_zsmul, one_zsmul]
    rw [h13] at h
    have : (12 : ℤ) • lam0 = b ω ω + Δ := by
      have h' := congrArg (· - lam0 + Δ) h
      simp only at h'
      rw [show lam0 + b ω ω - lam0 + Δ = b ω ω + Δ by abel,
        show lam0 + (12 : ℤ) • lam0 - Δ - lam0 + Δ = (12 : ℤ) • lam0 by abel] at h'
      exact h'.symm
    exact this

/-- **Mumford's formula for `λ(ωⁿ)` from the Mumford relation.**
`2 λ(ωⁿ) = 2(6n² - 6n + 1) λ(𝒪) - n(n - 1) Δ`. -/
theorem mumford_lambda_n (q : P → G) (b : P →+ P →+ G) (ω : P)
    (hq : ∀ L M, q (L + M) = q L + q M + b L M) (hS : ∀ L, q (ω - L) = q L) (lam0 Δ : G)
    (hmum : (12 : ℤ) • lam0 = b ω ω + Δ) (n : ℤ) :
    (2 : ℤ) • (lam0 + q (n • ω)) = (2 * (6 * n * n - 6 * n + 1)) • lam0 - (n * (n - 1)) • Δ := by
  have h2 := quad_zsmul q b hq ω n
  rw [quad_omega q b ω hq hS, smul_zero, zero_add] at h2
  have hb : b ω ω = (12 : ℤ) • lam0 - Δ := by rw [hmum]; abel
  have h2' : (2 : ℤ) • q (n • ω) = (n * (n - 1)) • b ω ω := by
    rw [two_zsmul]
    rw [two_nsmul] at h2
    exact h2
  rw [smul_add, h2', hb, smul_sub, smul_smul,
    show (2 * (6 * n * n - 6 * n + 1)) = 2 + n * (n - 1) * 12 by ring, add_zsmul]
  abel

end ArithCoh.Mumford
