import RequestProject.Deligne.Noether.NodeGeometry

/-! # Faltings 1984, §6 (N12, local part): the separating one-node degeneration

On the regular model of a separating one-node degeneration (special fibre `Y ∪ Z`, genera `j`,
`g − j`, `j ≥ 1`), with the extended spin bundle `2𝓛 = ω + Y`:
* `node_spin_bidegree`: `ω·Y = 2j−1`, `ω·Z = 2(g−j)−1`, `𝓛` of bidegree `(j−1, g−j)`;
* `node_spin_quadratic`: the Deligne–Riemann–Roch term `4⟨𝓛, 𝓛−ω⟩ = Y² − ω²`;
* `boundaryCoeff_sep_eq_one`: `ord_{Δ_j} = c_j + Y²` and `ord_{Δ_j} = 0` give `c_j = 1`;
* `boundaryCoeff_zero_eq_one`: the global Δ₀ step, `Σ c_iΔ_i = Σ Δ_i` in `Pic ⊗ ℚ`,
  `c_i = 1` for `i ≥ 1` and `Δ₀ ≠ 0` give `c₀ = 1`.
The premises of the last two (the order formula from family Deligne–RR + spin vanishing +
`θ` nonvanishing; Mumford's relation on `M̄_g`; `Δ₀` non-torsion) are open: see the doc, N12.
-/

set_option autoImplicit false
open scoped BigOperators

namespace ArithCoh.Deligne.Noether
open ArithCoh.Faltings.Calculus
variable {Div : Type} [AddCommGroup Div] [Module ℝ Div]

/-- **N12-local, bidegree.** On the regular one-node model with `Y` of arithmetic genus `j` and
`Z` of genus `g − j` (adjunction `ω·C + C² = 2p_a(C) − 2`), and `2𝓛 = ω + Y`: `ω·Y = 2j − 1`,
`ω·Z = 2(g−j) − 1`, and `𝓛` has bidegree `(j − 1, g − j)`, total degree `g − 1`. -/
theorem node_spin_bidegree (ip : IntersectionPairing Div) (ω Y Z L : Div) (j g : ℝ)
    (hYF : ip.pair Y (Y + Z) = 0) (hZF : ip.pair Z (Y + Z) = 0) (hYZ : ip.pair Y Z = 1)
    (hadjY : ip.pair ω Y + ip.pair Y Y = 2 * j - 2)
    (hadjZ : ip.pair ω Z + ip.pair Z Z = 2 * (g - j) - 2)
    (hL : (2 : ℝ) • L = ω + Y) :
    ip.pair ω Y = 2 * j - 1 ∧ ip.pair ω Z = 2 * (g - j) - 1 ∧
      ip.pair L Y = j - 1 ∧ ip.pair L Z = g - j ∧ ip.pair L (Y + Z) = g - 1 := by
  obtain ⟨hYY, hZZ⟩ := node_selfIntersection ip Y Z hYF hZF hYZ
  have hZY : ip.pair Y Z = ip.pair Z Y := ip.symm _ _
  have h2 : ∀ D, 2 * ip.pair L D = ip.pair ω D + ip.pair Y D := by
    intro D; rw [← ip.smul_left, hL, ip.add_left]
  have hωY : ip.pair ω Y = 2 * j - 1 := by linarith
  have hωZ : ip.pair ω Z = 2 * (g - j) - 1 := by linarith
  have hLY : ip.pair L Y = j - 1 := by have := h2 Y; linarith
  have hLZ : ip.pair L Z = g - j := by have := h2 Z; linarith
  refine ⟨hωY, hωZ, hLY, hLZ, ?_⟩
  rw [ip.add_right, hLY, hLZ]; ring

/-- **N12-local, the Deligne–Riemann–Roch quadratic term.** For `2𝓛 = ω + Y`,
`4⟨𝓛, 𝓛 − ω⟩ = Y² − ω²`; with `Y² = −1` the boundary term is `−1`. -/
theorem node_spin_quadratic (ip : IntersectionPairing Div) (ω Y L : Div)
    (hL : (2 : ℝ) • L = ω + Y) :
    4 * ip.pair L (L - ω) = ip.pair Y Y - ip.pair ω ω := by
  have hL' : (2 : ℝ) • (L - ω) = Y - ω := by rw [smul_sub, hL, two_smul]; abel
  have : 4 * ip.pair L (L - ω) = ip.pair ((2 : ℝ) • L) ((2 : ℝ) • (L - ω)) := by
    rw [ip.smul_left, ip.smul_right]; ring
  have subR : ∀ D E₁ E₂ : Div, ip.pair D (E₁ - E₂) = ip.pair D E₁ - ip.pair D E₂ := by
    intro D E₁ E₂; rw [ip.symm, ip.pair_sub_left, ip.symm E₁, ip.symm E₂]
  rw [this, hL, hL', ip.add_left, subR, subR, ip.symm Y ω]; ring

/-- **N12-local, the coefficient.** Near a generic point of `Δ_j` (`j ≥ 1`), Deligne–RR for the
spin bundle on the one-node family gives `ord_{Δ_j}(θ-comparison) = c_j + Y²`; spin cohomology
vanishes and `θ[κ_Y]θ[κ_Z] ≠ 0` there, so the order is `0`. With `Y² = −1`: `c_j = 1`. -/
theorem boundaryCoeff_sep_eq_one (ip : IntersectionPairing Div) (Y Z : Div) (c ord : ℝ)
    (hYF : ip.pair Y (Y + Z) = 0) (hZF : ip.pair Z (Y + Z) = 0) (hYZ : ip.pair Y Z = 1)
    (hord : ord = c + ip.pair Y Y) (hzero : ord = 0) : c = 1 := by
  have := (node_selfIntersection ip Y Z hYF hZF hYZ).1
  linarith

/-- **N12-global, the Δ₀ step (Faltings p. 416).** In `Pic(M̄_g) ⊗ ℚ`: Mumford
`λ₁₃ = λ₂ + Σ Δ_i`, Faltings' extension `λ₁₃ = λ₂ + Σ c_i Δ_i`, `c_i = 1` for `i ≥ 1`
(separating nodes), and `Δ₀ ≠ 0` force `c₀ = 1`. -/
theorem boundaryCoeff_zero_eq_one {P : Type*} [AddCommGroup P] [Module ℚ P] {r : ℕ}
    (Δ : Fin (r + 1) → P) (c : Fin (r + 1) → ℚ) (lam13 lam2 : P)
    (hMum : lam13 = lam2 + ∑ i, Δ i) (hFal : lam13 = lam2 + ∑ i, c i • Δ i)
    (hloc : ∀ i : Fin (r + 1), i ≠ 0 → c i = 1) (hΔ0 : Δ 0 ≠ 0) : c 0 = 1 := by
  have h : ∑ i, c i • Δ i = ∑ i, Δ i := add_left_cancel (hFal.symm.trans hMum)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  have hs : ∑ i : Fin r, c i.succ • Δ i.succ = ∑ i : Fin r, Δ i.succ :=
    Finset.sum_congr rfl fun i _ => by rw [hloc i.succ (Fin.succ_ne_zero i), one_smul]
  rw [hs] at h
  have h0 : (c 0 - 1) • Δ 0 = 0 := by rw [sub_smul, one_smul]; exact sub_eq_zero.mpr (add_right_cancel h)
  rcases smul_eq_zero.mp h0 with h1 | h1
  · linarith [sub_eq_zero.mp h1]
  · exact absurd h1 hΔ0

end ArithCoh.Deligne.Noether
