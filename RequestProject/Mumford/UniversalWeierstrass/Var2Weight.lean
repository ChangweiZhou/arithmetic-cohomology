import RequestProject.Mumford.UniversalWeierstrass.Twist
import RequestProject.Mumford.UniversalWeierstrass.Scaling

/-!
# The `𝔾_m`-weight of `λ(𝒪(3N·O))` (scoped input for VAR2, I3)

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §13 and the committed receipt.

The scaling `x ↦ u²x`, `y ↦ u³y` (`ovScale`) acts diagonally on the basis `twSec p = x^i y^m`
of `H⁰(E_W, 𝒪(3N·O))`, with weight `w(p) = 3m + 2i` (`ovScale_twSec`). A section of `H⁰` is
determined by its restriction to the overlap (`fst_injective_on`, `resZ` injective), so this is
the action on `H⁰`. The weight of `λ(𝒪(3N·O)) = det H⁰` is then `Σ_p w(p)`, and
`2·Σ_p w(p) = 9N² + 3N − 2` (`twWeight_sum`).

`var2_weight_balance` is the integer identity that VAR2 for `L = 𝒪(3N·O)` would force on weights:
`12·w(λ(L)) = 12·w(λ(𝒪)) + 6·n(n+1)` with `n = 3N`, `w(λ(𝒪)) = −1`. **This is not VAR2.** The
weight `n(n+1)` of `⟨L, L ⊗ ω⁻¹⟩` is not formalized, and neither is the isomorphism. The identity
is only a consistency check of the cohomological side.
-/

noncomputable section

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (N : ℕ) (u : kˣ)

/-- `TwIdx N` is finite: it injects into `Fin (N+1) × Fin 3`. -/
instance (N : ℕ) : Fintype (TwIdx N) :=
  Fintype.ofInjective (fun p : TwIdx N => ((⟨p.1.1, by have := p.2; omega⟩ : Fin (N + 1)), p.1.2))
    (by
      rintro ⟨⟨a, i⟩, _⟩ ⟨⟨b, j⟩, _⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)

/-- The weight `3m + 2i` of the section `x^i y^m`. -/
def twWeight (p : TwIdx N) : ℕ := 3 * p.1.1 + 2 * (p.1.2 : ℕ)

/-- **Scaling acts diagonally on `H⁰(𝒪(3N·O))`** with weight `twWeight`. -/
theorem ovScale_twSec (p : TwIdx N) :
    ovScale W u (resZ W ((twSec W N p : H0Tw W N) : ZRing W × YRing W).1) =
      ((u ^ (twWeight N p) : kˣ) : k) •
        resZ (scaleCurve u W) ((twSec (scaleCurve u W) N p : H0Tw (scaleCurve u W) N) :
          ZRing (scaleCurve u W) × YRing (scaleCurve u W)).1 := by
  rw [twSec_fst, twSec_fst, resZ_basis, resZ_basis, ovScale_basis, twWeight]
  norm_cast

private lemma sum_fin_lin (n a : ℕ) :
    2 * ∑ m : Fin n, (3 * (m : ℕ) + a) = 3 * (n * (n - 1)) + 2 * a * n := by
  rw [Fin.sum_univ_eq_sum_range (fun m => 3 * m + a), Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_add,
    ← mul_assoc, mul_comm 2 3, mul_assoc, mul_comm 2 (∑ i ∈ Finset.range n, i),
    Finset.sum_range_id_mul_two]
  ring

/-- **The weight of `det H⁰(𝒪(3N·O))`**: `2·Σ_p (3m + 2i) = 9N² + 3N − 2` for `N ≥ 1`. -/
theorem twWeight_sum (hN : 1 ≤ N) :
    2 * (∑ p : TwIdx N, (twWeight N p : ℤ)) = 9 * (N : ℤ) ^ 2 + 3 * N - 2 := by
  rw [← (twIdxEquiv N hN).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h0 : ∀ m : Fin (N + 1), twWeight N ((twIdxEquiv N hN).symm (Sum.inl m)) = 3 * m + 0 := by
    intro m; simp [twWeight, twIdxEquiv]
  have h1 : ∀ m : Fin N,
      twWeight N ((twIdxEquiv N hN).symm (Sum.inr (Sum.inl m))) = 3 * m + 2 := by
    intro m; simp [twWeight, twIdxEquiv]
  have h2 : ∀ m : Fin (N - 1),
      twWeight N ((twIdxEquiv N hN).symm (Sum.inr (Sum.inr m))) = 3 * m + 4 := by
    intro m; simp [twWeight, twIdxEquiv]
  simp only [h0, h1, h2]
  have e0 := sum_fin_lin (N + 1) 0
  have e1 := sum_fin_lin N 2
  have e2 := sum_fin_lin (N - 1) 4
  have c0 : (2 * ∑ m : Fin (N + 1), ((3 * (m : ℕ) + 0 : ℕ) : ℤ)) =
      ((3 * ((N + 1) * (N + 1 - 1)) + 2 * 0 * (N + 1) : ℕ) : ℤ) := by
    rw [← e0]; push_cast; rfl
  have c1 : (2 * ∑ m : Fin N, ((3 * (m : ℕ) + 2 : ℕ) : ℤ)) =
      ((3 * (N * (N - 1)) + 2 * 2 * N : ℕ) : ℤ) := by
    rw [← e1]; push_cast; rfl
  have c2 : (2 * ∑ m : Fin (N - 1), ((3 * (m : ℕ) + 4 : ℕ) : ℤ)) =
      ((3 * ((N - 1) * (N - 1 - 1)) + 2 * 4 * (N - 1) : ℕ) : ℤ) := by
    rw [← e2]; push_cast; rfl
  rw [mul_add, mul_add, c0, c1, c2]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases M with _ | M
  · norm_num
  · simp only [Nat.add_sub_cancel]
    push_cast
    ring

/-- **The weight balance forced by VAR2 for `L = 𝒪(3N·O)`** (a consistency check, not VAR2):
`12·w(λ(L)) = 12·w(λ(𝒪)) + 6·n(n+1)` with `n = 3N`, `w(λ(𝒪)) = −1`, and `w(λ(L))` the weight of
`det H⁰` computed by `twWeight_sum`. -/
theorem var2_weight_balance (hN : 1 ≤ N) :
    12 * (∑ p : TwIdx N, (twWeight N p : ℤ)) =
      12 * (-1) + 6 * ((3 * N : ℤ) * (3 * N + 1)) := by
  have := twWeight_sum N hN
  linear_combination 6 * this

end ArithCoh.UniversalWeierstrass
