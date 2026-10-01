module

public import Mathlib

/-!
# Formal deductions of the relative and absolute Deligne–Riemann–Roch formulas (R.04–R.06)

We formalize the algebraic deduction in R.04–R.06 at the level of an abelian group: `P` stands for
the group of (isomorphism classes of) line bundles, written additively, and `G` for the group of
values (for instance arithmetic degrees in `ℝ`, or isomorphism classes of metrized base lines).
The input F.02 is encoded as quadraticity of `q(L) = λ_Q(L) λ_Q(O)^{-1}` with bilinear
cross-effect `b(L, M) = ⟨L, M⟩_D`, together with the Serre symmetry `q(ω L^{-1}) = q(L)`.

This is the "numerical shadow" of the manuscript's statement: coherence of the isomorphisms in
the Picard groupoid is not modelled.
-/

@[expose] public section

noncomputable section

namespace ArithCoh

variable {P G : Type*} [AddCommGroup P] [AddCommGroup G]

/-- Quadraticity forces `q(0) = 0`. -/
lemma quad_zero (q : P → G) (b : P →+ P →+ G) (hq : ∀ L M, q (L + M) = q L + q M + b L M) :
    q 0 = 0 := by
  have h := hq 0 0
  simp only [add_zero, map_zero] at h
  exact (add_eq_left.mp h.symm)

/-- `q(L^{-1}) = q(L)^{-1} b(L, L)`. -/
lemma quad_neg (q : P → G) (b : P →+ P →+ G) (hq : ∀ L M, q (L + M) = q L + q M + b L M)
    (L : P) : q (-L) = -q L + b L L := by
  have h := hq L (-L)
  rw [add_neg_cancel, quad_zero q b hq, map_neg] at h
  rw [eq_neg_add_iff_add_eq, ← sub_eq_zero]
  rw [← sub_eq_zero] at h
  rw [← neg_eq_zero, ← h]
  abel

/-- **R.04 (relative Deligne–Riemann–Roch).** If `q` is quadratic with bilinear cross-effect `b`
and satisfies the Serre symmetry `q(ω - L) = q(L)`, then `2 q(L) = b(L, L) - b(ω, L)`, i.e.
`q(L)^{⊗2} ≃ ⟨L, L ω^{-1}⟩_D` at the level of classes. -/
theorem relative_drr (q : P → G) (b : P →+ P →+ G) (ω : P)
    (hq : ∀ L M, q (L + M) = q L + q M + b L M) (hS : ∀ L, q (ω - L) = q L) (L : P) :
    2 • q L = b L L - b ω L := by
  have hω : q ω = 0 := by simpa [quad_zero q b hq] using hS 0
  have h := hS L
  rw [sub_eq_add_neg, hq, hω, quad_neg q b hq, map_neg] at h
  rw [two_nsmul]
  calc q L + q L = q L + (0 + (-q L + b L L) + -(b ω) L) := by rw [h]
    _ = b L L - b ω L := by abel

/-- **R.05 (all tensor powers).** `2 q(L^n) = 2n q(L) + n(n-1) ⟨L, L⟩_D` for every integer `n`. -/
theorem quad_zsmul (q : P → G) (b : P →+ P →+ G) (hq : ∀ L M, q (L + M) = q L + q M + b L M)
    (L : P) (n : ℤ) : 2 • q (n • L) = (2 * n) • q L + (n * (n - 1)) • b L L := by
  induction n using Int.induction_on with
  | zero => simp [quad_zero q b hq]
  | succ k ih =>
    rw [add_zsmul, one_zsmul, hq, smul_add, smul_add, ih, map_zsmul, AddMonoidHom.zsmul_apply]
    simp only [← natCast_zsmul, smul_smul]
    rw [show ((2 : ℕ) : ℤ) * k = 2 * k by norm_num]
    have e1 : (2 * (k : ℤ)) • q L + ((k : ℤ) * (k - 1)) • b L L + (2 : ℤ) • q L +
        ((2 : ℕ) * (k : ℤ)) • b L L = (2 * ((k : ℤ) + 1)) • q L + (((k : ℤ) + 1) * ((k : ℤ) + 1 - 1)) • b L L := by
      rw [show (((k : ℤ) + 1) * ((k : ℤ) + 1 - 1)) = (k : ℤ) * (k - 1) + (2 : ℕ) * k by push_cast; ring,
        show (2 * ((k : ℤ) + 1)) = 2 * k + 2 by ring, add_zsmul, add_zsmul]
      abel
    rw [← e1]
    simp only [natCast_zsmul]
    abel
  | pred k ih =>
    have h := hq ((-(k : ℤ) - 1) • L) L
    rw [← add_one_zsmul, show -(k : ℤ) - 1 + 1 = -k by ring] at h
    have h2 : 2 • q ((-(k : ℤ) - 1) • L) = 2 • q ((-(k : ℤ)) • L) - 2 • q L -
        2 • b ((-(k : ℤ) - 1) • L) L := by
      rw [h]; simp only [smul_add]; abel
    rw [h2, ih, map_zsmul, AddMonoidHom.zsmul_apply]
    simp only [← natCast_zsmul, smul_smul]
    rw [show ((2 : ℕ) : ℤ) = 2 by norm_num]
    have : ∀ x y : ℤ, x • q L + y • b L L - (2 : ℤ) • q L - (2 * (-(k : ℤ) - 1)) • b L L =
        (x - 2) • q L + (y - 2 * (-(k : ℤ) - 1)) • b L L := by
      intro x y; rw [sub_zsmul, sub_zsmul]; abel
    rw [this]
    congr 2 <;> ring

/-- **R.05 (second difference / degree form).** Combining R.04 with R.05:
`2 q(L^n) = n² ⟨L, L⟩_D - n ⟨ω, L⟩_D`, i.e.
`deg λ_Q(L^n) = deg λ_Q(O) + n²/2 L̄² - n/2 L̄·ω̄`. -/
theorem quad_zsmul_degree (q : P → G) (b : P →+ P →+ G) (ω : P)
    (hq : ∀ L M, q (L + M) = q L + q M + b L M) (hS : ∀ L, q (ω - L) = q L) (L : P) (n : ℤ) :
    2 • q (n • L) = (n * n) • b L L - n • b ω L := by
  rw [relative_drr q b ω hq hS (n • L)]
  simp only [map_zsmul, AddMonoidHom.zsmul_apply, smul_smul]

/-- **R.06 (absolute Deligne–Riemann–Roch, degree form).** If
`2 (deg λ_Q(L) - deg λ_Q(O)) = L̄² - L̄·ω̄` (R.04) and the metrized Mumford isomorphism gives
`12 deg λ_Q(O) = ω̄² + deg Δ_f - d log C(g)` (F.03), then
`12 deg λ_Q(L) = 6 L̄² - 6 L̄·ω̄ + ω̄² + deg Δ_f - d log C(g)`. -/
theorem absolute_drr_degree {degL degO LL Lω ωω degΔ d logC : ℝ}
    (hrel : 2 * (degL - degO) = LL - Lω) (hmum : 12 * degO = ωω + degΔ - d * logC) :
    12 * degL = 6 * LL - 6 * Lω + ωω + degΔ - d * logC := by
  linarith

end ArithCoh
