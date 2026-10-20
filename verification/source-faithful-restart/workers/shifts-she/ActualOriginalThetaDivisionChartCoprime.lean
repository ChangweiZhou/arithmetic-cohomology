import ActualOriginalThetaDivisionChartIntegral

/-! The multiplication-map numerator and denominator are coprime, and the inverse of the
denominator at the literal division point is integral over the original `x`-line ring.

For an elliptic curve over a field of characteristic `0` and `N ≥ 1`, `Φ_N` and `ΨSq_N` have no
common root over an algebraic closure: at a common root `t`, a point `P = (t, s)` would satisfy
`N • P = 0` and, from `Φ_N = X ΨSq_N - preΨ_{N+1} preΨ_{N-1} (1 or Ψ₂Sq)`, also
`(N + 1) • P = 0`, `(N - 1) • P = 0` or (`N` odd) `2 • P = 0`; each forces `P = 0`.  The torsion
criterion used is the original-model one (`ActualOriginalThetaDivisionChartOpenCriterion`).

Consequently `a Φ_N + b ΨSq_N = 1` in `k[X]`, and at `x(Q)`, using `Φ_N(x(Q)) = xG ΨSq_N(x(Q))`,
`ΨSq_N(x(Q))⁻¹ = a(x(Q)) xG + b(x(Q))` is integral over `k[xG]`. -/
noncomputable section
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaDivisionChartCoprime
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open AffOrbicurve IntermediateField.algebraAdjoinAdjoin
open ActualOriginalThetaDivisionChartField ActualOriginalThetaDivisionChartXFormula
open ActualOriginalThetaDivisionChartOpenCriterion ActualOriginalThetaDivisionChartIntegral
attribute [local instance low] Classical.propDecidable

section AlgClosed

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] (W : WeierstrassCurve K)
  [W.IsElliptic]

theorem exists_point (t : K) : ∃ s : K, W.toAffine.Nonsingular t s := by
  let p : K[X] := X ^ 2 + (C (W.a₁ * t + W.a₃) * X -
    C (t ^ 3 + W.a₂ * t ^ 2 + W.a₄ * t + W.a₆))
  have hp : p.degree ≠ 0 := by
    have : p.natDegree = 2 := by
      simp only [p]
      compute_degree!
    intro h
    rw [Polynomial.degree_eq_natDegree (fun h0 => by rw [h0] at this; simp at this), this] at h
    exact absurd h (by decide)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root p hp
  refine ⟨s, (Affine.equation_iff_nonsingular).mp ?_⟩
  rw [Affine.equation_iff]
  simp only [p, IsRoot.def, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at hs
  linear_combination hs

theorem Φ_or_ΨSq_ne_zero {N : ℕ} (t : K) :
    (W.Φ N).eval t ≠ 0 ∨ (W.ΨSq N).eval t ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hΦ, hΨ⟩ := hcon
  obtain ⟨s, h⟩ := exists_point W t
  set P : W.toAffine.Point := Point.some t s h
  have hP0 : P ≠ 0 := Point.some_ne_zero h
  have hN : N • P = 0 := (nsmul_eq_zero_iff_ΨSq N h).mpr hΨ
  have hfac : (W.preΨ ((N : ℤ) + 1)).eval t * (W.preΨ ((N : ℤ) - 1)).eval t *
      (if Even (N : ℤ) then 1 else W.Ψ₂Sq.eval t) = 0 := by
    have := hΦ
    rw [WeierstrassCurve.Φ, eval_sub, eval_mul, eval_X, hΨ, mul_zero, zero_sub, neg_eq_zero,
      eval_mul, eval_mul, apply_ite (eval t), eval_one] at this
    exact this
  rcases mul_eq_zero.mp hfac with hfac | hfac
  · rcases mul_eq_zero.mp hfac with h1 | h1
    · have hN1 : (N + 1) • P = 0 := by
        rw [nsmul_eq_zero_iff_ΨSq (N + 1) h, WeierstrassCurve.ΨSq, eval_mul, eval_pow]
        push_cast
        rw [h1]
        ring
      exact hP0 (by rw [succ_nsmul, hN, zero_add] at hN1; exact hN1)
    · rcases Nat.eq_zero_or_pos N with rfl | hpos
      · simp at hΦ
      · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
        have hm : m • P = 0 := by
          rw [nsmul_eq_zero_iff_ΨSq m h, WeierstrassCurve.ΨSq, eval_mul, eval_pow]
          push_cast at h1
          rw [show ((m : ℤ) + 1 - 1) = (m : ℤ) by ring] at h1
          rw [h1]
          ring
        exact hP0 (by rw [succ_nsmul, hm, zero_add] at hN; exact hN)
  · split_ifs at hfac with hev
    · exact one_ne_zero hfac
    · have h2 : 2 • P = 0 := by
        rw [nsmul_eq_zero_iff_ΨSq 2 h]
        push_cast
        rw [ΨSq_two]
        exact hfac
      obtain ⟨m, hm⟩ : ∃ m, N = 2 * m + 1 := by
        rcases Nat.even_or_odd N with he | ⟨m, hm⟩
        · exact absurd (by exact_mod_cast he) hev
        · exact ⟨m, hm⟩
      apply hP0
      rw [hm, succ_nsmul, mul_nsmul', smul_comm 2 m P, h2, nsmul_zero, zero_add] at hN
      exact hN

end AlgClosed

variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

/-- **`Φ_N` and `ΨSq_N` are coprime** for the original curve. -/
theorem isCoprime_Φ_ΨSq (N : ℕ) : IsCoprime (E.Φ N) (E.ΨSq N) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed k (AlgebraicClosure k)]
  intro t
  have hK : CharZero (AlgebraicClosure k) :=
    charZero_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective
  have := Φ_or_ΨSq_ne_zero (E.map (algebraMap k (AlgebraicClosure k))) (N := N) t
  rwa [map_Φ, map_ΨSq, eval_map, eval_map, ← aeval_def, ← aeval_def] at this

omit [CharZero k] in
theorem aeval_mem_of_mem {A : Type*} [CommRing A] [Algebra k A] (S : Subalgebra k A) {x : A}
    (hx : x ∈ S) (p : k[X]) : aeval x p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact S.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial m a _ =>
      rw [map_mul, map_pow, aeval_C, aeval_X]
      exact S.mul_mem (S.algebraMap_mem a) (S.pow_mem hx _)

/-- `ΨSq_N(x(Q))⁻¹ = a(x(Q)) · xG + b(x(Q))` for a Bézout pair `a Φ_N + b ΨSq_N = 1`. -/
theorem inv_ΨSq_eq {a b : k[X]}
    (hab : a * E.Φ (effLevel n : ℤ) + b * E.ΨSq (effLevel n : ℤ) = 1) :
    (aeval (ptX (Qpt E n)) (E.ΨSq (effLevel n : ℤ)))⁻¹ =
      aeval (ptX (Qpt E n)) a * xG E + aeval (ptX (Qpt E n)) b := by
  set x := ptX (Qpt E n)
  have hxΨ : xG E * aeval x (E.ΨSq (effLevel n : ℤ)) = aeval x (E.Φ (effLevel n : ℤ)) := by
    rw [xG_eq_Φ_div_ΨSq E n, div_mul_cancel₀ _ (ΨSq_eval_divisionX_ne_zero E n)]
  have hev := congrArg (aeval x) hab
  rw [map_add, map_mul, map_mul, map_one] at hev
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  calc (aeval x a * xG E + aeval x b) * aeval x (E.ΨSq (effLevel n : ℤ))
      = aeval x a * (xG E * aeval x (E.ΨSq (effLevel n : ℤ))) +
          aeval x b * aeval x (E.ΨSq (effLevel n : ℤ)) := by ring
    _ = 1 := by rw [hxΨ]; exact hev

/-- **`ΨSq_N(x(Q))⁻¹` is integral over the original `x`-line ring `k[xG]`.** -/
theorem inv_ΨSq_integral :
    IsIntegral (A₀ k (xG E)) (aeval (ptX (Qpt E n)) (E.ΨSq (effLevel n : ℤ)))⁻¹ := by
  obtain ⟨a, b, hab⟩ := isCoprime_Φ_ΨSq E (effLevel n)
  rw [inv_ΨSq_eq E n hab]
  let S := (integralClosure (A₀ k (xG E)) (Ω E)).restrictScalars k
  have hx : ptX (Qpt E n) ∈ S := ptX_integral E n
  have hG : xG E ∈ S := isIntegral_algebraMap (x := xA E)
  exact S.add_mem (S.mul_mem (aeval_mem_of_mem S hx a) hG) (aeval_mem_of_mem S hx b)

end Iut.SourceFaithful.ActualOriginalThetaDivisionChartCoprime
