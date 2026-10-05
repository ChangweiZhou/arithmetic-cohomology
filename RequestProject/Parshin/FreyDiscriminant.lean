module
public import RequestProject.Parshin.FreyAdaptive
public import RequestProject.Parshin.Skeleton
public import Mathlib.Data.ZMod.Basic

/-! # Elliptic quotient and the full discriminant

Weierstrass invariant formulas, unit/valuation rules, Tate uniformization and
compatible skeletal data are external inputs. The quotient polynomial,
invariants, local losses, summation, coefficient 2, and Fermat substitutions
are proved here. The elliptic equation discriminant is kept distinct from the
stable discriminant of the genus-three curve.
-/
set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin

section Algebra
variable {R : Type*} [CommRing R]

theorem elliptic_quotient {x z a b : R}
    (hcurve : z^4 = x*(x-a)*(x+b)) : (z^2)^2 = x*(x-a)*(x+b) := by
  calc (z^2)^2 = z^4 := by ring
       _ = _ := hcurve

/-- c4 from b2=4(b-a), b4=-2ab. -/
theorem elliptic_c4 (a b : R) :
    (4*(b-a))^2 - 24*(-2*a*b) = 16*(a^2+a*b+b^2) := by ring

/-- Equation discriminant from b6=0, b8=-a²b². -/
theorem elliptic_equation_discriminant (a b : R) :
    -(4*(b-a))^2*(-a^2*b^2)-8*(-2*a*b)^3 = 16*a^2*b^2*(a+b)^2 := by ring

/-- The invariant relation, checked independently of a minimal model. -/
theorem elliptic_invariant_relation (a b : R) :
    (16*(a^2+a*b+b^2))^3 -
      (-(4*(b-a))^3+36*(4*(b-a))*(-2*a*b))^2 =
        1728*(16*a^2*b^2*(a+b)^2) := by ring
end Algebra

theorem elliptic_j (a b c : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hcn : c ≠ 0) :
    (16*(a^2+a*b+b^2))^3/(16*a^2*b^2*c^2) =
      256*(a^2+a*b+b^2)^3/(a^2*b^2*c^2) := by
  field_simp
  ring

/-- At a dividing prime the quadratic numerator is a unit. Each of the
three possible divisible factors is handled algebraically in the residue field. -/
theorem elliptic_numerator_unit {K : Type*} [Field K] {a b : K}
    (hcase : (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0) ∨ (a+b = 0 ∧ a ≠ 0)) :
    a^2+a*b+b^2 ≠ 0 := by
  rcases hcase with ⟨ha,hb⟩ | ⟨hb,ha⟩ | ⟨hc,ha⟩
  · simp [ha, pow_ne_zero 2 hb]
  · simp [hb, pow_ne_zero 2 ha]
  · have hba : b = -a := by linear_combination hc
    rw [hba]
    convert pow_ne_zero 2 ha using 1
    ring

/-- This also proves oddness of the numerator at the wild prime. -/
theorem elliptic_numerator_odd (a b : ZMod 2) (hcoprime : a ≠ 0 ∨ b ≠ 0) :
    a^2+a*b+b^2 = 1 := by
  fin_cases a <;> fin_cases b <;> norm_num at *
  decide

/-- Standard multiplicative-valuation rules applied to the proved j formula. -/
theorem elliptic_j_valuation {va vb vc vtwo vs vj : ℝ}
    (hvaluation : vj = 8*vtwo+3*vs-2*va-2*vb-2*vc) (hunit : vs = 0) :
    -vj = 2*(va+vb+vc)-8*vtwo := by rw [hunit] at hvaluation; linarith

/-- Weighted sum: at 2 only min(m,4) is lost, including the case m<4. -/
theorem discriminant_loss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (two : ι) (m δ weight : ι → ℝ) {Δ logProduct : ℝ}
    (hweight : ∀ i, 0 ≤ weight i) (htwo : weight two = Real.log 2)
    (hodd : ∀ i, i ≠ two → m i ≤ δ i)
    (h2 : max (m two-4) 0 ≤ δ two)
    (hfactorization : logProduct = ∑ i, m i*weight i)
    (hstable : (∑ i, δ i*weight i) ≤ Δ) :
    logProduct-min (m two) 4*Real.log 2 ≤ Δ := by
  classical
  have hlocal : ∀ i,
      (m i-(if i=two then min (m two) 4 else 0))*weight i ≤ δ i*weight i := by
    intro i
    apply mul_le_mul_of_nonneg_right _ (hweight i)
    by_cases hi : i=two
    · subst i
      simp only [ite_true]
      have hmin : m two-min (m two) 4 = max (m two-4) 0 := by
        by_cases hm : m two ≤ 4
        · rw [min_eq_left hm, max_eq_right (by linarith)]; ring
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [hmin]
      exact h2
    · simp only [if_neg hi, sub_zero]
      exact hodd i hi
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hlocal i)
  simp_rw [sub_mul] at hs
  rw [Finset.sum_sub_distrib] at hs
  have hcorrection : (∑ i, (if i=two then min (m two) 4 else 0)*weight i) =
      min (m two) 4*Real.log 2 := by simp [ite_mul, htwo]
  rw [hcorrection, ← hfactorization] at hs
  exact hs.trans hstable

theorem discriminant_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (two : ι) (m δ weight : ι → ℝ) {Δ logProduct : ℝ}
    (hweight : ∀ i, 0 ≤ weight i) (htwo : weight two = Real.log 2)
    (hodd : ∀ i, i ≠ two → m i ≤ δ i) (h2 : max (m two-4) 0 ≤ δ two)
    (hfactorization : logProduct = ∑ i, m i*weight i)
    (hstable : (∑ i, δ i*weight i) ≤ Δ) : logProduct-4*Real.log 2 ≤ Δ := by
  have h := discriminant_loss two m δ weight hweight htwo hodd h2 hfactorization hstable
  have hmin : min (m two) 4*Real.log 2 ≤ 4*Real.log 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.log_nonneg (by norm_num))
  linarith

/-- The elementary positive-integer estimate is proved over the reals after
casting; coprimality is unnecessary. -/
theorem product_size {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : c = a+b) :
    a*b ≥ c-1 ∧ a*b ≥ c/2 ∧ c^2 ≤ 2*(a*b*c) := by
  have hprod := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have hab : c/2 ≤ a*b := by nlinarith
  refine ⟨by nlinarith, hab, ?_⟩
  have hc0 : 0 ≤ c := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hab hc0]

theorem log_c_discriminant {a b c Δ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : c = a+b) (hΔ : Real.log (a*b*c)-4*Real.log 2 ≤ Δ) :
    2*Real.log c ≤ Δ+5*Real.log 2 := by
  have hcpos : 0 < c := by linarith
  have hsize := (product_size ha hb hc).2.2
  have hlog := Real.log_le_log (show 0 < c^2 by positivity) hsize
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hlog
  norm_num at hlog
  linarith

/-- Second refinement, after the separate coefficient-5 theorem. -/
theorem refined_bmy {c h e Δ δ : ℝ} (hN : noether 3 h e Δ δ)
    (hH : h ≤ 1/2*Real.log c+refinedHeightConstant)
    (hbudget : 2*Real.log c ≤ Δ+5*Real.log 2) :
    e ≤ 2*Δ-δ+refinedBMYConstant := by
  have := refined_sum hN hH
  unfold refinedSumConstant at *
  unfold refinedBMYConstant
  linarith

theorem refined_bmy_absolute {c h e Δ δ δabs : ℝ} (hN : noether 3 h e Δ δ)
    (hH : h ≤ 1/2*Real.log c+refinedHeightConstant)
    (hbudget : 2*Real.log c ≤ Δ+5*Real.log 2) (hδ : -δ ≤ δabs) :
    e ≤ 2*Δ+δabs+refinedBMYConstant := by
  have := refined_bmy hN hH hbudget
  linarith

/-- Substituting a hypothetical Fermat solution retains the exponent. -/
theorem fermat_height {C h : ℝ} {n : ℕ}
    (hH : h ≤ 1/2*Real.log (C^n)+refinedHeightConstant) :
    h ≤ (n:ℝ)/2*Real.log C+refinedHeightConstant := by
  rw [Real.log_pow] at hH
  nlinarith

theorem fermat_discriminant {A B C Δ : ℝ} {n : ℕ}
    (hΔ : Real.log (A^n*B^n*C^n)-4*Real.log 2 ≤ Δ) :
    (n:ℝ)*Real.log (A*B*C)-4*Real.log 2 ≤ Δ := by
  have heq : A^n*B^n*C^n = (A*B*C)^n := by rw [mul_pow, mul_pow]
  rw [heq, Real.log_pow] at hΔ
  exact hΔ

theorem fermat_gate {C h hP : ℝ} {n : ℕ}
    (hH : h ≤ (n:ℝ)/2*Real.log C+refinedHeightConstant)
    (hpoint : hP = (n:ℝ)/4*Real.log C) : h ≤ 2*hP+refinedHeightConstant := by
  linarith
end ArithCoh.Parshin
