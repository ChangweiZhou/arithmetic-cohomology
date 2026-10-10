module
public import RequestProject.Parshin.OddCompensation.Charts
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.OddCompensation
variable {K : Type*} [Field K]

/-- Exact affine critical-locus classification in odd characteristic. -/
theorem critical_locus (a y z : K) (ha : a ≠ 0) (h2 : (2:K) ≠ 0) :
    (planeEquation a y z = 0 ∧ planeFy y z = 0 ∧ planeFz a y z = 0) ↔
    (y = 0 ∧ 2*a^2*z^2 = 1 ∧ 4*a^4 = 1) := by
  have h4 : (4:K) ≠ 0 := by convert pow_ne_zero 2 h2 using 1 <;> norm_num
  constructor
  · rintro ⟨hF, hy, hz⟩
    have hyz : y = 0 ∨ z-y^2 = 0 := by
      have hh : (-4:K)*(y*(z-y^2)) = 0 := by simpa [planeFy, mul_assoc] using hy
      exact mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr h4))
    have hy0 : y = 0 := by
      rcases hyz with hy0 | hyr
      · exact hy0
      · have hz' : (-4*a^2)*z^3 = 0 := by
          simpa [planeFz, hyr] using hz
        have hzp : z^3 = 0 := (mul_eq_zero.mp hz').resolve_left
          (mul_ne_zero (neg_ne_zero.mpr h4) (pow_ne_zero _ ha))
        have hz0 : z = 0 := by
          by_contra hne
          exact pow_ne_zero 3 hne hzp
        have hyp : y^2 = 0 := by rw [hz0] at hyr; linear_combination -hyr
        by_contra hne
        exact pow_ne_zero 2 hne hyp
    have hz0 : z ≠ 0 := by
      intro hz0
      have hh : a^2 = 0 := by simpa [planeEquation, hy0, hz0] using hF
      exact pow_ne_zero _ ha hh
    have hcrit : 2*a^2*z^2 = 1 := by
      have hh : 2*z*(1-2*a^2*z^2) = 0 := by
        have hh := hz
        rw [hy0] at hh
        dsimp [planeFz] at hh
        linear_combination hh
      have he := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero h2 hz0)
      linear_combination -he
    have hd := critical_value a z hcrit
    have hF0 : planeEquation a 0 z = 0 := by simpa [hy0] using hF
    rw [hF0, mul_zero] at hd
    exact ⟨hy0, hcrit, by linear_combination hd⟩
  · rintro ⟨rfl, hcrit, hd⟩
    have hv := critical_value a z hcrit
    have hF : planeEquation a 0 z = 0 := by
      rw [hd, sub_self] at hv
      exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero h4 (pow_ne_zero _ ha))
    exact ⟨hF, critical_gradient a z hcrit⟩

theorem no_affine_critical_points (a y z : K) (ha : a ≠ 0) (h2 : (2:K) ≠ 0)
    (hd : 4*a^4 ≠ 1) (hF : planeEquation a y z = 0) :
    planeFy y z ≠ 0 ∨ planeFz a y z ≠ 0 := by
  by_contra hn
  push_neg at hn
  exact hd ((critical_locus a y z ha h2).mp ⟨hF, hn⟩).2.2

/-- When a critical root exists, its negative is distinct and both Hessians
are nonzero. Existence over an algebraic closure and formal-Morse thickness
are separate geometric steps. -/
theorem distinct_critical_pair (a z : K) (h2 : (2:K) ≠ 0)
    (hc : 2*a^2*z^2 = 1) (hd : 4*a^4 = 1) :
    z ≠ -z ∧
    (planeEquation a 0 z = 0 ∧ planeFy 0 z = 0 ∧ planeFz a 0 z = 0) ∧
    (planeEquation a 0 (-z) = 0 ∧ planeFy 0 (-z) = 0 ∧ planeFz a 0 (-z) = 0) ∧
    16*z ≠ 0 ∧ 16*(-z) ≠ 0 := by
  have ha : a ≠ 0 := by intro ha; simp [ha] at hc
  have hz : z ≠ 0 := by intro hz; simp [hz] at hc
  have hneg : 2*a^2*(-z)^2 = 1 := by simpa using hc
  refine ⟨?_, (critical_locus a 0 z ha h2).mpr ⟨rfl, hc, hd⟩,
    (critical_locus a 0 (-z) ha h2).mpr ⟨rfl, hneg, hd⟩,
    critical_hessian_nonzero a z hc h2, critical_hessian_nonzero a (-z) hneg h2⟩
  intro he
  have hh : 2*z = 0 := by linear_combination he
  exact mul_ne_zero h2 hz hh

end ArithCoh.Parshin.OddCompensation
