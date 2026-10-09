import RequestProject.Parshin.IterationTwentyOne.NodeJets

/-! Complete necessary singular support for the Ciani family over any field
where 2 is nonzero; actual Jacobian exclusion away from the four bad factors. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ArithCoh.Parshin.IterationTwentyOne

variable {K : Type*} [Field K]

theorem ciani_parameter_difference (n d u v w : K) :
    ciani (n+d) u v w-ciani n u v w=d*(u^2-v^2-w^2)^2 := by unfold ciani;ring

theorem ciani_critical_support (h2 : (2:K)≠0) {n u v w : K}
    (hnz : u≠0 ∨ v≠0 ∨ w≠0)
    (hu : cianiDu n u v w=0) (hv : cianiDv n u v w=0) (hw : cianiDw n u v w=0) :
    n-2=0 ∨ n-1=0 ∨ 3*n-2=0 ∨ n+2=0 := by
  have h4 : (4:K)≠0 := by convert mul_ne_zero h2 h2 using 1 <;> norm_num
  have h16 : (16:K)≠0 := by convert mul_ne_zero h4 h4 using 1 <;> norm_num
  have hU (h : u≠0) : (n-2)*u^2+(-n-6)*v^2-n*w^2=0 := by
    have he : 4*u*((n-2)*u^2+(-n-6)*v^2-n*w^2)=0 := by
      unfold cianiDu at hu
      linear_combination hu
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero h4 h)
  have hV (h : v≠0) : (-n-6)*u^2+(n-2)*v^2+n*w^2=0 := by
    have he : 4*v*((-n-6)*u^2+(n-2)*v^2+n*w^2)=0 := by
      unfold cianiDv at hv
      linear_combination hv
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero h4 h)
  have hW (h : w≠0) : -n*u^2+n*v^2+(n-1)*w^2=0 := by
    have he : 4*w*(-n*u^2+n*v^2+(n-1)*w^2)=0 := by
      unfold cianiDw at hw
      linear_combination hw
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero h4 h)
  unfold cianiDu at hu
  by_cases u0 : u=0
  · subst u
    by_cases v0 : v=0
    · subst v
      have w0 : w≠0 := by simpa using hnz
      have hh := hW w0
      simp only [zero_pow (by decide : 2≠0),mul_zero,sub_zero,zero_add,add_zero] at hh
      exact Or.inr (Or.inl ((mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ w0)))
    · by_cases w0 : w=0
      · subst w
        have hh := hV v0
        simp only [zero_pow (by decide : 2≠0),mul_zero,zero_add,add_zero] at hh
        exact Or.inl ((mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ v0))
      · have a := hV v0
        have b := hW w0
        have he : (2-3*n)*v^2=0 := by linear_combination (n-1)*a-n*b
        have hh := (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ v0)
        exact Or.inr (Or.inr (Or.inl (by linear_combination -hh)))
  · by_cases v0 : v=0
    · subst v
      by_cases w0 : w=0
      · subst w
        have hh := hU u0
        simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero,sub_zero] at hh
        exact Or.inl ((mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ u0))
      · have a := hU u0
        have b := hW w0
        have he : (2-3*n)*u^2=0 := by linear_combination (n-1)*a+n*b
        have hh := (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ u0)
        exact Or.inr (Or.inr (Or.inl (by linear_combination -hh)))
    · by_cases w0 : w=0
      · subst w
        have a := hU u0
        have b := hV v0
        have he : (-16)*(n+2)*u^2=0 := by linear_combination (n-2)*a-(-n-6)*b
        have hh := (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ u0)
        exact Or.inr (Or.inr (Or.inr ((mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr h16))))
      · have a := hU u0
        have b := hV v0
        have c := hW w0
        have he : (-16)*(n-2)*u^2=0 := by
          linear_combination (2-3*n)*a+(5*n-6)*b-8*n*c
        have hh := (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ u0)
        exact Or.inl ((mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr h16))

theorem ciani_jacobian_exclusion (h2 : (2:K)≠0) {n u v w : K}
    (hnz : u≠0 ∨ v≠0 ∨ w≠0) (hdisc : planeDiscriminantCandidate n≠0) :
    ¬(cianiDu n u v w=0 ∧ cianiDv n u v w=0 ∧ cianiDw n u v w=0) := by
  rintro ⟨hu,hv,hw⟩
  rcases ciani_critical_support h2 hnz hu hv hw with h | h | h | h
  all_goals apply hdisc; simp [planeDiscriminantCandidate,h]

/-- Geometric Jacobian exclusion over every characteristic-zero extension
field, for each integer N>=3, rather than only over rational points. -/
theorem integer_fiber_no_critical [CharZero K] (N : ℤ) (hN : 3≤N)
    {u v w : K} (hnz : u≠0 ∨ v≠0 ∨ w≠0) :
    ¬(cianiDu ((N:K)^2) u v w=0 ∧ cianiDv ((N:K)^2) u v w=0 ∧
      cianiDw ((N:K)^2) u v w=0) := by
  have hs : 9≤N^2 := by nlinarith
  have hp : 0<planeDiscriminantCandidate (N^2) := by
    unfold planeDiscriminantCandidate
    have h1 : 0<N^2-2 := by linarith
    have h2 : 0<N^2-1 := by linarith
    have h3 : 0<3*N^2-2 := by linarith
    have h4 : 0<N^2+2 := by linarith
    positivity
  have hk : planeDiscriminantCandidate ((N:K)^2)≠0 := by
    have hcast : ((planeDiscriminantCandidate (N^2):ℤ):K)≠0 := Int.cast_ne_zero.mpr hp.ne'
    simpa [planeDiscriminantCandidate] using hcast
  exact ciani_jacobian_exclusion (by norm_num) hnz hk

/-- The reduced Fermat equation has no nonzero critical point in any field
where 2 is nonzero, via the same complete Jacobian test. -/
theorem denominator_fiber_no_critical (h2 : (2:K)≠0) {u v w : K}
    (hnz : u≠0 ∨ v≠0 ∨ w≠0) :
    ¬(cianiDu (0:K) u v w=0 ∧ cianiDv (0:K) u v w=0 ∧ cianiDw (0:K) u v w=0) := by
  rintro ⟨hu,hv,hw⟩
  have hh := ciani_critical_support h2 hnz hu hv hw
  simpa [h2] using hh

end ArithCoh.Parshin.IterationTwentyOne
