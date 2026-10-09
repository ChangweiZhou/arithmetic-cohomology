import RequestProject.Parshin.PicardXLB2.Syzygies

set_option autoImplicit false
namespace ArithCoh.Parshin.PicardXLB2

/-- Exact inverse on the nonzero rational-coordinate open set, without
extracting a cube root of C. No fraction-field ring isomorphism is stipulated. -/
theorem generic_cover_recovery {K : Type*} [Field K]
    (z q y s c : K) (hz : z≠0) (hy : y≠0)
    (hbase : z*q=s^3) (hcover : y^3=z^2*c) :
    let u := y^2/z
    let v := s/u
    c≠0 ∧ u^3=z*c^2 ∧ q=c^2*v^3 ∧ y*c=u^2 ∧ u*v=s := by
  have hc : c≠0 := by
    intro he
    rw [he,mul_zero] at hcover
    exact pow_ne_zero _ hy hcover
  have hY6 : y^6=z^4*c^2 := by
    calc
      y^6=(y^3)^2 := by ring
      _=(z^2*c)^2 := by rw [hcover]
      _=z^4*c^2 := by ring
  dsimp
  refine ⟨hc,?_,?_,?_,?_⟩
  · rw [div_pow]
    apply (div_eq_iff (pow_ne_zero _ hz)).mpr
    calc
      (y^2)^3=y^6 := by ring
      _=z^4*c^2 := hY6
      _=(z*c^2)*z^3 := by ring
  · field_simp
    rw [←hbase]
    linear_combination q*hY6
  · rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ hz)).mpr
    calc
      y*c*z^2=y*(z^2*c) := by ring
      _=y*y^3 := by rw [hcover]
      _=(y^2)^2 := by ring
  · field_simp

end ArithCoh.Parshin.PicardXLB2
