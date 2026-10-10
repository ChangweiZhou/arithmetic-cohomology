import RequestProject.Parshin.PicardXLB.NodeAlgebra

set_option autoImplicit false
namespace ArithCoh.Parshin.PicardXLB

/-- Converse rational recovery on the explicit nonzero open set. This proves
both directions of the chart algebra, without declaring a fraction-field or
normalization isomorphism before those rings have been constructed. -/
theorem cover_coordinates_recover {K : Type*} [Field K]
    (z y q s : K) (hz : z≠0) (hy : y≠0)
    (hbase : z*q=s^3) (hcover : y^3=z^2-s^6) :
    let u := z/y
    let v := s/u
    nodeUnit q≠0 ∧ nodeUnit q*u^3=z ∧ nodeUnit q*u^2=y ∧
      u*v=s ∧ v^3=q*nodeUnit q := by
  have hs6 : s^6=z^2*q^2 := by
    calc
      s^6=(s^3)^2 := by ring
      _=(z*q)^2 := by rw [hbase]
      _=z^2*q^2 := by ring
  have he : y^3=nodeUnit q*z^2 := by
    rw [hs6] at hcover
    unfold nodeUnit
    linear_combination hcover
  have hA : nodeUnit q≠0 := by
    intro h
    rw [h,zero_mul] at he
    exact pow_ne_zero _ hy he
  dsimp
  refine ⟨hA,?_,?_,?_,?_⟩
  · field_simp
    linear_combination -he
  · field_simp
    linear_combination -he
  · field_simp
  · rw [div_div_eq_mul_div]
    rw [div_pow,mul_pow,he,←hbase]
    field_simp
    <;> ring

end ArithCoh.Parshin.PicardXLB
