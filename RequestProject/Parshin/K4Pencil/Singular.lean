module
public import RequestProject.Parshin.K4Pencil.BadSupport
public import RequestProject.Parshin.K4Pencil.Parameter
public import RequestProject.Parshin.K4Pencil.AlgebraicTests
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.K4Pencil
variable {K : Type*} [Field K]

theorem critical_equations {n x y : K}
    (h₁ : g₁ x y = 0) (h₂ : g₂ x y = 0)
    (hz : n*(x*y*(x+y+2)) = -12)
    (hx : x ≠ 0) (hy : y ≠ 0) (hs : x+y+2 ≠ 0) (h4 : (4:K) ≠ 0) :
    partialX n x y 1 = 0 ∧ partialY n x y 1 = 0 ∧
      partialZ n x y 1 = 0 ∧ pencil n x y 1 = 0 := by
  have hX : (x*(x+y+2))*partialX n x y 1 = 0 := by
    unfold g₁ at h₁
    unfold partialX
    linear_combination 4*h₁+(2*x+y+1)*hz
  have hY : (y*(x+y+2))*partialY n x y 1 = 0 := by
    unfold g₂ at h₂
    unfold partialY
    linear_combination 4*h₂+(x+2*y+1)*hz
  have hfx := (mul_eq_zero.mp hX).resolve_left (mul_ne_zero hx hs)
  have hfy := (mul_eq_zero.mp hY).resolve_left (mul_ne_zero hy hs)
  have hfz : partialZ n x y 1 = 0 := by unfold partialZ; linear_combination hz
  have he := pencil_euler n x y 1
  rw [hfx,hfy,hfz] at he
  simp only [mul_zero,zero_add] at he
  exact ⟨hfx,hfy,hfz,(mul_eq_zero.mp he.symm).resolve_left h4⟩

theorem root_denominators {y : K} (hB : (B:K) ≠ 0) (hq : q y = 0) :
    a y ≠ 0 ∧ b y ≠ 0 ∧ y ≠ 0 ∧ y-1 ≠ 0 := by
  have h := denominator_nonzero hq (denominator_constant_nonzero hB)
  simp only [ne_eq,mul_eq_zero,not_or] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem critical_root_is_singular {y : K} (hB : (B:K) ≠ 0) (hq : q y = 0) :
    partialX (Ncoord y) (Xcoord y) y 1 = 0 ∧
    partialY (Ncoord y) (Xcoord y) y 1 = 0 ∧
    partialZ (Ncoord y) (Xcoord y) y 1 = 0 ∧
    pencil (Ncoord y) (Xcoord y) y 1 = 0 := by
  rcases root_denominators hB hq with ⟨ha,hb,hy,h1⟩
  have h3 := bad_factor_3 hB
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K) = 2*2 by norm_num]
    exact mul_ne_zero (bad_factor_2 hB) (bad_factor_2 hB)
  have h6 : (6:K) ≠ 0 := by
    rw [show (6:K) = 2*3 by norm_num]
    exact mul_ne_zero (bad_factor_2 hB) h3
  have h₁ : g₁ (Xcoord y) y = 0 := by
    have h := elimination_rational ha
    rw [hq,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha)
  have h₂ : g₂ (Xcoord y) y = 0 := by
    rw [second_elimination]
    unfold Xcoord
    field_simp
    <;> ring
  have hx : Xcoord y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  have hs : Xcoord y+y+2 ≠ 0 := by
    have he : Xcoord y+y+2 = 3*(y-1)/a y := by
      unfold Xcoord
      field_simp [ha]
      linear_combination coordinate_denominator_identity y
    rw [he]
    exact div_ne_zero (mul_ne_zero h3 h1) ha
  exact critical_equations h₁ h₂ (parameter_formula ha hy hb h1 h3) hx hy hs h4

theorem critical_root_parameter {y : K} (hB : (B:K) ≠ 0) (hq : q y = 0) :
    D (Ncoord y) = 0 := by
  rcases root_denominators hB hq with ⟨ha,hb,hy,h1⟩
  have h24 : (24:K) ≠ 0 := by
    rw [show (24:K) = 2^3*3 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ (bad_factor_2 hB)) (bad_factor_3 hB)
  exact parameter_root h24 (by unfold U; exact mul_ne_zero (mul_ne_zero hy hb) h1) hq

theorem affine_singular_parameter {n x y : K} (hB : (B:K) ≠ 0)
    (hX : partialX n x y 1 = 0) (hY : partialY n x y 1 = 0)
    (hZ : partialZ n x y 1 = 0) : D n = 0 := by
  have h2 := bad_factor_2 hB
  have h3 := bad_factor_3 hB
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K) = 2*2 by norm_num]
    exact mul_ne_zero h2 h2
  have h6 : (6:K) ≠ 0 := by
    rw [show (6:K) = 2*3 by norm_num]
    exact mul_ne_zero h2 h3
  have h12 : (12:K) ≠ 0 := by
    rw [show (12:K) = 4*3 by norm_num]
    exact mul_ne_zero h4 h3
  have hz : n*(x*y*(x+y+2)) = -12 := by
    unfold partialZ at hZ
    linear_combination hZ
  have hp : x*y*(x+y+2) ≠ 0 := by
    intro hp
    rw [hp,mul_zero] at hz
    exact (neg_ne_zero.mpr h12) hz.symm
  have h₁ : g₁ x y = 0 := by
    have hg : 4*g₁ x y = 0 := by
      unfold g₁
      unfold partialX at hX
      linear_combination x*(x+y+2)*hX-(2*x+y+1)*hz
    exact (mul_eq_zero.mp hg).resolve_left h4
  have h₂ : a y*x+b y = 0 := by
    have hg : 4*g₂ x y = 0 := by
      unfold g₂
      unfold partialY at hY
      linear_combination y*(x+y+2)*hY-(x+2*y+1)*hz
    rw [← second_elimination]
    exact (mul_eq_zero.mp hg).resolve_left h4
  have ha : a y ≠ 0 := by
    intro ha
    have hb : b y = 0 := by simpa [ha] using h₂
    have hid := coordinate_denominator_identity y
    rw [ha,hb] at hid
    have hy1 : y = 1 := by
      have hm : 3*(y-1) = 0 := by simpa using hid.symm
      have := (mul_eq_zero.mp hm).resolve_left h3
      linear_combination this
    rw [hy1] at ha
    norm_num [a] at ha
  have hx : Xcoord y = x := by
    unfold Xcoord
    field_simp [ha]
    linear_combination -h₂
  have hq : q y = 0 := by
    have he := elimination_rational ha
    rw [hx,h₁,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left h6
  rcases root_denominators hB hq with ⟨_,hb,hy,h1⟩
  have hNc := parameter_formula ha hy hb h1 h3
  rw [hx] at hNc
  have heq : Ncoord y = n := by
    apply mul_right_cancel₀ hp
    exact hNc.trans hz.symm
  rw [← heq]
  exact critical_root_parameter hB hq

theorem singular_coordinates_nonzero {n x y z : K} (hB : (B:K) ≠ 0)
    (hpoint : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hX : partialX n x y z = 0) (hY : partialY n x y z = 0)
    (hZ : partialZ n x y z = 0) : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have h2 := bad_factor_2 hB
  have h3 := bad_factor_3 hB
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K) = 2*2 by norm_num]
    exact mul_ne_zero h2 h2
  have h8 : (8:K) ≠ 0 := by
    rw [show (8:K) = 2^3 by norm_num]
    exact pow_ne_zero _ h2
  have h12 : (12:K) ≠ 0 := by
    rw [show (12:K) = 4*3 by norm_num]
    exact mul_ne_zero h4 h3
  have cube_zero (v k : K) (hk : k ≠ 0) (h : k*v^3 = 0) : v = 0 := by
    by_contra hv
    exact (mul_ne_zero hk (pow_ne_zero _ hv)) h
  constructor
  · intro hx
    have hy := cube_zero y 8 h8 (by simpa [partialY,hx] using hY)
    have hz := cube_zero z 12 h12 (by simpa [partialZ,hx] using hZ)
    simp [hx,hy,hz] at hpoint
  constructor
  · intro hy
    have hx := cube_zero x 4 h4 (by simpa [partialX,hy] using hX)
    have hz := cube_zero z 12 h12 (by simpa [partialZ,hy] using hZ)
    simp [hx,hy,hz] at hpoint
  · intro hz
    have hx := cube_zero x 4 h4 (by simpa [partialX,hz] using hX)
    have hy := cube_zero y 8 h8 (by simpa [partialY,hz] using hY)
    simp [hx,hy,hz] at hpoint

theorem homogeneous_singular_parameter {n x y z : K} (hB : (B:K) ≠ 0)
    (hpoint : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hX : partialX n x y z = 0) (hY : partialY n x y z = 0)
    (hZ : partialZ n x y z = 0) : D n = 0 := by
  have hz := (singular_coordinates_nonzero hB hpoint hX hY hZ).2.2
  have heX : partialX n (x/z) (y/z) 1 = partialX n x y z/z^3 := by
    unfold partialX
    field_simp [hz]
    <;> ring
  have heY : partialY n (x/z) (y/z) 1 = partialY n x y z/z^3 := by
    unfold partialY
    field_simp [hz]
    <;> ring
  have heZ : partialZ n (x/z) (y/z) 1 = partialZ n x y z/z^3 := by
    unfold partialZ
    field_simp [hz]
    <;> ring
  apply affine_singular_parameter hB
  · rw [heX,hX,zero_div]
  · rw [heY,hY,zero_div]
  · rw [heZ,hZ,zero_div]

/-- Algebraic nondegeneracy and transversality tests; interpreting a
nonzero affine Hessian as an ordinary node remains standard geometry. -/
theorem critical_root_tests {y : K} (hB : (B:K) ≠ 0) (hq : q y = 0) :
    criticalDerivative y ≠ 0 ∧ hessianNumerator y ≠ 0 ∧ transversality y ≠ 0 :=
  ⟨criticalDerivative_nonzero hq (criticalDerivative_constant_nonzero hB),
   hessianNumerator_nonzero hq (hessianNumerator_constant_nonzero hB),
   transversality_nonzero hq (transversality_constant_nonzero hB)⟩

theorem critical_root_hessian_and_direction {y : K} (hB : (B:K) ≠ 0) (hq : q y = 0) :
    affineHessian (Ncoord y) (Xcoord y) y ≠ 0 ∧ infinityForm (Xcoord y) y 1 ≠ 0 := by
  rcases root_denominators hB hq with ⟨ha,hb,hy,h1⟩
  have ht := critical_root_tests hB hq
  constructor
  · intro hzero
    have hc := hessian_clearing ha hb hy h1
    rw [hzero,mul_zero] at hc
    exact ht.2.1 hc.symm
  · rw [parameter_direction ha]
    have he : transversality y = 3-2*y^3 := by unfold transversality; ring
    rw [he] at ht
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) (pow_ne_zero _ hy)) ht.2.2)
      (pow_ne_zero _ ha)

theorem parameter_root_simple {n : K} (hB : (B:K) ≠ 0) (hD : D n = 0) :
    parameterDerivative n ≠ 0 :=
  parameterDerivative_nonzero hD (parameterDerivative_constant_nonzero hB)
end ArithCoh.Parshin.K4Pencil
