import RequestProject.Parshin.IterationTwentyOne.NodeJets

/-! Complete singular-point equations on the z=1 chart, with an independent
infinity-chart check. This does not construct the global stable family. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyNine
variable {K : Type*} [Field K] [CharZero K]

def chartDx (n x y : K) := 2*n*(x-y^2)-4*x^3
def chartDy (n x y : K) := -4*y*(n*(x-y^2)+y^2)
def chartDz (n x y : K) := 2*n*x*(x-y^2)-4
def chartSingular (n x y : K) : Prop := chartDx n x y=0 ∧ chartDy n x y=0 ∧ chartDz n x y=0

def actualPlane (n : K) : MvPolynomial (Fin 3) K :=
  IterationTwentyOne.doubleConic (MvPolynomial.C n)
    (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)

theorem actual_plane_chart_partials (n x y : K) :
    MvPolynomial.eval ![x,y,1] (MvPolynomial.pderiv 0 (actualPlane n))=chartDx n x y ∧
    MvPolynomial.eval ![x,y,1] (MvPolynomial.pderiv 1 (actualPlane n))=chartDy n x y ∧
    MvPolynomial.eval ![x,y,1] (MvPolynomial.pderiv 2 (actualPlane n))=chartDz n x y := by
  simp [actualPlane,IterationTwentyOne.doubleConic,chartDx,chartDy,chartDz]
  repeat' constructor
  all_goals ring

theorem chart_euler (n x y : K) : x*chartDx n x y+y*chartDy n x y+chartDz n x y=
    4*IterationTwentyOne.doubleConic n x y 1 := by
  unfold chartDx chartDy chartDz IterationTwentyOne.doubleConic
  ring

theorem chart_singular_on_curve {n x y : K} (h : chartSingular n x y) :
    IterationTwentyOne.doubleConic n x y 1=0 := by
  have he := chart_euler n x y
  rw [h.1,h.2.1,h.2.2] at he
  simp only [mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)

theorem chart_singular_iff (n x y : K) : chartSingular n x y ↔
    x^4=1 ∧ ((y=0 ∧ n*x^2=2) ∨
      (y≠0 ∧ y^2= -2*x^3 ∧ n*(x^2+2)=2)) := by
  constructor
  · rintro ⟨hx,hy,hz⟩
    unfold chartDx at hx
    unfold chartDy at hy
    unfold chartDz at hz
    have hx4 : x^4=1 := by linear_combination (hz-x*hx)/4
    have hx0 : x≠0 := by intro h;simpa [h] using hx4
    refine ⟨hx4,?_⟩
    by_cases hy0 : y=0
    · left
      refine ⟨hy0,?_⟩
      simp only [hy0,zero_pow (by decide : 2≠0),sub_zero] at hz
      linear_combination hz/2
    · right
      have hyq : n*(x-y^2)+y^2=0 :=
        (mul_eq_zero.mp hy).resolve_left (mul_ne_zero (by norm_num) hy0)
      have hxy : x*y^2= -2 := by linear_combination x*hyq-hz/2
      have hy2 : y^2= -2*x^3 := by
        linear_combination x^3*hxy-y^2*(hx4)
      refine ⟨hy0,hy2,?_⟩
      linear_combination hz/2+n*hxy
  · rintro ⟨hx4,hcases⟩
    have hx0 : x≠0 := by intro h;simpa [h] using hx4
    rcases hcases with ⟨hy0,hn⟩ | ⟨hy0,hy2,hn⟩
    · subst y
      have hh : n=2*x^2 := by linear_combination x^2*hn-n*hx4
      rw [hh]
      constructor
      · unfold chartDx;ring
      constructor
      · simp [chartDy]
      · unfold chartDz
        linear_combination 4*hx4
    · have hxy : x*y^2= -2 := by linear_combination x*hy2-2*hx4
      have hq : n*x*(x-y^2)=2 := by linear_combination hn-n*hxy
      have hx : chartDx n x y=0 := by
        apply mul_left_cancel₀ hx0
        change x*chartDx n x y=x*0
        unfold chartDx
        linear_combination 2*hq-4*hx4
      have hyq : n*(x-y^2)+y^2=0 := by
        apply mul_left_cancel₀ hx0
        change x*(n*(x-y^2)+y^2)=x*0
        linear_combination hq+hxy
      exact ⟨hx,by simp [chartDy,hyq],by unfold chartDz;linear_combination 2*hq⟩

/-- No omitted singular point at z=0: x=0, and n=1. -/
theorem infinity_singular {n x y : K} (hy : y≠0)
    (hx : -4*x^3=0) (hdy : 4*(n-1)*y^3=0) : x=0 ∧ n=1 := by
  have hx3 : x^3=0 := (mul_eq_zero.mp hx).resolve_left (by norm_num)
  have hx0 := eq_zero_of_pow_eq_zero hx3
  have hn : n-1=0 := by
    have hh := (mul_eq_zero.mp hdy).resolve_right (pow_ne_zero _ hy)
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  exact ⟨hx0,sub_eq_zero.mp hn⟩

theorem actual_plane_infinity_partials (n x : K) :
    MvPolynomial.eval ![x,1,0] (MvPolynomial.pderiv 0 (actualPlane n))= -4*x^3 ∧
    MvPolynomial.eval ![x,1,0] (MvPolynomial.pderiv 1 (actualPlane n))=4*(n-1) ∧
    MvPolynomial.eval ![x,1,0] (MvPolynomial.pderiv 2 (actualPlane n))= -2*n*x := by
  simp [actualPlane,IterationTwentyOne.doubleConic]
  repeat' constructor
  all_goals ring

theorem infinity_point_iff (n x : K) :
    (-4*x^3=0 ∧ 4*(n-1)=0 ∧ -2*n*x=0) ↔ x=0 ∧ n=1 := by
  constructor
  · rintro ⟨hx,hy,_⟩
    have hh : 4*(n-1)*(1:K)^3=0 := by simpa using hy
    exact infinity_singular (by norm_num) hx hh
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem infinity_parameter_transverse {t : K} (ht : t^2=1) : 2*t≠0 := by
  have ht0 : t≠0 := by intro h;simpa [h] using ht
  exact mul_ne_zero (by norm_num) ht0

/-- Every singular point on the z=1 chart lies on one of the three
parameter values; the fourth value n=1 occurs only at z=0. -/
theorem chart_critical_parameters {n x y : K} (h : chartSingular n x y) :
    n=2 ∨ n= -2 ∨ 3*n=2 := by
  obtain ⟨hx4,hcases⟩ := (chart_singular_iff n x y).mp h
  have hs : (x^2-1)*(x^2+1)=0 := by linear_combination hx4
  rcases mul_eq_zero.mp hs with hx | hx
  · have hx2 : x^2=1 := sub_eq_zero.mp hx
    rcases hcases with ⟨_,hn⟩ | ⟨_,_,hn⟩
    · left;simpa [hx2] using hn
    · right;right;linear_combination hn-(n*hx)
  · have hx2 : x^2= -1 := by linear_combination hx
    rcases hcases with ⟨_,hn⟩ | ⟨_,_,hn⟩
    · right;left;linear_combination -(hn-n*hx)
    · left;linear_combination hn-n*hx

/-- Transversality in t follows from the same critical equations;
no node-thickness or discriminant identification is supplied. -/
theorem chart_parameter_transverse {t x y : K} (h : chartSingular (t^2) x y) :
    2*t*(x-y^2)^2≠0 := by
  have hz := h.2.2
  unfold chartDz at hz
  have ht : t≠0 := by intro hh;simpa [hh] using hz
  have hq : x-y^2≠0 := by intro hh;simpa [hh] using hz
  exact mul_ne_zero (mul_ne_zero (by norm_num) ht) (pow_ne_zero _ hq)

/-- The only projective point outside Z≠0 and Y≠0 is nonsingular. -/
theorem missing_projective_point_nonsingular (n : K) :
    MvPolynomial.eval ![1,0,0] (MvPolynomial.pderiv 0 (actualPlane n))≠0 := by
  have he : MvPolynomial.eval ![1,0,0] (MvPolynomial.pderiv 0 (actualPlane n))= (-4:K) := by
    simp [actualPlane,IterationTwentyOne.doubleConic]
  rw [he]
  norm_num

end ArithCoh.Parshin.IterationTwentyNine
