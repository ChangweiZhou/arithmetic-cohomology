import RequestProject.Parshin.IterationTwentyNine.ChartClassification

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyNine
variable {K : Type*} [Field K] [CharZero K]

def chartHessian (n x y : K) : K :=
  (2*n-12*x^2)*(-4*n*x+12*(n-1)*y^2)-16*n^2*y^2

theorem actual_plane_chart_hessian (n x y : K) :
    MvPolynomial.eval ![x,y,1] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (actualPlane n))) *
    MvPolynomial.eval ![x,y,1] (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (actualPlane n))) -
    (MvPolynomial.eval ![x,y,1] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (actualPlane n))))^2=
      chartHessian n x y := by
  simp [actualPlane,IterationTwentyOne.doubleConic,chartHessian]
  ring

theorem axis_hessian {n x : K} (hx4 : x^4=1) (hn : n*x^2=2) :
    chartHessian n x 0=64*x := by
  have hn' : n=2*x^2 := by linear_combination x^2*hn-n*hx4
  rw [chartHessian,hn']
  linear_combination 64*x*hx4

theorem paired_hessian_positive {n x y : K} (hx2 : x^2=1)
    (hy2 : y^2= -2*x^3) (hn : n*(x^2+2)=2) :
    chartHessian n x y= -(128/3)*x := by
  have hn' : n=2/3 := by linear_combination (hn-n*(hx2))/3
  have hx3 : x^3=x := by simpa [pow_succ,hx2]
  rw [chartHessian,hn',hx2,hy2,hx3]
  ring

theorem paired_hessian_negative {n x y : K} (hx2 : x^2= -1)
    (hy2 : y^2= -2*x^3) (hn : n*(x^2+2)=2) :
    chartHessian n x y=128*x := by
  have hn' : n=2 := by linear_combination hn-n*(hx2)
  have hx3 : x^3= -x := by simpa [pow_succ,hx2]
  rw [chartHessian,hn',hx2,hy2,hx3]
  ring

theorem all_chart_hessians_nonzero {n x y : K} (h : chartSingular n x y) :
    chartHessian n x y≠0 := by
  obtain ⟨hx4,hcases⟩ := (chart_singular_iff n x y).mp h
  have hx0 : x≠0 := by intro hz;simpa [hz] using hx4
  rcases hcases with ⟨rfl,hn⟩ | ⟨_,hy2,hn⟩
  · rw [axis_hessian hx4 hn]
    exact mul_ne_zero (by norm_num) hx0
  · have hs : (x^2-1)*(x^2+1)=0 := by linear_combination hx4
    rcases mul_eq_zero.mp hs with hx | hx
    · rw [paired_hessian_positive (sub_eq_zero.mp hx) hy2 hn]
      exact mul_ne_zero (by norm_num) hx0
    · have hx2 : x^2= -1 := by linear_combination hx
      rw [paired_hessian_negative hx2 hy2 hn]
      exact mul_ne_zero (by norm_num) hx0

/-- The remaining point [0:1:0] has a nonzero actual x,z Hessian. -/
theorem actual_infinity_hessian :
    MvPolynomial.eval ![0,1,0] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (actualPlane (1:K)))) *
    MvPolynomial.eval ![0,1,0] (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 (actualPlane (1:K)))) -
    (MvPolynomial.eval ![0,1,0] (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 (actualPlane (1:K)))))^2=
      (-4:K) := by
  simp [actualPlane,IterationTwentyOne.doubleConic]
  ring

end ArithCoh.Parshin.IterationTwentyNine
