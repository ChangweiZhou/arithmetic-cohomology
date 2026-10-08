import RequestProject.Parshin.IterationFifteen.PencilAlgebra

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFifteen
open IterationThirteen
variable {R : Type*} [CommRing R]

def offH (s : R) : R := s^4+2*s^3-8*s-1
def offR (s t : R) : R := (8*t-16)*s^3-12*s^2-9*s-1
def symmetricFs (t s p : R) : R := 4*s^3-(8*s+1)*p
def symmetricFp (t s p : R) : R := -(4*s^2+s+1)+2*(t+2)*p

theorem actual_symmetric_derivatives (t s p : R) :
    (Polynomial.derivative (symmetricEquation (Polynomial.C t) Polynomial.X
      (Polynomial.C p))).eval s=symmetricFs t s p ∧
    (Polynomial.derivative (symmetricEquation (Polynomial.C t) (Polynomial.C s)
      Polynomial.X)).eval p=symmetricFp t s p := by
  unfold symmetricEquation symmetricFs symmetricFp
  simp [Polynomial.derivative_mul,Polynomial.derivative_pow]
  constructor <;> ring

theorem actual_gradient_chain (t x y : R) :
    smoothingDx t x y 1=symmetricFs t (x+y) (x*y)+y*symmetricFp t (x+y) (x*y) ∧
    smoothingDy t x y 1=symmetricFs t (x+y) (x*y)+x*symmetricFp t (x+y) (x*y) := by
  unfold smoothingDx smoothingDy nodeDx nodeDy symmetricFs symmetricFp
  constructor <;> ring

theorem offH_identity (t s p : R) :
    2*offH s=(4*s^2+s+1)*symmetricFs t s p-
      (8*s+1)*(2*symmetricEquation t s p-p*symmetricFp t s p) := by
  unfold offH symmetricFs symmetricFp symmetricEquation
  ring

theorem offR_identity (t s p : R) :
    offR s t=(8*s+1)*symmetricFp t s p+2*(t+2)*symmetricFs t s p := by
  unfold offR symmetricFs symmetricFp
  ring

def offElimA (r t : R) : R := (-2114613) + (3342144) * t + (-1710976) * t^2 + (280576) * t^3 + (-4096) * t^4 + (-2725596) * r + (3990840) * r * t + (-1709440) * r * t^2 + (113152) * r * t^3 + (32768) * r * t^4 + (-4366224) * r^2 + (9014088) * r^2 * t + (-6838720) * r^2 * t^2 + (2235904) * r^2 * t^3 + (-262144) * r^2 * t^4
def offElimB (r t : R) : R := (2175363) + (-3403056) * t + (1705216) * t^2 + (-261120) * t^3 + (64233) * r + (-100488) * r * t + (50304) * r * t^2 + (-7680) * r * t^3 + (-511461) * r^2 + (800256) * r^2 * t + (-401088) * r^2 * t^2 + (61440) * r^2 * t^3 + (-272889) * r^3 + (426936) * r^3 * t + (-213952) * r^3 * t^2 + (32768) * r^3 * t^3

theorem off_elimination_certificate (r t : R) :
    offElimA r t*offH r+offElimB r t*offR r t=2*parameterA t := by
  unfold offElimA offElimB offH offR parameterA
  ring

def diagElimA (r t : R) : R := (13) + (4) * t + (11) * r + (4) * r * t
def diagElimB (r t : R) : R := (69) + (46) * t + (8) * t^2 + (-44) * r + (-38) * r * t + (-8) * r * t^2

theorem diagonal_elimination_certificate (r t : R) :
    diagElimA r t*criticalH r t+diagElimB r t*(r^2+2*r+2)=1*parameterQ t := by
  unfold diagElimA diagElimB criticalH parameterQ
  ring

theorem off_diagonal_parameter_zero {K : Type*} [Field K] {t x y : K}
    (h2 : (2:K)≠0) (hxy : x≠y) (hf : smoothing t x y 1=0)
    (hx : smoothingDx t x y 1=0) (hy : smoothingDy t x y 1=0) :
    parameterA t=0 := by
  have hchain := actual_gradient_chain t x y
  have hp : symmetricFp t (x+y) (x*y)=0 := by
    have he : (y-x)*symmetricFp t (x+y) (x*y)=0 := by
      linear_combination -hchain.1+hchain.2+hx-hy
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (Ne.symm hxy))
  have hs : symmetricFs t (x+y) (x*y)=0 := by
    rw [hx,hp] at hchain
    simpa using hchain.1.symm
  have hfs : symmetricEquation t (x+y) (x*y)=0 := by rwa [← symmetric_coordinates]
  have heH := offH_identity t (x+y) (x*y)
  rw [hs,hp,hfs] at heH
  have hH : offH (x+y)=0 :=
    (mul_eq_zero.mp (by simpa using heH)).resolve_left h2
  have hR := offR_identity t (x+y) (x*y)
  rw [hs,hp] at hR
  have hR0 : offR (x+y) t=0 := by simpa using hR
  have hc := off_elimination_certificate (x+y) t
  rw [hH,hR0] at hc
  have hden : (2:K)≠0 := h2
  exact (mul_eq_zero.mp (by simpa using hc.symm)).resolve_left hden


theorem diagonal_parameter_zero {K : Type*} [Field K] {t r : K}
    (h2 : (2:K)≠0) (hf : smoothing t r r 1=0)
    (hx : smoothingDx t r r 1=0) : t=0 ∨ parameterQ t=0 := by
  have hr : r≠0 := by
    intro h
    rw [h] at hf
    simpa [smoothing,node] using hf
  have hH : criticalH r t=0 := by
    rw [(diagonal_critical r t).1] at hx
    exact (mul_eq_zero.mp hx).resolve_left hr
  have hv := critical_value_identity r t
  rw [hf,hH] at hv
  have hprod : (r-1)*(r^2+2*r+2)=0 := by linear_combination hv
  rcases mul_eq_zero.mp hprod with he | he
  · have hr1 := sub_eq_zero.mp he
    rw [hr1] at hH
    have ht : (2:K)*t=0 := by
      unfold criticalH at hH
      linear_combination hH
    exact Or.inl ((mul_eq_zero.mp ht).resolve_left h2)
  · have hc := diagonal_elimination_certificate r t
    rw [he,hH] at hc
    exact Or.inr (by simpa using hc.symm)

theorem affine_critical_candidate_zero {K : Type*} [Field K] {t x y : K}
    (h2 : (2:K)≠0) (hf : smoothing t x y 1=0)
    (hx : smoothingDx t x y 1=0) (hy : smoothingDy t x y 1=0) :
    discriminantCandidate t=0 := by
  by_cases hxy : x=y
  · subst y
    rcases diagonal_parameter_zero h2 hf hx with ht | hq
    · simp [discriminantCandidate,ht]
    · simp [discriminantCandidate,hq]
  · have ha := off_diagonal_parameter_zero h2 hxy hf hx hy
    simp [discriminantCandidate,ha]


theorem infinity_parameter_zero {K : Type*} [Field K] {t x y : K}
    (h2 : (2:K)≠0) (hnz : x≠0 ∨ y≠0)
    (hx : smoothingDx t x y 0=0) (hy : smoothingDy t x y 0=0)
    (hz : nodeDz x y 0=0) : t+2=0 := by
  have h4 : (4:K)≠0 := by convert mul_ne_zero h2 h2 using 1 <;> norm_num
  have hxn : x≠0 := by
    intro h
    rw [h] at hy
    have he : (4:K)*y^3=0 := by simpa [smoothingDy,nodeDy] using hy
    have hy0 : y=0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left h4)
    exact hnz.elim (fun hn => hn h) (fun hn => hn hy0)
  have hyn : y≠0 := by
    intro h
    rw [h] at hx
    have he : (4:K)*x^3=0 := by simpa [smoothingDx,nodeDx] using hx
    exact hxn (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left h4))
  have hsum : x+y=0 := by
    have he : x*y*(x+y)=0 := by
      unfold nodeDz at hz
      linear_combination -hz
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hxn hyn)
  have hxy : x= -y := eq_neg_of_add_eq_zero_left hsum
  rw [hxy] at hx
  have he : (2*y^3)*(t+2)=0 := by
    unfold smoothingDx nodeDx at hx
    linear_combination -hx
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero h2 (pow_ne_zero _ hyn))

theorem projective_scaling {K : Type*} [Field K] (t x y z : K) (hz : z≠0) :
    smoothing t (x/z) (y/z) 1=smoothing t x y z/z^4 ∧
    smoothingDx t (x/z) (y/z) 1=smoothingDx t x y z/z^3 ∧
    smoothingDy t (x/z) (y/z) 1=smoothingDy t x y z/z^3 := by
  unfold smoothing smoothingDx smoothingDy node nodeDx nodeDy
  constructor
  · field_simp <;> ring
  constructor <;> field_simp <;> ring

/-- The candidate's nonvanishing excludes every actual homogeneous critical
vector in every field away from characteristic two. This is a certified
Jacobian obstruction, not a resultant-equality or stable-model theorem. -/
theorem homogeneous_critical_candidate_zero {K : Type*} [Field K] {t x y z : K}
    (h2 : (2:K)≠0) (hnz : x≠0 ∨ y≠0 ∨ z≠0)
    (hf : smoothing t x y z=0) (hx : smoothingDx t x y z=0)
    (hy : smoothingDy t x y z=0) (hz : nodeDz x y z=0) :
    discriminantCandidate t=0 := by
  by_cases hzz : z=0
  · subst z
    have hxy : x≠0 ∨ y≠0 := hnz.elim Or.inl
      (fun h => h.elim Or.inr (fun h => False.elim (h rfl)))
    have ht := infinity_parameter_zero h2 hxy hx hy hz
    simp [discriminantCandidate,ht]
  · have hs := projective_scaling t x y z hzz
    have hfs : smoothing t (x/z) (y/z) 1=0 := by rw [hs.1,hf,zero_div]
    have hxs : smoothingDx t (x/z) (y/z) 1=0 := by rw [hs.2.1,hx,zero_div]
    have hys : smoothingDy t (x/z) (y/z) 1=0 := by rw [hs.2.2,hy,zero_div]
    exact affine_critical_candidate_zero h2 hfs hxs hys

end ArithCoh.Parshin.IterationFifteen
