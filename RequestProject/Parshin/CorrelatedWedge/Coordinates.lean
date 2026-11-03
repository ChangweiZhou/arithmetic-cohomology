import RequestProject.Parshin.CorrelatedWedge.FSRows

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.CorrelatedWedge
open scoped ComplexConjugate Topology
open Filter

def rho : ℂ := (1+(Real.sqrt 3:ℂ)*Complex.I)/2
def zeta : ℂ := (1+Complex.I)/(Real.sqrt 2:ℂ)
lemma rho_relation : rho^2-rho+1=0 := by
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [rho,pow_two,Complex.div_re,Complex.div_im]
  · nlinarith
  · ring
lemma rho_conjugate : star rho=1-rho := by
  simp [rho,star_div,star_add,star_mul,Complex.star_def]
  ring
lemma zeta_norm : ‖zeta‖=1 := by
  have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  unfold zeta
  rw [norm_div]
  have h : ‖(1:ℂ)+Complex.I‖=Real.sqrt 2 := by
    norm_num [Complex.norm_def,Complex.normSq_apply]
  rw [h]
  simp [Complex.norm_real,abs_of_nonneg (Real.sqrt_nonneg 2),hn]

lemma zeta_fourth : zeta^4 = -1 := by
  have hs : (Real.sqrt 2:ℂ)^2=2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ)≤2))
  have h2 : (1+Complex.I)^2=2*Complex.I := by
    ring_nf
    simp [Complex.I_sq] <;> ring
  have h4 : (1+Complex.I)^4=(-4:ℂ) := by
    rw [show (1+Complex.I)^4=((1+Complex.I)^2)^2 by ring,h2,mul_pow]
    norm_num [Complex.I_sq]
  have hd : (Real.sqrt 2:ℂ)^4=4 := by
    rw [show (Real.sqrt 2:ℂ)^4=((Real.sqrt 2:ℂ)^2)^2 by ring,hs]
    norm_num
  unfold zeta
  rw [div_pow,h4,hd]
  norm_num
lemma grid_roots (i : Fin 12) : (zeta*gridX i)^4+1=0 := by
  rw [mul_pow,zeta_fourth]
  fin_cases i <;> norm_num [gridX,neg_pow,Complex.I_pow_four]

/-- Concrete coordinate representatives discharge the grid algebraic inputs.
The analytic root convergence is still a premise. -/
theorem concrete_correlated_fs_limit {ι : Type*} {F : Filter ι}
    (X : ι→Fin 12→ℂ) (l : ι→ℂ) (hn : ∀ i, l i ≠ 0)
    (hX : Tendsto X F (𝓝 (fun i => zeta*gridX i))) (hl : Tendsto l F (𝓝 0)) :
    Tendsto (fun t => correlatedCost (fs1 rho (X t) (l t)*canonicalScale (l t))
      (fs2 rho (X t) (l t)*quadraticScale (l t))) F (𝓝 (1/1728)) :=
  correlated_fs_limit rho zeta rho_relation rho_conjugate zeta_norm X l hn hX hl
end ArithCoh.Parshin.CorrelatedWedge
