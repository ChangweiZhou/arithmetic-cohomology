import RequestProject.Parshin.IterationEighteen.K4Graph

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace ArithCoh.Parshin.IterationEighteen

/-- Exact edge resistance polynomials generated from the proved endpoint
resistances and Foster correction. -/
theorem unit_edge_profiles (e : Fin 6) (x : ℝ) :
    edgeResistance 1 0 e x=
      if src e=0 then x-x^2/2 else 1/2+x*(1-x)/2 := by
  fin_cases e <;> norm_num [edgeResistance,resistance,src,dst,Fin.ext_iff] <;> ring

theorem adjacent_profile_derivative (x : ℝ) :
    HasDerivAt (fun x : ℝ => x-x^2/2) (1-x) x := by
  convert (hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).div_const 2) using 1 <;> simp only [id_eq,Pi.sub_apply,Pi.add_apply] <;> ring

theorem opposite_profile_derivative (x : ℝ) :
    HasDerivAt (fun x : ℝ => 1/2+x*(1-x)/2) ((1-2*x)/2) x := by
  convert (hasDerivAt_const x (1/2:ℝ)).add
    (((hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))).div_const 2)
    using 1 <;> simp only [id_eq,Pi.sub_apply,Pi.add_apply] <;> ring

theorem adjacent_energy_integral : (∫ x : ℝ in 0..1, (1-x)^2)=(1/3:ℝ) := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => x-x^2+x^3/3) ((1-x)^2) x := by
    convert ((hasDerivAt_id x).sub ((hasDerivAt_id x).pow 2)).add
      (((hasDerivAt_id x).pow 3).div_const 3) using 1 <;> simp only [id_eq,Pi.sub_apply,Pi.add_apply] <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (show IntervalIntegrable (fun x : ℝ => (1-x)^2) volume 0 1 from
      (by fun_prop : Continuous (fun x : ℝ => (1-x)^2)).intervalIntegrable _ _)
  norm_num at h ⊢
  exact h

theorem opposite_energy_integral : (∫ x : ℝ in 0..1, ((1-2*x)/2)^2)=(1/12:ℝ) := by
  have hd (x : ℝ) :
      HasDerivAt (fun x : ℝ => (x-2*x^2+(4/3)*x^3)/4) (((1-2*x)/2)^2) x := by
    convert (((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).const_mul 2)).add
      (((hasDerivAt_id x).pow 3).const_mul (4/3))).div_const 4 using 1 <;> simp only [id_eq,Pi.sub_apply,Pi.add_apply] <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (show IntervalIntegrable (fun x : ℝ => ((1-2*x)/2)^2) volume 0 1 from
      (by fun_prop : Continuous (fun x : ℝ => ((1-2*x)/2)^2)).intervalIntegrable _ _)
  norm_num at h ⊢
  exact h

theorem unit_edge_energy_integral (e : Fin 6) :
    (∫ x : ℝ in 0..1, (deriv (edgeResistance 1 0 e) x)^2)=
      if src e=0 then (1/3:ℝ) else 1/12 := by
  by_cases he : src e=0
  · have hf : edgeResistance 1 0 e=(fun x : ℝ => x-x^2/2) := by
      funext x;rw [unit_edge_profiles,if_pos he]
    rw [hf,if_pos he]
    simp_rw [(adjacent_profile_derivative _).deriv]
    exact adjacent_energy_integral
  · have hf : edgeResistance 1 0 e=(fun x : ℝ => 1/2+x*(1-x)/2) := by
      funext x;rw [unit_edge_profiles,if_neg he]
    rw [hf,if_neg he]
    simp_rw [(opposite_profile_derivative _).deriv]
    exact opposite_energy_integral

/-- The finite graph formula agrees with the actual six polynomial
Dirichlet integrals. No floating point or numerical quadrature enters. -/
theorem unit_tau_integral :
    (1/4)*(∑ e : Fin 6, ∫ x : ℝ in 0..1, (deriv (edgeResistance 1 0 e) x)^2)=tau 1 0 := by
  simp_rw [unit_edge_energy_integral]
  rw [tau_value (by norm_num)]
  have h10 : (1:Fin 4)≠0 := by decide
  have h20 : (2:Fin 4)≠0 := by decide
  norm_num [src,Fin.sum_univ_succ,h10,h20]

end ArithCoh.Parshin.IterationEighteen
