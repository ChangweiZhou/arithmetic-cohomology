import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Actual positive-real rescaling of the Picard equation and its differential
coefficients. Metric continuity is not a consequence of these algebraic
identities and remains explicit in the continuous-function consumer. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationForty
open Filter Set Matrix
open scoped Topology

/-- The coefficient of X after rescaling x=t^(1/4)X and y=t^(1/3)Y. -/
def limitCoefficient (t : ℝ) : ℝ := t^(-3/4:ℝ)

lemma scaling_powers {t : ℝ} (ht : 0<t) :
    (t^(1/4:ℝ))^4=t ∧ (t^(1/3:ℝ))^3=t ∧
      t^(1/4:ℝ)=t*limitCoefficient t := by
  constructor
  · rw [←Real.rpow_mul_natCast ht.le];norm_num
  constructor
  · rw [←Real.rpow_mul_natCast ht.le];norm_num
  · unfold limitCoefficient
    calc
      t^(1/4:ℝ)=t^((1:ℝ)+(-3/4)) := by norm_num
      _=t^(1:ℝ)*t^(-3/4:ℝ) := Real.rpow_add ht _ _
      _=t*t^(-3/4:ℝ) := by rw [Real.rpow_one]

/-- The actual equation identity holds for arbitrary complex coordinates. -/
theorem picard_rescaling {t : ℝ} (ht : 0<t) (X Y : ℂ) :
    (((t^(1/3:ℝ):ℝ):ℂ)*Y)^3-(((t^(1/4:ℝ):ℝ):ℂ)*X)^4-
      ((t^(1/4:ℝ):ℝ):ℂ)*X-(t:ℂ)=
    (t:ℂ)*(Y^3-X^4-1-(limitCoefficient t:ℂ)*X) := by
  have hp := scaling_powers ht
  have h4 : ((t^(1/4:ℝ):ℝ):ℂ)^4=(t:ℂ) := by exact_mod_cast hp.1
  have h3 : ((t^(1/3:ℝ):ℝ):ℂ)^3=(t:ℂ) := by exact_mod_cast hp.2.1
  have h1 : ((t^(1/4:ℝ):ℝ):ℂ)=(t:ℂ)*(limitCoefficient t:ℂ) := by
    exact_mod_cast hp.2.2
  rw [mul_pow,mul_pow,h3,h4,h1]
  ring

theorem picard_rescaling_iff {t : ℝ} (ht : 0<t) (X Y : ℂ) :
    (((t^(1/3:ℝ):ℝ):ℂ)*Y)^3=
      (((t^(1/4:ℝ):ℝ):ℂ)*X)^4+((t^(1/4:ℝ):ℝ):ℂ)*X+(t:ℂ) ↔
      Y^3=X^4+1+(limitCoefficient t:ℂ)*X := by
  have he := picard_rescaling ht X Y
  have htn : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  constructor
  · intro h
    have hz : (t:ℂ)*(Y^3-X^4-1-(limitCoefficient t:ℂ)*X)=0 := by rw [←he,h];ring
    have := (mul_eq_zero.mp hz).resolve_left htn
    linear_combination this
  · intro h
    have hz : (t:ℂ)*(Y^3-X^4-1-(limitCoefficient t:ℂ)*X)=0 := by rw [h];ring
    rw [←he] at hz
    linear_combination hz

/-- The differential d(t^(1/4)X) has the actual constant derivative t^(1/4). -/
theorem rescaled_x_derivative (t X : ℝ) :
    HasDerivAt (fun x : ℝ=>t^(1/4:ℝ)*x) (t^(1/4:ℝ)) X := by
  simpa using (hasDerivAt_id X).const_mul (t^(1/4:ℝ))

/-- Scalar multipliers of dx/y^2, x dx/y^2, dx/y, respectively. This definition
computes formal pullback coefficients, not regularity of those differentials. -/
def differentialScales (t : ℝ) : Fin 3→ℝ :=
  ![t^(1/4:ℝ)/(t^(1/3:ℝ))^2,
    (t^(1/4:ℝ))^2/(t^(1/3:ℝ))^2,t^(1/4:ℝ)/t^(1/3:ℝ)]

theorem differential_scales {t : ℝ} (ht : 0<t) :
    differentialScales t= ![t^(-5/12:ℝ),t^(-1/6:ℝ),t^(-1/12:ℝ)] := by
  funext i
  fin_cases i <;> simp only [differentialScales,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two]
  · rw [←Real.rpow_mul_natCast ht.le,←Real.rpow_sub ht];norm_num
  · rw [←Real.rpow_mul_natCast ht.le,←Real.rpow_mul_natCast ht.le]
    norm_num
    rw [←Real.rpow_sub ht (1/2:ℝ) (2/3:ℝ)]
    norm_num
  · rw [←Real.rpow_sub ht];norm_num

/-- The actual diagonal basis-change matrix of these three scalar coefficients. -/
def differentialMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := diagonal (differentialScales t)

theorem differential_determinant {t : ℝ} (ht : 0<t) :
    det (differentialMatrix t)=t^(-2/3:ℝ) := by
  rw [differentialMatrix,det_diagonal,differential_scales ht]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,Matrix.cons_val_zero,Matrix.cons_val_succ,
    mul_one]
  rw [←Real.rpow_add ht,←Real.rpow_add ht]
  norm_num

theorem differential_log_determinant {t : ℝ} (ht : 0<t) :
    Real.log (det (differentialMatrix t))= -(2/3:ℝ)*Real.log t := by
  rw [differential_determinant ht,Real.log_rpow ht];ring

/-- The Gram determinant law for an actual matrix basis change. It does not
assert that a given geometric Gram matrix has been constructed. -/
theorem gram_determinant_scaling {t : ℝ} (ht : 0<t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) :
    det ((differentialMatrix t).transpose*G*differentialMatrix t)=
      t^(-4/3:ℝ)*det G := by
  rw [det_mul,det_mul,det_transpose,differential_determinant ht]
  rw [mul_right_comm,←Real.rpow_add ht]
  norm_num

theorem limit_coefficient_tendsto : Tendsto limitCoefficient atTop (𝓝 0) := by
  change Tendsto (fun t : ℝ=>t^(-3/4:ℝ)) atTop (𝓝 0)
  convert tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4) using 1 <;> simp [neg_div]

theorem limit_coefficient_unit_interval {t : ℝ} (ht : 1≤t) :
    limitCoefficient t∈Icc (0:ℝ) 1 := by
  exact ⟨Real.rpow_nonneg (by linarith) _,
    Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)⟩

/-- The real discriminant expression of X^4+uX+1 stays strictly positive on
this entire compact coefficient segment. Identification with the polynomial
resultant is provided separately by the collision/discriminant producer. -/
theorem compact_segment_discriminant_pos {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    0<(256:ℝ)-27*u^4 := by
  have hp : u^4≤1 := pow_le_one₀ hu.1 hu.2
  linarith

theorem rescaled_discriminant_pos {t : ℝ} (ht : 1≤t) :
    0<(256:ℝ)-27*(limitCoefficient t)^4 :=
  compact_segment_discriminant_pos (limit_coefficient_unit_interval ht)

/-- A concrete compact-parameter consumer. Applying it to Faltings delta
requires actual metric continuity for the smoothly rescaled Picard family. -/
theorem bounded_continuous_rescaled_invariant (invariant : ℝ→ℝ)
    (hcont : ContinuousOn invariant (Icc (0:ℝ) 1)) :
    ∃ C : ℝ, ∀ t : ℝ, 1≤t → |invariant (limitCoefficient t)|≤C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hcont.abs
  refine ⟨C,?_⟩
  intro t ht
  exact hC ⟨limitCoefficient t,limit_coefficient_unit_interval ht,rfl⟩

/-- Continuity of an actual invariant at the limiting coefficient supplies
convergence; no curve metric continuity theorem is asserted here. -/
theorem rescaled_invariant_tendsto (invariant : ℝ→ℝ)
    (hcont : ContinuousAt invariant 0) :
    Tendsto (fun t=>invariant (limitCoefficient t)) atTop (𝓝 (invariant 0)) :=
  hcont.tendsto.comp limit_coefficient_tendsto
end ArithCoh.Parshin.IterationForty
