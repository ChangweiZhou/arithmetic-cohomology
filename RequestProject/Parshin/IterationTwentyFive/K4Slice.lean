import RequestProject.Parshin.IterationTwentyFive.EdgeIntegral
import RequestProject.Parshin.IterationTwentyFive.CurrentJump
import RequestProject.Parshin.IterationTwentyFour.IntegralCycles

/-! Actual Poisson/resistance certificate on a one-edge K4 slice. This is not
six-variable concavity, nor a canonical Lear-extension comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.IterationTwentyFive
open Envelope IterationTwentyFour

def k4Lengths (t : ℝ) : Fin 6 → ℝ := ![t,1,1,1,1,1]
def k4Green (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(5*t+3)/(8*(t+1)), (t+3)/(8*(t+1)), 1/4, 0;
     (t+3)/(8*(t+1)), (5*t+3)/(8*(t+1)), 1/4, 0;
     1/4, 1/4, 1/2, 0;
     0, 0, 0, 0]
def k4Potential (t : ℝ) (p q v : Fin 4) : ℝ := k4Green t v p-k4Green t v q

theorem k4_poisson {t : ℝ} (ht : 0<t) (p q v : Fin 4) :
    laplacian (graphSource 3) (graphTarget 3) (k4Lengths t) (k4Potential t p q) v =
      (if v=p then 1 else 0)-(if v=q then 1 else 0) := by
  have h1 : t≠0 := ht.ne'
  have h2 : t+1≠0 := (by positivity : 0<t+1).ne'
  fin_cases p <;> fin_cases q <;> fin_cases v <;>
    simp [laplacian,ArithCoh.Parshin.divergence,current,gradient,graphSource,graphTarget,
      k4Lengths,k4Potential,k4Green,Fin.sum_univ_succ] <;>
    field_simp <;> ring

def k4Resistance (t : ℝ) (p q : Fin 4) : ℝ :=
  k4Potential t p q p-k4Potential t p q q

theorem k4_resistance_energy {t : ℝ} (ht : 0<t) (p q : Fin 4) :
    potentialEnergy (graphSource 3) (graphTarget 3) (k4Lengths t) (k4Potential t p q) =
      k4Resistance t p q := by
  have hl : ∀ e,0<k4Lengths t e := by intro e; fin_cases e <;> simp [k4Lengths,ht]
  exact (unit_charge_energy (graphSource 3) (graphTarget 3) (k4Lengths t) hl
    (k4Potential t p q) p q (k4_poisson ht p q)).1

def k4Tau (t : ℝ) : ℝ := (1/4)*∑ e : Fin 6,
  ((k4Resistance t (graphSource 3 e) 3-k4Resistance t (graphTarget 3 e) 3)^2/k4Lengths t e +
    k4Lengths t e*(1-k4Resistance t (graphSource 3 e) (graphTarget 3 e)/k4Lengths t e)^2/3)

def k4Theta (t : ℝ) : ℝ := ∑ p : Fin 4,∑ q : Fin 4,k4Resistance t p q
def k4Epsilon (t : ℝ) : ℝ := (8/3)*k4Tau t+(1/6)*k4Theta t

theorem k4_epsilon_formula {t : ℝ} (ht : 0<t) :
    k4Epsilon t=(2*t^2+18*t+13)/(9*(t+1)) := by
  have h1 : t≠0 := ht.ne'
  have h2 : t+1≠0 := (by positivity : 0<t+1).ne'
  simp [k4Epsilon,k4Tau,k4Theta,k4Resistance,k4Potential,k4Green,
    graphSource,graphTarget,k4Lengths,Fin.sum_univ_succ]
  field_simp
  <;> ring

/-- The grounded-base edge expression equals the actual real interval
integrals of the resistance-interpolation slope squares. -/
theorem k4_tau_integral {t : ℝ} (ht : 0<t) :
    k4Tau t = (1/4)*∑ e : Fin 6,
      ∫ x in (0:ℝ)..k4Lengths t e,
        (edgeSlope (k4Lengths t e)
          (k4Resistance t (graphSource 3 e) 3-k4Resistance t (graphTarget 3 e) 3)
          (1-k4Resistance t (graphSource 3 e) (graphTarget 3 e)/k4Lengths t e) x)^2 := by
  unfold k4Tau
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [edgeSlope_integral]
  fin_cases e <;> simp [k4Lengths,ht.ne']

def k4RationalEpsilon (t : ℝ) : ℝ := (2/9)*t+16/9-(1/3)*(t+1)⁻¹

theorem k4_rational_identification {t : ℝ} (ht : 0<t) :
    k4Epsilon t=k4RationalEpsilon t := by
  rw [k4_epsilon_formula ht]
  have h : t+1≠0 := (by positivity : 0<t+1).ne'
  unfold k4RationalEpsilon
  field_simp
  <;> ring

theorem k4_rational_derivative {t : ℝ} (ht : 0<t) :
    HasDerivAt k4RationalEpsilon ((2/9)+(1/3)*(t+1)⁻¹^2) t := by
  have h : t+1≠0 := (by positivity : 0<t+1).ne'
  have hd := (((hasDerivAt_id t).const_mul (2/9:ℝ)).add_const (16/9:ℝ)).sub
    (((hasDerivAt_id t).add_const 1).inv h |>.const_mul (1/3:ℝ))
  convert hd using 1 <;> simp [k4RationalEpsilon] <;> ring

theorem k4_rational_second_derivative {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun x : ℝ => (2/9)+(1/3)*(x+1)⁻¹^2)
      (-2/(3*(t+1)^3)) t := by
  have h : t+1≠0 := (by positivity : 0<t+1).ne'
  have hd := (((hasDerivAt_id t).add_const 1).inv h |>.pow 2 |>.const_mul (1/3:ℝ)).const_add (2/9:ℝ)
  convert hd using 1 <;> simp
  field_simp
  <;> ring

theorem k4_rational_second_negative {t : ℝ} (ht : 0<t) :
    -2/(3*(t+1)^3)<0 := by
  apply div_neg_of_neg_of_pos
  · norm_num
  · positivity

theorem k4_epsilon_unit : k4Epsilon 1=11/6 := by
  rw [k4_epsilon_formula (by norm_num)]
  norm_num

end ArithCoh.Parshin.IterationTwentyFive
