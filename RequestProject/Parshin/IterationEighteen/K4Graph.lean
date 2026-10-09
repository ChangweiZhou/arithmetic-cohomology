import RequestProject.Parshin.PrymCommonCover.GraphEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.IterationEighteen
open Envelope PrymCommonCover

def src : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def dst : Fin 6 → Fin 4 := ![1,2,3,2,3,3]
def lengths (l : ℝ) : Fin 6 → ℝ := fun _ => l
def potential (l : ℝ) (p q v : Fin 4) : ℝ := (l/4)*(vertexCharge p v-vertexCharge q v)

theorem potential_poisson {l : ℝ} (hl : 0<l) (p q v : Fin 4) :
    laplacian src dst (lengths l) (potential l p q) v=vertexCharge p v-vertexCharge q v := by
  fin_cases p <;> fin_cases q <;> fin_cases v <;>
    simp [laplacian,divergence,current,gradient,src,dst,lengths,potential,vertexCharge,
      Fin.sum_univ_succ] <;> field_simp [hl.ne'] <;> ring

def poisson (l : ℝ) (hl : 0<l) : UnitPoissonSystem src dst (lengths l) where
  potential := potential l
  poisson := potential_poisson hl

def resistance (l : ℝ) (p q : Fin 4) : ℝ := if p=q then 0 else l/2

theorem resistance_actual {l : ℝ} (hl : 0<l) (p q : Fin 4) :
    (poisson l hl).resistance p q=resistance l p q := by
  rw [UnitPoissonSystem.resistance_eq_voltage_difference (hℓ := fun _ => hl)]
  change potential l p q p-potential l p q q=_
  fin_cases p <;> fin_cases q <;> norm_num [potential,resistance,vertexCharge] <;> ring

def valence (v : Fin 4) : ℕ :=
  ∑ e : Fin 6, ((if src e=v then 1 else 0)+(if dst e=v then 1 else 0))

theorem valence_three (v : Fin 4) : valence v=3 := by fin_cases v <;> decide

theorem stable_genus_three :
    (∀ v : Fin 4, 2*(0:ℕ)+valence v>2) ∧
    Fintype.card (Fin 6)+1-Fintype.card (Fin 4)=3 := by
  constructor
  · intro v;rw [valence_three];decide
  · decide

def theta (l : ℝ) : ℝ := ∑ p : Fin 4, ∑ q : Fin 4, resistance l p q

def tau (l : ℝ) (p : Fin 4) : ℝ :=
  (1/4)*∑ e : Fin 6,
    ((resistance l (src e) p-resistance l (dst e) p)^2/l+
      l/3*(1-resistance l (src e) (dst e)/l)^2)

theorem theta_value (l : ℝ) : theta l=6*l := by
  simp [theta,resistance,Fin.sum_univ_succ]
  ring

theorem tau_value {l : ℝ} (hl : 0<l) (p : Fin 4) : tau l p=(5/16)*l := by
  fin_cases p <;> simp [tau,resistance,src,dst,Fin.sum_univ_succ] <;>
    field_simp [hl.ne'] <;> ring

/-- This polynomial is endpoint interpolation plus the Foster correction;
its interpretation as continuous metric-graph resistance is not assumed. -/
def edgeResistance (l : ℝ) (p : Fin 4) (e : Fin 6) (x : ℝ) : ℝ :=
  (1-x/l)*resistance l p (src e)+(x/l)*resistance l p (dst e)+
    x*(l-x)/l*(1-resistance l (src e) (dst e)/l)

/-- Genus-three Cinkir expression, not an assumed analytic realization. -/
def lambda (l : ℝ) (p : Fin 4) : ℝ := (12*tau l p+theta l/2+2*(6*l))/28
def epsilon (l : ℝ) (p : Fin 4) : ℝ := (8/3)*tau l p+theta l/6
def phi (l : ℝ) (p : Fin 4) : ℝ := 21*(lambda l p-(6*l+epsilon l p)/12)
def finiteProfile (I D lam : ℝ) : ℝ := I/9+D/9-lam

theorem k4_graph_values {l : ℝ} (hl : 0<l) (p : Fin 4) :
    lambda l p=(75/112)*l ∧ epsilon l p=(11/6)*l ∧ phi l p=(17/48)*l := by
  simp only [lambda,epsilon,phi,tau_value hl,theta_value]
  constructor
  · ring
  constructor <;> ring

theorem k4_finite_profile {l : ℝ} (hl : 0<l) (p : Fin 4) :
    finiteProfile 0 (6*l) (lambda l p)= -l/336 ∧
    21*finiteProfile 0 (6*l) (lambda l p)= -l/16 ∧
    finiteProfile 0 (6*l) (lambda l p)<0 := by
  rw [(k4_graph_values hl p).1]
  unfold finiteProfile
  constructor
  · ring
  constructor
  · ring
  · linarith

theorem bouquet_profile (D : ℝ) : finiteProfile 0 D ((3/28)*D)=D/252 := by
  unfold finiteProfile
  ring

/-- Opposite signs with exactly the same total edge length and Petri index.
Hence neither of those two numbers alone determines the finite profile. -/
theorem equal_boundary_opposite_profiles {l : ℝ} (hl : 0<l) (p : Fin 4) :
    finiteProfile 0 (6*l) (lambda l p)<0 ∧
    0<finiteProfile 0 (6*l) ((3/28)*(6*l)) := by
  constructor
  · exact (k4_finite_profile hl p).2.2
  · rw [bouquet_profile];positivity

end ArithCoh.Parshin.IterationEighteen
