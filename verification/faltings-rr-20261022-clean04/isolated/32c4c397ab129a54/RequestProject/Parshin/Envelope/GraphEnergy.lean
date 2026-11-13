module
public import RequestProject.Parshin.Skeleton
public import Mathlib.Tactic.Conv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Envelope
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Oriented potential gradient; loops have zero gradient. -/
def gradient (src dst : E → V) (u : V → ℝ) (e : E) : ℝ := u (src e)-u (dst e)
def current (src dst : E → V) (ℓ : E → ℝ) (u : V → ℝ) (e : E) : ℝ :=
  gradient src dst u e / ℓ e
/-- Potentials use conductances 1/length; flows use resistances length. -/
def flowEnergy (ℓ : E → ℝ) (f : E → ℝ) : ℝ := ∑ e, ℓ e*(f e)^2
def potentialEnergy (src dst : E → V) (ℓ : E → ℝ) (u : V → ℝ) : ℝ :=
  ∑ e, (gradient src dst u e)^2 / ℓ e
def laplacian (src dst : E → V) (ℓ : E → ℝ) (u : V → ℝ) : V → ℝ :=
  divergence src dst (current src dst ℓ u)

/-- Discrete integration by parts, valid for loops and parallel edges. -/
theorem summation_by_parts (src dst : E → V) (u : V → ℝ) (f : E → ℝ) :
    (∑ e, gradient src dst u e * f e) = ∑ v, u v*divergence src dst f v := by
  unfold gradient divergence
  simp only [Finset.mul_sum,mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,sub_mul]
  conv_rhs => lhs; rw [Finset.sum_comm]
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp [eq_comm]

theorem divergence_sub (src dst : E → V) (f g : E → ℝ) (v : V) :
    divergence src dst (fun e => f e-g e) v=
      divergence src dst f v-divergence src dst g v := by
  unfold divergence
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : src e=v <;> by_cases hd : dst e=v <;> simp [hs,hd] <;> ring

theorem weighted_pairing (src dst : E → V) (ℓ : E → ℝ) (hℓ : ∀ e, ℓ e ≠ 0)
    (u : V → ℝ) (f : E → ℝ) :
    (∑ e, ℓ e*current src dst ℓ u e*f e) = ∑ v, u v*divergence src dst f v := by
  rw [← summation_by_parts]
  apply Finset.sum_congr rfl
  intro e _
  unfold current
  field_simp [hℓ e]

theorem energy_current (src dst : E → V) (ℓ : E → ℝ) (hℓ : ∀ e, ℓ e ≠ 0)
    (u : V → ℝ) : flowEnergy ℓ (current src dst ℓ u)=potentialEnergy src dst ℓ u := by
  unfold flowEnergy potentialEnergy
  apply Finset.sum_congr rfl
  intro e _
  unfold current
  field_simp [hℓ e]

theorem laplacian_energy (src dst : E → V) (ℓ : E → ℝ) (hℓ : ∀ e, ℓ e ≠ 0)
    (u : V → ℝ) : potentialEnergy src dst ℓ u=∑ v, u v*laplacian src dst ℓ u v := by
  rw [← energy_current src dst ℓ hℓ]
  simpa [flowEnergy,laplacian,pow_two,mul_assoc] using
    weighted_pairing src dst ℓ hℓ u (current src dst ℓ u)

theorem flowEnergy_nonneg (ℓ : E → ℝ) (hℓ : ∀ e, 0 ≤ ℓ e) (f : E → ℝ) :
    0 ≤ flowEnergy ℓ f :=
  Finset.sum_nonneg (fun e _ => mul_nonneg (hℓ e) (sq_nonneg _))

/-- Thomson's variational principle with an exact excess term. The input
is a solved Poisson equation and a competing flow of the same charge. -/
theorem flow_energy_decomposition (src dst : E → V) (ℓ : E → ℝ)
    (hℓ : ∀ e, ℓ e ≠ 0) (u : V → ℝ) (f : E → ℝ)
    (hf : ∀ v, divergence src dst f v=laplacian src dst ℓ u v) :
    flowEnergy ℓ f=potentialEnergy src dst ℓ u+
      flowEnergy ℓ (fun e => f e-current src dst ℓ u e) := by
  have hc : (∑ e, ℓ e*current src dst ℓ u e*(f e-current src dst ℓ u e))=0 := by
    rw [weighted_pairing src dst ℓ hℓ]
    simp only [divergence_sub,hf,laplacian,sub_self,mul_zero,Finset.sum_const_zero]
  rw [← energy_current src dst ℓ hℓ]
  calc
    _ = flowEnergy ℓ (current src dst ℓ u)+flowEnergy ℓ (fun e => f e-current src dst ℓ u e)+
        2*(∑ e, ℓ e*current src dst ℓ u e*(f e-current src dst ℓ u e)) := by
      unfold flowEnergy
      rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = _ := by rw [hc]; ring

theorem current_minimal (src dst : E → V) (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    (u : V → ℝ) (f : E → ℝ)
    (hf : ∀ v, divergence src dst f v=laplacian src dst ℓ u v) :
    potentialEnergy src dst ℓ u ≤ flowEnergy ℓ f := by
  rw [flow_energy_decomposition src dst ℓ (fun e => ne_of_gt (hℓ e)) u f hf]
  exact le_add_of_nonneg_right (flowEnergy_nonneg ℓ (fun e => le_of_lt (hℓ e)) _)

theorem current_unique (src dst : E → V) (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    (u : V → ℝ) (f : E → ℝ)
    (hf : ∀ v, divergence src dst f v=laplacian src dst ℓ u v)
    (he : flowEnergy ℓ f=potentialEnergy src dst ℓ u) : f=current src dst ℓ u := by
  have hh := flow_energy_decomposition src dst ℓ (fun e => ne_of_gt (hℓ e)) u f hf
  have hz : flowEnergy ℓ (fun e => f e-current src dst ℓ u e)=0 := by linarith
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg
    (fun e (_ : e ∈ Finset.univ) => mul_nonneg (le_of_lt (hℓ e)) (sq_nonneg (f e-current src dst ℓ u e)))).mp hz
  funext e
  have hh0 := hsum e (Finset.mem_univ e)
  have hp := hℓ e
  have hsquare := (mul_eq_zero.mp hh0).resolve_left (ne_of_gt hp)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsquare)

/-- For a solved unit-charge Poisson problem, effective resistance is the
minimum flow energy and is nonnegative. This is not Zhang's full pairing. -/
theorem unit_charge_energy (src dst : E → V) (ℓ : E → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    (u : V → ℝ) (p q : V)
    (hcharge : ∀ v, laplacian src dst ℓ u v=(if v=p then 1 else 0)-(if v=q then 1 else 0)) :
    potentialEnergy src dst ℓ u=u p-u q ∧ 0 ≤ u p-u q := by
  have hh : potentialEnergy src dst ℓ u=u p-u q := by
    rw [laplacian_energy src dst ℓ (fun e => ne_of_gt (hℓ e))]
    simp [hcharge,mul_sub,Finset.sum_sub_distrib]
  refine ⟨hh,?_⟩
  rw [← hh,← energy_current src dst ℓ (fun e => ne_of_gt (hℓ e))]
  exact flowEnergy_nonneg ℓ (fun e => le_of_lt (hℓ e)) _
end ArithCoh.Parshin.Envelope
