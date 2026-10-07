module
public import RequestProject.Parshin.Envelope.GraphEnergy
public import RequestProject.Parshin.PrymIndependent.Tropical
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymIndependent
variable {E : Type*} [Fintype E] [Nonempty E]

def parallelConductance (ℓ : E → ℝ) : ℝ := ∑ e, 1/ℓ e
def parallelResistance (ℓ : E → ℝ) : ℝ := (parallelConductance ℓ)⁻¹
def parallelMinFlow (ℓ : E → ℝ) (e : E) : ℝ := parallelResistance ℓ/ℓ e
def parallelPotential (ℓ : E → ℝ) : Fin 2 → ℝ := ![parallelResistance ℓ,0]

theorem parallelConductance_pos (ℓ : E → ℝ) (hℓ : ∀ e,0<ℓ e) :
    0<parallelConductance ℓ := by
  classical
  let e : E := Classical.choice inferInstance
  have hs := Finset.single_le_sum (f := fun e => 1/ℓ e)
    (fun e _ => le_of_lt (one_div_pos.mpr (hℓ e))) (Finset.mem_univ e)
  have hp := one_div_pos.mpr (hℓ e)
  unfold parallelConductance
  linarith

theorem parallelMinFlow_sum (ℓ : E → ℝ) (hℓ : ∀ e,0<ℓ e) :
    (∑ e,parallelMinFlow ℓ e)=1 := by
  have hC := (parallelConductance_pos ℓ hℓ).ne'
  simp only [parallelMinFlow,div_eq_mul_inv,←Finset.mul_sum]
  simpa [parallelResistance,parallelConductance,one_div] using inv_mul_cancel₀ hC

/-- The minimizing flow is produced by an explicitly solved two-vertex
Poisson equation; solving that equation is not an input hypothesis. -/
theorem parallel_poisson (ℓ : E → ℝ) (hℓ : ∀ e,0<ℓ e) (v : Fin 2) :
    Envelope.laplacian (fun _ : E => (0:Fin 2)) (fun _ => 1) ℓ (parallelPotential ℓ) v=
      (if v=0 then 1 else 0)-(if v=1 then 1 else 0) := by
  have hs := parallelMinFlow_sum ℓ hℓ
  fin_cases v
  · simpa [Envelope.laplacian,divergence,Envelope.current,Envelope.gradient,
      parallelPotential,parallelMinFlow] using hs
  · simpa [Envelope.laplacian,divergence,Envelope.current,Envelope.gradient,
      parallelPotential,parallelMinFlow,Finset.sum_neg_distrib] using congrArg Neg.neg hs

theorem parallel_potential_energy (ℓ : E → ℝ) (hℓ : ∀ e,0<ℓ e) :
    Envelope.potentialEnergy (fun _ : E => (0:Fin 2)) (fun _ => 1) ℓ (parallelPotential ℓ)=
      parallelResistance ℓ := by
  have he := (Envelope.unit_charge_energy (fun _ : E => (0:Fin 2)) (fun _ => 1)
    ℓ hℓ (parallelPotential ℓ) 0 1 (parallel_poisson ℓ hℓ)).1
  simpa [parallelPotential] using he

theorem parallel_flow_charge (ℓ : E → ℝ) (hℓ : ∀ e,0<ℓ e) (f : E → ℝ)
    (hf : (∑ e,f e)=1) (v : Fin 2) :
    divergence (fun _ : E => (0:Fin 2)) (fun _ => 1) f v=
      Envelope.laplacian (fun _ : E => (0:Fin 2)) (fun _ => 1) ℓ (parallelPotential ℓ) v := by
  rw [parallel_poisson ℓ hℓ]
  fin_cases v
  · simpa [divergence] using hf
  · simpa [divergence,Finset.sum_neg_distrib] using congrArg Neg.neg hf

/-- Exact Thomson excess identity for arbitrary positive parallel edges. -/
theorem parallel_energy_decomposition (ℓ : E → ℝ) (hℓ : ∀ e,0<ℓ e) (f : E → ℝ)
    (hf : (∑ e,f e)=1) :
    Envelope.flowEnergy ℓ f=parallelResistance ℓ+
      Envelope.flowEnergy ℓ (fun e => f e-parallelMinFlow ℓ e) := by
  have he := Envelope.flow_energy_decomposition (fun _ : E => (0:Fin 2)) (fun _ => 1)
    ℓ (fun e => (hℓ e).ne') (parallelPotential ℓ) f (parallel_flow_charge ℓ hℓ f hf)
  rw [parallel_potential_energy ℓ hℓ] at he
  simpa [Envelope.current,Envelope.gradient,parallelPotential,parallelMinFlow] using he

theorem parallel_energy_minimum (ℓ : E → ℝ) (hℓ : ∀ e,0<ℓ e) (f : E → ℝ)
    (hf : (∑ e,f e)=1) : parallelResistance ℓ ≤ Envelope.flowEnergy ℓ f := by
  rw [parallel_energy_decomposition ℓ hℓ f hf]
  exact le_add_of_nonneg_right (Envelope.flowEnergy_nonneg ℓ (fun e => (hℓ e).le) _)

theorem parallel_minimum_attained (ℓ : E → ℝ) (hℓ : ∀ e,0<ℓ e) :
    (∑ e,parallelMinFlow ℓ e)=1 ∧ Envelope.flowEnergy ℓ (parallelMinFlow ℓ)=parallelResistance ℓ := by
  refine ⟨parallelMinFlow_sum ℓ hℓ,?_⟩
  rw [parallel_energy_decomposition ℓ hℓ _ (parallelMinFlow_sum ℓ hℓ)]
  simp [Envelope.flowEnergy]

/-- The rational four-edge resistance is derived from the constructed
minimum-energy problem, rather than postulated as a graph formula. -/
theorem fourParallelResistance_eq_energy {a b c d : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    parallelResistance (![a,b,c,d] : Fin 4 → ℝ)=fourParallelResistance a b c d := by
  unfold parallelResistance parallelConductance fourParallelResistance
  simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ]
  have hD := (fourParallel_denominator_pos ha hb hc hd).ne'
  field_simp
  ring

end ArithCoh.Parshin.PrymIndependent
