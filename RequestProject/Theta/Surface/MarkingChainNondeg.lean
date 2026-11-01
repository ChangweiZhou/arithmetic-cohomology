module

public import RequestProject.Theta.Surface.MarkingChainCompat
public import RequestProject.Theta.Surface.Positivity

/-!
# Non-degenerate chain markings exclude null loops

* `ChainMarking.aPeriods`, `ChainMarking.aPeriods_injective`: a holomorphic form with vanishing
  A-periods is zero (from (β) and positivity; the chain-marking copy of `Bilinear.lean`).
* `ChainMarking.genus_le_card`.
* `NondegChainMarking.aPeriods_surjective`: when `card κ = genus`, the A-period map is onto.
* **`NondegChainMarking.A_ne_zero`, `B_ne_zero`**: no marking loop of a non-degenerate chain
  marking is null. In particular the null-loop extensions of MT5D
  (`SymplecticMarking.extendNull`, `PoincareDualObstruction.lean`) are never non-degenerate.
-/

@[expose] public noncomputable section

open Set Complex Module
open scoped ComplexConjugate
open ArithCoh.Jorgenson.Surface

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

namespace ChainMarking

/-- The A-period map `ω ↦ (Aᵢ ω)ᵢ` of a chain marking. -/
def aPeriods (m : ChainMarking S κ) : holForms S →ₗ[ℂ] (κ → ℂ) := LinearMap.pi fun i => m.A i

@[simp] theorem aPeriods_apply (m : ChainMarking S κ) (f : holForms S) (i : κ) :
    m.aPeriods f i = m.A i f := rfl

theorem aPeriods_injective [CompactSpace M] [T2Space M] (m : ChainMarking S κ) :
    Function.Injective m.aPeriods := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  obtain ⟨P⟩ := exists_chartPartition S
  refine eq_zero_of_formInner_self_eq_zero S P ?_
  have h : ∀ i, m.A i f = 0 := fun i => congrFun hf i
  rw [m.inner_eq P f f]
  simp only [A] at h
  simp [h]

theorem holForms_finiteDimensional [CompactSpace M] [T2Space M] (m : ChainMarking S κ) :
    FiniteDimensional ℂ (holForms S) :=
  Module.Finite.of_injective m.aPeriods m.aPeriods_injective

theorem genus_le_card [CompactSpace M] [T2Space M] (m : ChainMarking S κ) :
    genus S ≤ Fintype.card κ := by
  rw [genus, ← Module.finrank_fintype_fun_eq_card (R := ℂ)]
  exact LinearMap.finrank_le_finrank_of_injective m.aPeriods_injective

end ChainMarking

namespace NondegChainMarking

theorem aPeriods_surjective [CompactSpace M] [T2Space M] (m : NondegChainMarking S κ) :
    Function.Surjective m.toChainMarking.aPeriods := by
  haveI := m.toChainMarking.holForms_finiteDimensional
  have hdim : finrank ℂ (holForms S) = finrank ℂ (κ → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, m.card_eq_genus]
    rfl
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
    m.toChainMarking.aPeriods_injective

/-- No A-loop of a non-degenerate chain marking is null. -/
theorem A_ne_zero [CompactSpace M] [T2Space M] (m : NondegChainMarking S κ) (i : κ) :
    m.toChainMarking.A i ≠ 0 := by
  intro h
  obtain ⟨f, hf⟩ := m.aPeriods_surjective (Pi.single i 1)
  have := congrFun hf i
  rw [ChainMarking.aPeriods_apply, h, LinearMap.zero_apply, Pi.single_eq_same] at this
  exact zero_ne_one this

/-- No B-loop of a non-degenerate chain marking is null. -/
theorem B_ne_zero [CompactSpace M] [T2Space M] (m : NondegChainMarking S κ) (i : κ) :
    m.toChainMarking.B i ≠ 0 := by
  intro h
  obtain ⟨f, hf⟩ := m.aPeriods_surjective (Pi.single i 1)
  have hA : ∀ j, m.toChainMarking.A j f = (Pi.single i (1 : ℂ) : κ → ℂ) j := fun j => by
    rw [← ChainMarking.aPeriods_apply, hf]
  obtain ⟨P⟩ := exists_chartPartition S
  have h0 : formInner S P f f = 0 := by
    rw [m.toChainMarking.inner_eq P f f]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    have hAj := hA j
    simp only [ChainMarking.A] at hAj
    by_cases hj : j = i
    · subst hj
      have hBj : chainIntegral S (m.toChainMarking.b j) f = 0 := by
        change m.toChainMarking.B j f = 0
        rw [h, LinearMap.zero_apply]
      rw [hBj]
      simp
    · rw [hAj, Pi.single_eq_of_ne hj]
      simp
  have hf0 := eq_zero_of_formInner_self_eq_zero S P h0
  have := hA i
  rw [hf0, map_zero, Pi.single_eq_same] at this
  exact zero_ne_one this

end NondegChainMarking

end ArithCoh.Theta
