module

public import RequestProject.Archimedean.ThetaFamily.AbelRealPeriodSeparation
public import RequestProject.Archimedean.ThetaFamily.ComplexDualRealPart
public import RequestProject.Archimedean.ComplexFibreHolomorphicOneFormFinite

/-!
# Real span of the actual Abel periods

The proved separation of actual holomorphic forms by real loop periods,
together with the already constructed finite-dimensional form space, implies
that the actual period group spans its whole underlying real dual space.
This asserts real fullness only; it makes no discreteness or integral-rank claim.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelFullnessPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- The actual based-loop periods span the entire underlying real dual space. -/
theorem abelPeriodGroup_real_span_eq_top (p : ComplexRationalPoint C σ) :
    Submodule.span ℝ (abelPeriodGroup C σ hSmooth p : Set
      (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ)) = ⊤ := by
  let M := ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth
  let S : Submodule ℝ (M →ₗ[ℂ] ℂ) :=
    Submodule.span ℝ (abelPeriodGroup C σ hSmooth p : Set (M →ₗ[ℂ] ℂ))
  let Q : Submodule ℝ (M →ₗ[ℝ] ℝ) := S.map (complexDualRealPart M)
  have hQ : Q.dualCoannihilator = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro ω hω
    change ω = 0
    apply holomorphicForm_eq_zero_of_real_periods C σ hSmooth p ω
    intro γ
    have hγ : abelPathIntegral C σ hSmooth γ ∈ S :=
      Submodule.subset_span ((mem_abelPeriodGroup_iff C σ hSmooth p _).mpr ⟨γ, rfl⟩)
    exact (Submodule.mem_dualCoannihilator ω).mp hω _
      (Submodule.mem_map.mpr ⟨abelPathIntegral C σ hSmooth γ, hγ, rfl⟩)
  have htop : Q = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Q), hQ,
      Submodule.dualAnnihilator_bot]
  apply top_unique
  intro v _
  have hv : complexDualRealPart M v ∈ Q := htop ▸ Submodule.mem_top
  obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp hv
  exact (complexDualRealPart_injective M he) ▸ hw

/-- The same fullness statement for the actual integral-period submodule. -/
theorem abelIntegralPeriods_real_span_eq_top (p : ComplexRationalPoint C σ) :
    Submodule.span ℝ (abelIntegralPeriods C σ hSmooth p : Set
      (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ)) = ⊤ :=
  abelPeriodGroup_real_span_eq_top C σ hSmooth p

end ArithCoh.Archimedean.ThetaFamily
