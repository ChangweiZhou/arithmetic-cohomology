module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedFiniteFormNorms
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Identification of the all-form completion with its finite coordinate carrier

The genuine integrated Hilbert completion of all smooth line-valued (0,1)-forms
is continuously linearly equivalent to the closure of its exact finite smooth
coordinate range. The equivalence and its inverse are constructed from the
proved norm bounds and dense embeddings, with no area-density parameter.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory


namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- The closed range carrier of the exact finite coefficient map on all actual
smooth line-valued (0,1)-forms. -/
def complexFibreFiniteFormL2Carrier
    (P : ComplexFibreFiniteFramePartition 𝔛) : Submodule ℂ (P.frames → ChartL2) :=
  (LinearMap.range (complexFibreFiniteFormL2Coordinates 𝔛 P)).topologicalClosure

instance (P : ComplexFibreFiniteFramePartition 𝔛) :
    CompleteSpace (complexFibreFiniteFormL2Carrier 𝔛 P) := by
  unfold complexFibreFiniteFormL2Carrier
  infer_instance

/-- The literal smooth finite coordinate map, with its values in the closed
range carrier. -/
def complexFibreFiniteFormL2ToCarrier
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤ →ₗ[ℂ]
      complexFibreFiniteFormL2Carrier 𝔛 P :=
  (complexFibreFiniteFormL2Coordinates 𝔛 P).codRestrict _ (fun ω =>
    (LinearMap.range (complexFibreFiniteFormL2Coordinates 𝔛 P)).le_topologicalClosure
      (LinearMap.mem_range_self _ ω))

theorem complexFibreFiniteFormL2ToCarrier_denseRange
    (P : ComplexFibreFiniteFramePartition 𝔛) :
    DenseRange (complexFibreFiniteFormL2ToCarrier 𝔛 P) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  change closure (Set.range (complexFibreFiniteFormL2Coordinates 𝔛 P)) ⊆
    closure (Set.range (complexFibreFiniteFormL2Coordinates 𝔛 P))
  exact subset_rfl

variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem complexFibreIntegratedFiniteFormEquivalence_forward_bound :
    ∃ B, ∀ ω : ComplexFibreFormEnergySection 𝔛 P H,
      ‖complexFibreFiniteFormL2ToCarrier 𝔛 P
        (complexFibreFormEnergySectionEquiv 𝔛 P H ω)‖ ≤
      B * ‖complexFibreFormL2Embedding 𝔛 P H ω‖ := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreFiniteFormL2_integrated_upper_bound 𝔛 P H
  refine ⟨B, fun ω => ?_⟩
  rw [LinearIsometry.norm_map]
  exact hb ω

theorem complexFibreIntegratedFiniteFormEquivalence_inverse_bound :
    ∃ B, ∀ ω : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤,
      ‖complexFibreFormL2Embedding 𝔛 P H
        ((complexFibreFormEnergySectionEquiv 𝔛 P H).symm ω)‖ ≤
      B * ‖complexFibreFiniteFormL2ToCarrier 𝔛 P ω‖ := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreFiniteFormL2_integrated_lower_bound 𝔛 P H
  refine ⟨B, fun ω => ?_⟩
  rw [LinearIsometry.norm_map]
  exact hb ((complexFibreFormEnergySectionEquiv 𝔛 P H).symm ω)

/-- Exact finite coordinates, now viewed on the same smooth energy carrier as
its Hilbert embedding. -/
def complexFibreFormEnergyToFiniteCarrier :
    ComplexFibreFormEnergySection 𝔛 P H →ₗ[ℂ]
      complexFibreFiniteFormL2Carrier 𝔛 P :=
  (complexFibreFiniteFormL2ToCarrier 𝔛 P).comp
    (complexFibreFormEnergySectionEquiv 𝔛 P H).toLinearMap

theorem complexFibreFormEnergyToFiniteCarrier_denseRange :
    DenseRange (complexFibreFormEnergyToFiniteCarrier 𝔛 P H) := by
  have hr : Set.range (complexFibreFormEnergyToFiniteCarrier 𝔛 P H) =
      Set.range (complexFibreFiniteFormL2ToCarrier 𝔛 P) := by
    ext x
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨complexFibreFormEnergySectionEquiv 𝔛 P H ω, rfl⟩
    · rintro ⟨ω, rfl⟩
      obtain ⟨η, rfl⟩ := (complexFibreFormEnergySectionEquiv 𝔛 P H).surjective ω
      exact ⟨η, rfl⟩
  change Dense (Set.range (complexFibreFormEnergyToFiniteCarrier 𝔛 P H))
  rw [hr]
  exact complexFibreFiniteFormL2ToCarrier_denseRange 𝔛 P

theorem complexFibreIntegratedFiniteFormEquivalence_energy_inverse_bound :
    ∃ B, ∀ ω : ComplexFibreFormEnergySection 𝔛 P H,
      ‖complexFibreFormL2Embedding 𝔛 P H ω‖ ≤
        B * ‖complexFibreFormEnergyToFiniteCarrier 𝔛 P H ω‖ := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreFiniteFormL2_integrated_lower_bound 𝔛 P H
  refine ⟨B, fun ω => ?_⟩
  rw [LinearIsometry.norm_map]
  exact hb ω

/-- The genuine all-form Hilbert completion is continuously linearly equivalent
to the closure of its actual finite smooth coordinate range. Both embeddings
use the identical smooth energy carrier. -/
def complexFibreIntegratedFiniteFormEquivalence :
    ComplexFibreFormL2 𝔛 P H ≃L[ℂ]
      complexFibreFiniteFormL2Carrier 𝔛 P :=
  (LinearEquiv.refl ℂ (ComplexFibreFormEnergySection 𝔛 P H)).extend
    (complexFibreFormL2Embedding 𝔛 P H).toLinearMap
    (complexFibreFormEnergyToFiniteCarrier 𝔛 P H)
    (complexFibreFormL2Embedding_denseRange 𝔛 P H)
    (complexFibreIntegratedFiniteFormEquivalence_forward_bound 𝔛 P H)
    (complexFibreFormEnergyToFiniteCarrier_denseRange 𝔛 P H)
    (complexFibreIntegratedFiniteFormEquivalence_energy_inverse_bound 𝔛 P H)

theorem complexFibreIntegratedFiniteFormEquivalence_coe
    (ω : ComplexFibreFormEnergySection 𝔛 P H) :
    complexFibreIntegratedFiniteFormEquivalence 𝔛 P H
      (complexFibreFormL2Embedding 𝔛 P H ω) =
      complexFibreFiniteFormL2ToCarrier 𝔛 P
        (complexFibreFormEnergySectionEquiv 𝔛 P H ω) :=
  LinearEquiv.extend_eq _ _ _ _ _ _ _ ω

theorem complexFibreIntegratedFiniteFormEquivalence_symm_coe
    (ω : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    (complexFibreIntegratedFiniteFormEquivalence 𝔛 P H).symm
      (complexFibreFiniteFormL2ToCarrier 𝔛 P ω) =
      complexFibreFormL2Embedding 𝔛 P H
        ((complexFibreFormEnergySectionEquiv 𝔛 P H).symm ω) := by
  apply (complexFibreIntegratedFiniteFormEquivalence 𝔛 P H).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,
    complexFibreIntegratedFiniteFormEquivalence_coe, LinearEquiv.apply_symm_apply]

/-- On every current smooth form the equivalence is exactly its original
finite coefficient map into the closed carrier. -/
theorem complexFibreIntegratedFiniteFormEquivalence_ofSmooth
    (ω : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    complexFibreIntegratedFiniteFormEquivalence 𝔛 P H
      (complexFibreSmoothFormToL2 𝔛 P H ω) =
      complexFibreFiniteFormL2ToCarrier 𝔛 P ω := by
  change complexFibreIntegratedFiniteFormEquivalence 𝔛 P H
      (complexFibreFormL2Embedding 𝔛 P H
        ((complexFibreFormEnergySectionEquiv 𝔛 P H).symm ω)) = _
  rw [complexFibreIntegratedFiniteFormEquivalence_coe, LinearEquiv.apply_symm_apply]

/-- The inverse sends the exact finite coefficients of a smooth form to its
canonical vector in the genuine all-form Hilbert completion. -/
theorem complexFibreIntegratedFiniteFormEquivalence_symm_ofSmooth
    (ω : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    (complexFibreIntegratedFiniteFormEquivalence 𝔛 P H).symm
      (complexFibreFiniteFormL2ToCarrier 𝔛 P ω) =
      complexFibreSmoothFormToL2 𝔛 P H ω :=
  complexFibreIntegratedFiniteFormEquivalence_symm_coe 𝔛 P H ω

/-- Forgetting the closed range subtype recovers the specific extended
coordinate map on every completed form, not only on smooth inputs. -/
theorem complexFibreIntegratedFiniteFormEquivalence_coordinates
    (ω : ComplexFibreFormL2 𝔛 P H) :
    (complexFibreIntegratedFiniteFormEquivalence 𝔛 P H ω).val =
      complexFibreFormL2FiniteCoordinates 𝔛 P H ω := by
  apply (complexFibreFormL2Embedding_denseRange 𝔛 P H).induction_on
    (p := fun ω => (complexFibreIntegratedFiniteFormEquivalence 𝔛 P H ω).val =
      complexFibreFormL2FiniteCoordinates 𝔛 P H ω) ω
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro η
    rw [complexFibreIntegratedFiniteFormEquivalence_coe, complexFibreFormL2FiniteCoordinates_coe]
    rfl

end ArithCoh.Archimedean.AtlasPort