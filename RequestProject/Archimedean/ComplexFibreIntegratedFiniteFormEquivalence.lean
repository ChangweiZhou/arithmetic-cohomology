module

public import RequestProject.Archimedean.ComplexFibreIntegratedFiniteFormNorms
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Identification of the all-form completion with its finite coordinate carrier

The genuine integrated Hilbert completion of all smooth line-valued (0,1)-forms
is continuously linearly equivalent to the closure of its exact finite smooth
coordinate range. The equivalence and its inverse are constructed from the
proved norm bounds and dense embeddings, with no area-density parameter.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedFiniteFormEquivalencePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The closed range carrier of the exact finite coefficient map on all actual
smooth line-valued (0,1)-forms. -/
def complexFibreFiniteFormL2Carrier
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) : Submodule ℂ (P.frames → ChartL2) :=
  (LinearMap.range (complexFibreFiniteFormL2Coordinates C σ hSmooth L P)).topologicalClosure

instance (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    CompleteSpace (complexFibreFiniteFormL2Carrier C σ hSmooth L P) := by
  unfold complexFibreFiniteFormL2Carrier
  infer_instance

/-- The literal smooth finite coordinate map, with its values in the closed
range carrier. -/
def complexFibreFiniteFormL2ToCarrier
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ →ₗ[ℂ]
      complexFibreFiniteFormL2Carrier C σ hSmooth L P :=
  (complexFibreFiniteFormL2Coordinates C σ hSmooth L P).codRestrict _ (fun ω =>
    (LinearMap.range (complexFibreFiniteFormL2Coordinates C σ hSmooth L P)).le_topologicalClosure
      (LinearMap.mem_range_self _ ω))

theorem complexFibreFiniteFormL2ToCarrier_denseRange
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    DenseRange (complexFibreFiniteFormL2ToCarrier C σ hSmooth L P) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  change closure (Set.range (complexFibreFiniteFormL2Coordinates C σ hSmooth L P)) ⊆
    closure (Set.range (complexFibreFiniteFormL2Coordinates C σ hSmooth L P))
  exact subset_rfl

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem complexFibreIntegratedFiniteFormEquivalence_forward_bound :
    ∃ B, ∀ ω : ComplexFibreFormEnergySection C σ hSmooth L P H,
      ‖complexFibreFiniteFormL2ToCarrier C σ hSmooth L P
        (complexFibreFormEnergySectionEquiv C σ hSmooth L P H ω)‖ ≤
      B * ‖complexFibreFormL2Embedding C σ hSmooth L P H ω‖ := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreFiniteFormL2_integrated_upper_bound C σ hSmooth L P H
  refine ⟨B, fun ω => ?_⟩
  rw [LinearIsometry.norm_map]
  exact hb ω

theorem complexFibreIntegratedFiniteFormEquivalence_inverse_bound :
    ∃ B, ∀ ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤,
      ‖complexFibreFormL2Embedding C σ hSmooth L P H
        ((complexFibreFormEnergySectionEquiv C σ hSmooth L P H).symm ω)‖ ≤
      B * ‖complexFibreFiniteFormL2ToCarrier C σ hSmooth L P ω‖ := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreFiniteFormL2_integrated_lower_bound C σ hSmooth L P H
  refine ⟨B, fun ω => ?_⟩
  rw [LinearIsometry.norm_map]
  exact hb ((complexFibreFormEnergySectionEquiv C σ hSmooth L P H).symm ω)

/-- Exact finite coordinates, now viewed on the same smooth energy carrier as
its Hilbert embedding. -/
def complexFibreFormEnergyToFiniteCarrier :
    ComplexFibreFormEnergySection C σ hSmooth L P H →ₗ[ℂ]
      complexFibreFiniteFormL2Carrier C σ hSmooth L P :=
  (complexFibreFiniteFormL2ToCarrier C σ hSmooth L P).comp
    (complexFibreFormEnergySectionEquiv C σ hSmooth L P H).toLinearMap

theorem complexFibreFormEnergyToFiniteCarrier_denseRange :
    DenseRange (complexFibreFormEnergyToFiniteCarrier C σ hSmooth L P H) := by
  have hr : Set.range (complexFibreFormEnergyToFiniteCarrier C σ hSmooth L P H) =
      Set.range (complexFibreFiniteFormL2ToCarrier C σ hSmooth L P) := by
    ext x
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨complexFibreFormEnergySectionEquiv C σ hSmooth L P H ω, rfl⟩
    · rintro ⟨ω, rfl⟩
      obtain ⟨η, rfl⟩ := (complexFibreFormEnergySectionEquiv C σ hSmooth L P H).surjective ω
      exact ⟨η, rfl⟩
  change Dense (Set.range (complexFibreFormEnergyToFiniteCarrier C σ hSmooth L P H))
  rw [hr]
  exact complexFibreFiniteFormL2ToCarrier_denseRange C σ hSmooth L P

theorem complexFibreIntegratedFiniteFormEquivalence_energy_inverse_bound :
    ∃ B, ∀ ω : ComplexFibreFormEnergySection C σ hSmooth L P H,
      ‖complexFibreFormL2Embedding C σ hSmooth L P H ω‖ ≤
        B * ‖complexFibreFormEnergyToFiniteCarrier C σ hSmooth L P H ω‖ := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreFiniteFormL2_integrated_lower_bound C σ hSmooth L P H
  refine ⟨B, fun ω => ?_⟩
  rw [LinearIsometry.norm_map]
  exact hb ω

/-- The genuine all-form Hilbert completion is continuously linearly equivalent
to the closure of its actual finite smooth coordinate range. Both embeddings
use the identical smooth energy carrier. -/
def complexFibreIntegratedFiniteFormEquivalence :
    ComplexFibreFormL2 C σ hSmooth L P H ≃L[ℂ]
      complexFibreFiniteFormL2Carrier C σ hSmooth L P :=
  (LinearEquiv.refl ℂ (ComplexFibreFormEnergySection C σ hSmooth L P H)).extend
    (complexFibreFormL2Embedding C σ hSmooth L P H).toLinearMap
    (complexFibreFormEnergyToFiniteCarrier C σ hSmooth L P H)
    (complexFibreFormL2Embedding_denseRange C σ hSmooth L P H)
    (complexFibreIntegratedFiniteFormEquivalence_forward_bound C σ hSmooth L P H)
    (complexFibreFormEnergyToFiniteCarrier_denseRange C σ hSmooth L P H)
    (complexFibreIntegratedFiniteFormEquivalence_energy_inverse_bound C σ hSmooth L P H)

theorem complexFibreIntegratedFiniteFormEquivalence_coe
    (ω : ComplexFibreFormEnergySection C σ hSmooth L P H) :
    complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H
      (complexFibreFormL2Embedding C σ hSmooth L P H ω) =
      complexFibreFiniteFormL2ToCarrier C σ hSmooth L P
        (complexFibreFormEnergySectionEquiv C σ hSmooth L P H ω) :=
  LinearEquiv.extend_eq _ _ _ _ _ _ _ ω

theorem complexFibreIntegratedFiniteFormEquivalence_symm_coe
    (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    (complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H).symm
      (complexFibreFiniteFormL2ToCarrier C σ hSmooth L P ω) =
      complexFibreFormL2Embedding C σ hSmooth L P H
        ((complexFibreFormEnergySectionEquiv C σ hSmooth L P H).symm ω) := by
  apply (complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,
    complexFibreIntegratedFiniteFormEquivalence_coe, LinearEquiv.apply_symm_apply]

/-- On every current smooth form the equivalence is exactly its original
finite coefficient map into the closed carrier. -/
theorem complexFibreIntegratedFiniteFormEquivalence_ofSmooth
    (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H
      (complexFibreSmoothFormToL2 C σ hSmooth L P H ω) =
      complexFibreFiniteFormL2ToCarrier C σ hSmooth L P ω := by
  change complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H
      (complexFibreFormL2Embedding C σ hSmooth L P H
        ((complexFibreFormEnergySectionEquiv C σ hSmooth L P H).symm ω)) = _
  rw [complexFibreIntegratedFiniteFormEquivalence_coe, LinearEquiv.apply_symm_apply]

/-- The inverse sends the exact finite coefficients of a smooth form to its
canonical vector in the genuine all-form Hilbert completion. -/
theorem complexFibreIntegratedFiniteFormEquivalence_symm_ofSmooth
    (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    (complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H).symm
      (complexFibreFiniteFormL2ToCarrier C σ hSmooth L P ω) =
      complexFibreSmoothFormToL2 C σ hSmooth L P H ω :=
  complexFibreIntegratedFiniteFormEquivalence_symm_coe C σ hSmooth L P H ω

/-- Forgetting the closed range subtype recovers the specific extended
coordinate map on every completed form, not only on smooth inputs. -/
theorem complexFibreIntegratedFiniteFormEquivalence_coordinates
    (ω : ComplexFibreFormL2 C σ hSmooth L P H) :
    (complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H ω).val =
      complexFibreFormL2FiniteCoordinates C σ hSmooth L P H ω := by
  apply (complexFibreFormL2Embedding_denseRange C σ hSmooth L P H).induction_on
    (p := fun ω => (complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H ω).val =
      complexFibreFormL2FiniteCoordinates C σ hSmooth L P H ω) ω
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro η
    rw [complexFibreIntegratedFiniteFormEquivalence_coe, complexFibreFormL2FiniteCoordinates_coe]
    rfl

end ArithCoh.Archimedean
