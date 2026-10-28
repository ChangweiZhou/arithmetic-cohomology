module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedFiniteNorms
public import RequestProject.Jorgenson.Surface.AtlasPort.FiniteGlobalDbar

/-!
# Identification with the completed finite coordinate carrier

The concrete integrated Hilbert completion is continuously linearly equivalent
to the closed carrier of its actual finite coefficients. The equivalence and
its inverse are constructed from the proved norm bounds and dense embeddings.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory


namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem complexFibreIntegratedFiniteEquivalence_forward_bound :
    ∃ B, ∀ f : ComplexFibreLineEnergySection 𝔛 P A H,
      ‖complexFibreFiniteL2ToCarrier 𝔛 P
        (complexFibreLineEnergySectionEquiv 𝔛 P A H f)‖ ≤
      B * ‖complexFibreLineL2Embedding 𝔛 P A H f‖ := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreFiniteL2_integrated_upper_bound 𝔛 P A H
  refine ⟨B, fun f => ?_⟩
  rw [LinearIsometry.norm_map]
  exact hb f

theorem complexFibreIntegratedFiniteEquivalence_inverse_bound :
    ∃ B, ∀ f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤,
      ‖complexFibreLineL2Embedding 𝔛 P A H
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm f)‖ ≤
      B * ‖complexFibreFiniteL2ToCarrier 𝔛 P f‖ := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreFiniteL2_integrated_lower_bound 𝔛 P A H
  refine ⟨B, fun f => ?_⟩
  rw [LinearIsometry.norm_map]
  exact hb ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm f)

/-- A proved continuous linear equivalence, rather than an extra field of the
geometric input. Its target is the accepted finite sup-norm carrier. -/
def complexFibreIntegratedFiniteEquivalence :
    ComplexFibreLineL2 𝔛 P A H ≃L[ℂ]
      complexFibreFiniteL2Carrier 𝔛 P :=
  (complexFibreLineEnergySectionEquiv 𝔛 P A H).extend
    (complexFibreLineL2Embedding 𝔛 P A H).toLinearMap
    (complexFibreFiniteL2ToCarrier 𝔛 P)
    (complexFibreLineL2Embedding_denseRange 𝔛 P A H)
    (complexFibreIntegratedFiniteEquivalence_forward_bound 𝔛 P A H)
    (complexFibreFiniteL2ToCarrier_denseRange 𝔛 P)
    (complexFibreIntegratedFiniteEquivalence_inverse_bound 𝔛 P A H)

theorem complexFibreIntegratedFiniteEquivalence_coe
    (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    complexFibreIntegratedFiniteEquivalence 𝔛 P A H
      (complexFibreLineL2Embedding 𝔛 P A H f) =
      complexFibreFiniteL2ToCarrier 𝔛 P
        (complexFibreLineEnergySectionEquiv 𝔛 P A H f) :=
  LinearEquiv.extend_eq _ _ _ _ _ _ _ f

theorem complexFibreIntegratedFiniteEquivalence_symm_coe
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    (complexFibreIntegratedFiniteEquivalence 𝔛 P A H).symm
      (complexFibreFiniteL2ToCarrier 𝔛 P f) =
      complexFibreLineL2Embedding 𝔛 P A H
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm f) :=
  LinearEquiv.extend_symm_eq _ _ _ _ _ _ _ f

/-- Forgetting the range subtype recovers the specific extended coordinate map
on every completed section, not only on smooth inputs. -/
theorem complexFibreIntegratedFiniteEquivalence_coordinates
    (f : ComplexFibreLineL2 𝔛 P A H) :
    (complexFibreIntegratedFiniteEquivalence 𝔛 P A H f).val =
      complexFibreLineL2FiniteCoordinates 𝔛 P A H f := by
  apply (complexFibreLineL2Embedding_denseRange 𝔛 P A H).induction_on
    (p := fun f => (complexFibreIntegratedFiniteEquivalence 𝔛 P A H f).val =
      complexFibreLineL2FiniteCoordinates 𝔛 P A H f) f
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro s
    rw [complexFibreIntegratedFiniteEquivalence_coe, complexFibreLineL2FiniteCoordinates_coe]
    rfl

end ArithCoh.Archimedean.AtlasPort