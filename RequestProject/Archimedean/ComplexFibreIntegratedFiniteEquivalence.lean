module

public import RequestProject.Archimedean.ComplexFibreIntegratedFiniteNorms
public import RequestProject.Archimedean.ComplexFibreFiniteGlobalDbar

/-!
# Identification with the completed finite coordinate carrier

The concrete integrated Hilbert completion is continuously linearly equivalent
to the closed carrier of its actual finite coefficients. The equivalence and
its inverse are constructed from the proved norm bounds and dense embeddings.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedFiniteEquivalencePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem complexFibreIntegratedFiniteEquivalence_forward_bound :
    ∃ B, ∀ f : ComplexFibreLineEnergySection C σ hSmooth L P A H,
      ‖complexFibreFiniteL2ToCarrier C σ hSmooth L P
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)‖ ≤
      B * ‖complexFibreLineL2Embedding C σ hSmooth L P A H f‖ := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreFiniteL2_integrated_upper_bound C σ hSmooth L P A H
  refine ⟨B, fun f => ?_⟩
  rw [LinearIsometry.norm_map]
  exact hb f

theorem complexFibreIntegratedFiniteEquivalence_inverse_bound :
    ∃ B, ∀ f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      ‖complexFibreLineL2Embedding C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm f)‖ ≤
      B * ‖complexFibreFiniteL2ToCarrier C σ hSmooth L P f‖ := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreFiniteL2_integrated_lower_bound C σ hSmooth L P A H
  refine ⟨B, fun f => ?_⟩
  rw [LinearIsometry.norm_map]
  exact hb ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm f)

/-- A proved continuous linear equivalence, rather than an extra field of the
geometric input. Its target is the accepted finite sup-norm carrier. -/
def complexFibreIntegratedFiniteEquivalence :
    ComplexFibreLineL2 C σ hSmooth L P A H ≃L[ℂ]
      complexFibreFiniteL2Carrier C σ hSmooth L P :=
  (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).extend
    (complexFibreLineL2Embedding C σ hSmooth L P A H).toLinearMap
    (complexFibreFiniteL2ToCarrier C σ hSmooth L P)
    (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H)
    (complexFibreIntegratedFiniteEquivalence_forward_bound C σ hSmooth L P A H)
    (complexFibreFiniteL2ToCarrier_denseRange C σ hSmooth L P)
    (complexFibreIntegratedFiniteEquivalence_inverse_bound C σ hSmooth L P A H)

theorem complexFibreIntegratedFiniteEquivalence_coe
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H
      (complexFibreLineL2Embedding C σ hSmooth L P A H f) =
      complexFibreFiniteL2ToCarrier C σ hSmooth L P
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f) :=
  LinearEquiv.extend_eq _ _ _ _ _ _ _ f

theorem complexFibreIntegratedFiniteEquivalence_symm_coe
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H).symm
      (complexFibreFiniteL2ToCarrier C σ hSmooth L P f) =
      complexFibreLineL2Embedding C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm f) :=
  LinearEquiv.extend_symm_eq _ _ _ _ _ _ _ f

/-- Forgetting the range subtype recovers the specific extended coordinate map
on every completed section, not only on smooth inputs. -/
theorem complexFibreIntegratedFiniteEquivalence_coordinates
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H f).val =
      complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f := by
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun f => (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H f).val =
      complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f) f
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro s
    rw [complexFibreIntegratedFiniteEquivalence_coe, complexFibreLineL2FiniteCoordinates_coe]
    rfl

end ArithCoh.Archimedean
