module

public import RequestProject.Archimedean.ComplexFibreIntegratedFiniteEquivalence
public import RequestProject.Archimedean.ComplexFibreIntegratedFiniteFormEquivalence
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The genuine integrated Hilbert graph of the global line Dolbeault operator

Take the closure of the literal smooth differential graph in the Hilbert
product of the actual degree-zero and all-form integrated completions. The
proved coefficient equivalences and bounded partition error map this graph
into the accepted localized graph, giving injective and compact input inclusion.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedGlobalGraphPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

abbrev ComplexFibreIntegratedGraphAmbient :=
  WithLp 2 (ComplexFibreLineL2 C σ hSmooth L P A H × ComplexFibreFormL2 C σ hSmooth L P H)

/-- The literal original smooth graph in its genuine Hilbert product. -/
def complexFibreIntegratedGlobalGraphCoordinates :
    ComplexFibreLineEnergySection C σ hSmooth L P A H →ₗ[ℂ]
      ComplexFibreIntegratedGraphAmbient C σ hSmooth L P A H :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((complexFibreLineL2Embedding C σ hSmooth L P A H).toLinearMap.prod
      (complexFibreLineL2SmoothDbar C σ hSmooth L P H A))

def complexFibreIntegratedGlobalGraph :
    Submodule ℂ (ComplexFibreIntegratedGraphAmbient C σ hSmooth L P A H) :=
  (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H)).topologicalClosure

instance : CompleteSpace (complexFibreIntegratedGlobalGraph C σ hSmooth L P A H) := by
  unfold complexFibreIntegratedGlobalGraph
  infer_instance

theorem complexFibreIntegratedGlobalGraph_isClosed :
    IsClosed (complexFibreIntegratedGlobalGraph C σ hSmooth L P A H :
      Set (ComplexFibreIntegratedGraphAmbient C σ hSmooth L P A H)) :=
  (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H)).isClosed_topologicalClosure

/-- Recover the localized derivative by adding the actual partition error. -/
def complexFibreIntegratedGlobalGraphRecovery :
    ComplexFibreIntegratedGraphAmbient C σ hSmooth L P A H →L[ℂ]
      ((P.frames → ChartL2) × (P.frames → ChartL2)) :=
  let U := (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H).toContinuousLinearMap.comp
    (WithLp.fstL 2 ℂ (ComplexFibreLineL2 C σ hSmooth L P A H)
      (ComplexFibreFormL2 C σ hSmooth L P H))
  let V := (complexFibreFiniteFormL2Carrier C σ hSmooth L P).subtypeL.comp
    ((complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H).toContinuousLinearMap.comp
      (WithLp.sndL 2 ℂ (ComplexFibreLineL2 C σ hSmooth L P A H)
        (ComplexFibreFormL2 C σ hSmooth L P H)))
  ((complexFibreFiniteL2Carrier C σ hSmooth L P).subtypeL.comp U).prod
    (V + (complexFibreFinitePartitionErrorExtension C σ hSmooth L P).comp U)

theorem complexFibreIntegratedGlobalGraphRecovery_ofSmooth
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreIntegratedGlobalGraphRecovery C σ hSmooth L P A H
      (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H f) =
    complexFibreFiniteLocalizedGraphCoordinates C σ hSmooth L P
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f) := by
  apply Prod.ext
  · change (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H
      (complexFibreLineL2Embedding C σ hSmooth L P A H f)).val = _
    rw [complexFibreIntegratedFiniteEquivalence_coe]
    rfl
  · change (complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H
        (complexFibreSmoothFormToL2 C σ hSmooth L P H
          (complexFibreOpenLineDbar C σ hSmooth L ⊤
            (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)))).val +
      complexFibreFinitePartitionErrorExtension C σ hSmooth L P
        (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H
          (complexFibreLineL2Embedding C σ hSmooth L P A H f)) = _
    rw [complexFibreIntegratedFiniteFormEquivalence_ofSmooth,
      complexFibreIntegratedFiniteEquivalence_coe,
      complexFibreFinitePartitionErrorExtension_coe]
    funext i
    change complexFibreFiniteFormL2Coordinates C σ hSmooth L P
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)) i +
      chartTestL2 (complexFibrePartitionDbarErrorTest C σ hSmooth L P i
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)) =
      chartTestL2 (chartDbar _ (complexFibrePartitionCoefficientTest C σ hSmooth L P i
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)))
    rw [complexFibreFiniteFormL2Coordinates_dbar,
      complexFibrePartitionCoefficientTest_dbar_split, chartTestL2_add]

/-- The recovery of every completed graph point belongs to the already proved localized graph. -/
theorem complexFibreIntegratedGlobalGraphRecovery_mem
    (g : complexFibreIntegratedGlobalGraph C σ hSmooth L P A H) :
    complexFibreIntegratedGlobalGraphRecovery C σ hSmooth L P A H g.val ∈
      complexFibreFiniteLocalizedGraph C σ hSmooth L P := by
  have hc : IsClosed {q : ComplexFibreIntegratedGraphAmbient C σ hSmooth L P A H |
      complexFibreIntegratedGlobalGraphRecovery C σ hSmooth L P A H q ∈
        complexFibreFiniteLocalizedGraph C σ hSmooth L P} :=
    (LinearMap.range (complexFibreFiniteLocalizedGraphCoordinates C σ hSmooth L P)).isClosed_topologicalClosure.preimage
      (complexFibreIntegratedGlobalGraphRecovery C σ hSmooth L P A H).continuous
  apply (closure_minimal ?_ hc) g.property
  rintro _ ⟨f, rfl⟩
  change complexFibreIntegratedGlobalGraphRecovery C σ hSmooth L P A H
    (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H f) ∈
      complexFibreFiniteLocalizedGraph C σ hSmooth L P
  rw [complexFibreIntegratedGlobalGraphRecovery_ofSmooth]
  exact (LinearMap.range (complexFibreFiniteLocalizedGraphCoordinates C σ hSmooth L P)).le_topologicalClosure
    (LinearMap.mem_range_self _ _)

def complexFibreIntegratedGlobalGraphToLocalized :
    complexFibreIntegratedGlobalGraph C σ hSmooth L P A H →L[ℂ]
      complexFibreFiniteLocalizedGraph C σ hSmooth L P :=
  ((complexFibreIntegratedGlobalGraphRecovery C σ hSmooth L P A H).comp
    (complexFibreIntegratedGlobalGraph C σ hSmooth L P A H).subtypeL).codRestrict _
      (complexFibreIntegratedGlobalGraphRecovery_mem C σ hSmooth L P A H)

def complexFibreIntegratedGlobalGraphInput :
    complexFibreIntegratedGlobalGraph C σ hSmooth L P A H →L[ℂ]
      ComplexFibreLineL2 C σ hSmooth L P A H :=
  (WithLp.fstL 2 ℂ _ _).comp (complexFibreIntegratedGlobalGraph C σ hSmooth L P A H).subtypeL

def complexFibreIntegratedGlobalGraphDerivative :
    complexFibreIntegratedGlobalGraph C σ hSmooth L P A H →L[ℂ]
      ComplexFibreFormL2 C σ hSmooth L P H :=
  (WithLp.sndL 2 ℂ _ _).comp (complexFibreIntegratedGlobalGraph C σ hSmooth L P A H).subtypeL

def complexFibreIntegratedGlobalGraphOfSmooth
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreIntegratedGlobalGraph C σ hSmooth L P A H :=
  ⟨complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H f,
    (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H)).le_topologicalClosure
      (LinearMap.mem_range_self _ f)⟩

theorem complexFibreIntegratedGlobalGraphOfSmooth_input
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
      (complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth L P A H f) =
    complexFibreLineL2Embedding C σ hSmooth L P A H f := rfl

/-- Agreement with the literal smooth global differential in the genuine all-form completion. -/
theorem complexFibreIntegratedGlobalGraphOfSmooth_derivative
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
      (complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth L P A H f) =
    complexFibreLineL2SmoothDbar C σ hSmooth L P H A f := rfl

theorem complexFibreIntegratedGlobalGraphOfSmooth_denseRange :
    DenseRange (complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth L P A H) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  change closure (Set.range (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H)) ⊆
    closure (Set.range (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H))
  exact subset_rfl

theorem complexFibreIntegratedGlobalGraphInput_denseRange :
    DenseRange (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H) := by
  apply DenseRange.of_comp (g := complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth L P A H)
  exact complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H

theorem complexFibreIntegratedGlobalGraphInput_injective :
    Function.Injective (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H) := by
  intro g h hgh
  have hloc : complexFibreIntegratedGlobalGraphToLocalized C σ hSmooth L P A H g =
      complexFibreIntegratedGlobalGraphToLocalized C σ hSmooth L P A H h := by
    apply complexFibreFiniteLocalizedGraphInput_injective C σ hSmooth L P
    change (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H
      (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g)).val =
      (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H
        (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H h)).val
    rw [hgh]
  have hd := congrArg (fun q : complexFibreFiniteLocalizedGraph C σ hSmooth L P => q.val.2) hloc
  change (complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H
      (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H g)).val +
        complexFibreFinitePartitionErrorExtension C σ hSmooth L P
          (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H
            (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g)) =
    (complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H
      (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H h)).val +
        complexFibreFinitePartitionErrorExtension C σ hSmooth L P
          (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H
            (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H h)) at hd
  rw [hgh] at hd
  have hder := (complexFibreIntegratedFiniteFormEquivalence C σ hSmooth L P H).injective
    (Subtype.ext (add_right_cancel hd))
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext hgh hder

/-- Compact inclusion into the genuine integrated degree-zero Hilbert completion. -/
theorem complexFibreIntegratedGlobalGraphInput_isCompactOperator :
    IsCompactOperator (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H) := by
  have hc : IsCompactOperator (complexFibreFiniteLocalizedGraphInputCarrier C σ hSmooth L P) :=
    (complexFibreFiniteLocalizedGraphInput_isCompactOperator C σ hSmooth L P).codRestrict
      (complexFibreFiniteLocalizedGraph_input_mem_carrier C σ hSmooth L P)
      (LinearMap.range (complexFibreFiniteL2Coordinates C σ hSmooth L P)).isClosed_topologicalClosure
  have ht := (hc.comp_clm (complexFibreIntegratedGlobalGraphToLocalized C σ hSmooth L P A H)).clm_comp
    (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H).symm.toContinuousLinearMap
  convert ht using 1
  funext g
  exact ((complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H).symm_apply_apply
    (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g)).symm

/-- Exact Hilbert graph norm, with the actual input and differential. -/
theorem complexFibreIntegratedGlobalGraph_norm_sq
    (g : complexFibreIntegratedGlobalGraph C σ hSmooth L P A H) :
    ‖g‖ ^ 2 = ‖complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g‖ ^ 2 +
      ‖complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H g‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 g.val

/-- The required graph estimate is proved from the genuine Hilbert graph norm. -/
theorem complexFibreIntegratedGlobalGraph_norm_le
    (g : complexFibreIntegratedGlobalGraph C σ hSmooth L P A H) :
    ‖g‖ ≤ ‖complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H g‖ +
      ‖complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g‖ := by
  have hs := complexFibreIntegratedGlobalGraph_norm_sq C σ hSmooth L P A H g
  have hd := norm_nonneg (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H g)
  have hi := norm_nonneg (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g)
  nlinarith [norm_nonneg g, mul_nonneg hd hi]

end ArithCoh.Archimedean
