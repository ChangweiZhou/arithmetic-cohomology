module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedFiniteEquivalence
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedFiniteFormEquivalence
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The genuine integrated Hilbert graph of the global line Dolbeault operator

Take the closure of the literal smooth differential graph in the Hilbert
product of the actual degree-zero and all-form integrated completions. The
proved coefficient equivalences and bounded partition error map this graph
into the accepted localized graph, giving injective and compact input inclusion.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

abbrev ComplexFibreIntegratedGraphAmbient :=
  WithLp 2 (ComplexFibreLineL2 𝔛 P A H × ComplexFibreFormL2 𝔛 P H)

/-- The literal original smooth graph in its genuine Hilbert product. -/
def complexFibreIntegratedGlobalGraphCoordinates :
    ComplexFibreLineEnergySection 𝔛 P A H →ₗ[ℂ]
      ComplexFibreIntegratedGraphAmbient 𝔛 P A H :=
  (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
    ((complexFibreLineL2Embedding 𝔛 P A H).toLinearMap.prod
      (complexFibreLineL2SmoothDbar 𝔛 P H A))

def complexFibreIntegratedGlobalGraph :
    Submodule ℂ (ComplexFibreIntegratedGraphAmbient 𝔛 P A H) :=
  (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H)).topologicalClosure

instance : CompleteSpace (complexFibreIntegratedGlobalGraph 𝔛 P A H) := by
  unfold complexFibreIntegratedGlobalGraph
  infer_instance

theorem complexFibreIntegratedGlobalGraph_isClosed :
    IsClosed (complexFibreIntegratedGlobalGraph 𝔛 P A H :
      Set (ComplexFibreIntegratedGraphAmbient 𝔛 P A H)) :=
  (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H)).isClosed_topologicalClosure

/-- Recover the localized derivative by adding the actual partition error. -/
def complexFibreIntegratedGlobalGraphRecovery :
    ComplexFibreIntegratedGraphAmbient 𝔛 P A H →L[ℂ]
      ((P.frames → ChartL2) × (P.frames → ChartL2)) :=
  let U := (complexFibreIntegratedFiniteEquivalence 𝔛 P A H).toContinuousLinearMap.comp
    (WithLp.fstL 2 ℂ (ComplexFibreLineL2 𝔛 P A H)
      (ComplexFibreFormL2 𝔛 P H))
  let V := (complexFibreFiniteFormL2Carrier 𝔛 P).subtypeL.comp
    ((complexFibreIntegratedFiniteFormEquivalence 𝔛 P H).toContinuousLinearMap.comp
      (WithLp.sndL 2 ℂ (ComplexFibreLineL2 𝔛 P A H)
        (ComplexFibreFormL2 𝔛 P H)))
  ((complexFibreFiniteL2Carrier 𝔛 P).subtypeL.comp U).prod
    (V + (complexFibreFinitePartitionErrorExtension 𝔛 P).comp U)

theorem complexFibreIntegratedGlobalGraphRecovery_ofSmooth
    (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    complexFibreIntegratedGlobalGraphRecovery 𝔛 P A H
      (complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H f) =
    complexFibreFiniteLocalizedGraphCoordinates 𝔛 P
      (complexFibreLineEnergySectionEquiv 𝔛 P A H f) := by
  apply Prod.ext
  · change (complexFibreIntegratedFiniteEquivalence 𝔛 P A H
      (complexFibreLineL2Embedding 𝔛 P A H f)).val = _
    rw [complexFibreIntegratedFiniteEquivalence_coe]
    rfl
  · change (complexFibreIntegratedFiniteFormEquivalence 𝔛 P H
        (complexFibreSmoothFormToL2 𝔛 P H
          (complexFibreOpenLineDbar 𝔛 ⊤
            (complexFibreLineEnergySectionEquiv 𝔛 P A H f)))).val +
      complexFibreFinitePartitionErrorExtension 𝔛 P
        (complexFibreIntegratedFiniteEquivalence 𝔛 P A H
          (complexFibreLineL2Embedding 𝔛 P A H f)) = _
    rw [complexFibreIntegratedFiniteFormEquivalence_ofSmooth,
      complexFibreIntegratedFiniteEquivalence_coe,
      complexFibreFinitePartitionErrorExtension_coe]
    funext i
    change complexFibreFiniteFormL2Coordinates 𝔛 P
        (complexFibreOpenLineDbar 𝔛 ⊤
          (complexFibreLineEnergySectionEquiv 𝔛 P A H f)) i +
      chartTestL2 (complexFibrePartitionDbarErrorTest 𝔛 P i
        (complexFibreLineEnergySectionEquiv 𝔛 P A H f)) =
      chartTestL2 (chartDbar _ (complexFibrePartitionCoefficientTest 𝔛 P i
        (complexFibreLineEnergySectionEquiv 𝔛 P A H f)))
    rw [complexFibreFiniteFormL2Coordinates_dbar,
      complexFibrePartitionCoefficientTest_dbar_split, chartTestL2_add]

/-- The recovery of every completed graph point belongs to the already proved localized graph. -/
theorem complexFibreIntegratedGlobalGraphRecovery_mem
    (g : complexFibreIntegratedGlobalGraph 𝔛 P A H) :
    complexFibreIntegratedGlobalGraphRecovery 𝔛 P A H g.val ∈
      complexFibreFiniteLocalizedGraph 𝔛 P := by
  have hc : IsClosed {q : ComplexFibreIntegratedGraphAmbient 𝔛 P A H |
      complexFibreIntegratedGlobalGraphRecovery 𝔛 P A H q ∈
        complexFibreFiniteLocalizedGraph 𝔛 P} :=
    (LinearMap.range (complexFibreFiniteLocalizedGraphCoordinates 𝔛 P)).isClosed_topologicalClosure.preimage
      (complexFibreIntegratedGlobalGraphRecovery 𝔛 P A H).continuous
  apply (closure_minimal ?_ hc) g.property
  rintro _ ⟨f, rfl⟩
  change complexFibreIntegratedGlobalGraphRecovery 𝔛 P A H
    (complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H f) ∈
      complexFibreFiniteLocalizedGraph 𝔛 P
  rw [complexFibreIntegratedGlobalGraphRecovery_ofSmooth]
  exact (LinearMap.range (complexFibreFiniteLocalizedGraphCoordinates 𝔛 P)).le_topologicalClosure
    (LinearMap.mem_range_self _ _)

def complexFibreIntegratedGlobalGraphToLocalized :
    complexFibreIntegratedGlobalGraph 𝔛 P A H →L[ℂ]
      complexFibreFiniteLocalizedGraph 𝔛 P :=
  ((complexFibreIntegratedGlobalGraphRecovery 𝔛 P A H).comp
    (complexFibreIntegratedGlobalGraph 𝔛 P A H).subtypeL).codRestrict _
      (complexFibreIntegratedGlobalGraphRecovery_mem 𝔛 P A H)

def complexFibreIntegratedGlobalGraphInput :
    complexFibreIntegratedGlobalGraph 𝔛 P A H →L[ℂ]
      ComplexFibreLineL2 𝔛 P A H :=
  (WithLp.fstL 2 ℂ _ _).comp (complexFibreIntegratedGlobalGraph 𝔛 P A H).subtypeL

def complexFibreIntegratedGlobalGraphDerivative :
    complexFibreIntegratedGlobalGraph 𝔛 P A H →L[ℂ]
      ComplexFibreFormL2 𝔛 P H :=
  (WithLp.sndL 2 ℂ _ _).comp (complexFibreIntegratedGlobalGraph 𝔛 P A H).subtypeL

def complexFibreIntegratedGlobalGraphOfSmooth
    (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    complexFibreIntegratedGlobalGraph 𝔛 P A H :=
  ⟨complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H f,
    (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H)).le_topologicalClosure
      (LinearMap.mem_range_self _ f)⟩

theorem complexFibreIntegratedGlobalGraphOfSmooth_input
    (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    complexFibreIntegratedGlobalGraphInput 𝔛 P A H
      (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f) =
    complexFibreLineL2Embedding 𝔛 P A H f := rfl

/-- Agreement with the literal smooth global differential in the genuine all-form completion. -/
theorem complexFibreIntegratedGlobalGraphOfSmooth_derivative
    (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
      (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f) =
    complexFibreLineL2SmoothDbar 𝔛 P H A f := rfl

theorem complexFibreIntegratedGlobalGraphOfSmooth_denseRange :
    DenseRange (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  change closure (Set.range (complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H)) ⊆
    closure (Set.range (complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H))
  exact subset_rfl

theorem complexFibreIntegratedGlobalGraphInput_denseRange :
    DenseRange (complexFibreIntegratedGlobalGraphInput 𝔛 P A H) := by
  apply DenseRange.of_comp (g := complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H)
  exact complexFibreLineL2Embedding_denseRange 𝔛 P A H

theorem complexFibreIntegratedGlobalGraphInput_injective :
    Function.Injective (complexFibreIntegratedGlobalGraphInput 𝔛 P A H) := by
  intro g h hgh
  have hloc : complexFibreIntegratedGlobalGraphToLocalized 𝔛 P A H g =
      complexFibreIntegratedGlobalGraphToLocalized 𝔛 P A H h := by
    apply complexFibreFiniteLocalizedGraphInput_injective 𝔛 P
    change (complexFibreIntegratedFiniteEquivalence 𝔛 P A H
      (complexFibreIntegratedGlobalGraphInput 𝔛 P A H g)).val =
      (complexFibreIntegratedFiniteEquivalence 𝔛 P A H
        (complexFibreIntegratedGlobalGraphInput 𝔛 P A H h)).val
    rw [hgh]
  have hd := congrArg (fun q : complexFibreFiniteLocalizedGraph 𝔛 P => q.val.2) hloc
  change (complexFibreIntegratedFiniteFormEquivalence 𝔛 P H
      (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g)).val +
        complexFibreFinitePartitionErrorExtension 𝔛 P
          (complexFibreIntegratedFiniteEquivalence 𝔛 P A H
            (complexFibreIntegratedGlobalGraphInput 𝔛 P A H g)) =
    (complexFibreIntegratedFiniteFormEquivalence 𝔛 P H
      (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H h)).val +
        complexFibreFinitePartitionErrorExtension 𝔛 P
          (complexFibreIntegratedFiniteEquivalence 𝔛 P A H
            (complexFibreIntegratedGlobalGraphInput 𝔛 P A H h)) at hd
  rw [hgh] at hd
  have hder := (complexFibreIntegratedFiniteFormEquivalence 𝔛 P H).injective
    (Subtype.ext (add_right_cancel hd))
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext hgh hder

/-- Compact inclusion into the genuine integrated degree-zero Hilbert completion. -/
theorem complexFibreIntegratedGlobalGraphInput_isCompactOperator :
    IsCompactOperator (complexFibreIntegratedGlobalGraphInput 𝔛 P A H) := by
  have hc : IsCompactOperator (complexFibreFiniteLocalizedGraphInputCarrier 𝔛 P) :=
    (complexFibreFiniteLocalizedGraphInput_isCompactOperator 𝔛 P).codRestrict
      (complexFibreFiniteLocalizedGraph_input_mem_carrier 𝔛 P)
      (LinearMap.range (complexFibreFiniteL2Coordinates 𝔛 P)).isClosed_topologicalClosure
  have ht := (hc.comp_clm (complexFibreIntegratedGlobalGraphToLocalized 𝔛 P A H)).clm_comp
    (complexFibreIntegratedFiniteEquivalence 𝔛 P A H).symm.toContinuousLinearMap
  convert ht using 1
  funext g
  exact ((complexFibreIntegratedFiniteEquivalence 𝔛 P A H).symm_apply_apply
    (complexFibreIntegratedGlobalGraphInput 𝔛 P A H g)).symm

/-- Exact Hilbert graph norm, with the actual input and differential. -/
theorem complexFibreIntegratedGlobalGraph_norm_sq
    (g : complexFibreIntegratedGlobalGraph 𝔛 P A H) :
    ‖g‖ ^ 2 = ‖complexFibreIntegratedGlobalGraphInput 𝔛 P A H g‖ ^ 2 +
      ‖complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 g.val

/-- The required graph estimate is proved from the genuine Hilbert graph norm. -/
theorem complexFibreIntegratedGlobalGraph_norm_le
    (g : complexFibreIntegratedGlobalGraph 𝔛 P A H) :
    ‖g‖ ≤ ‖complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g‖ +
      ‖complexFibreIntegratedGlobalGraphInput 𝔛 P A H g‖ := by
  have hs := complexFibreIntegratedGlobalGraph_norm_sq 𝔛 P A H g
  have hd := norm_nonneg (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g)
  have hi := norm_nonneg (complexFibreIntegratedGlobalGraphInput 𝔛 P A H g)
  nlinarith [norm_nonneg g, mul_nonneg hd hi]

end ArithCoh.Archimedean.AtlasPort