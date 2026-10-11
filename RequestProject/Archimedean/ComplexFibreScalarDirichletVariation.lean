module

public import RequestProject.Archimedean.ComplexFibreScalarAreaL2Equivalence
public import RequestProject.Archimedean.ComplexFibreIntegratedGlobalGraph
public import RequestProject.Archimedean.HilbertCompactGraphEstimate
public import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
set_option pp.rawOnError true

/-! Actual disk-constrained variations in the original global Dolbeault graph.
The constraint is a.e. vanishing for the genuine scalar-area measure. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean

/-- Restricting the proved compact graph estimate to a closed subspace still
produces closed derivative range. This helper keeps the genuine caller small. -/
private theorem dirichlet_closedRange_restrict
    {E F Q : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (T : E →L[ℂ] F) (J : E →L[ℂ] Q) (hJ : IsCompactOperator J)
    (W : Submodule ℂ E) (hW : IsClosed (W : Set E))
    (hest : ∀ x : E, ‖x‖ ≤ ‖T x‖ + ‖J x‖) :
    IsClosed (Set.range (T.comp W.subtypeL)) := by
  letI : CompleteSpace W := hW.completeSpace_coe
  have hc : IsCompactOperator (J.comp W.subtypeL) := hJ.comp_clm W.subtypeL
  apply isClosed_range_of_compact_graph_estimate (T.comp W.subtypeL)
    (J.comp W.subtypeL) hc (C := 1) zero_lt_one
  intro x
  change ‖(x : E)‖ ≤ 1 * (‖T (x : E)‖ + ‖J (x : E)‖)
  simpa only [one_mul] using hest (x : E)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance dirichletVariationTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance dirichletVariationMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance dirichletVariationBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A

/-- The completed original graph input, in the actual scalar area L² space. -/
def complexFibreScalarEnergyInput : G →L[ℂ] Lp ℂ 2 μ :=
  (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).toLinearIsometry.toContinuousLinearMap.comp
    (complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H)

/-- An original smooth scalar gives its literal point in the actual graph. -/
def complexFibreScalarEnergyGraphOfSmooth (f : complexFibreSmoothScalarSubmodule C σ hSmooth) : G :=
  complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth O P A H
    ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f))

/-- The graph's scalar realization agrees with the original scalar a.e. class. -/
theorem complexFibreScalarEnergyInput_ofSmooth (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreScalarEnergyInput C σ hSmooth P A
      (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f) =
        complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f :=
  complexFibreUnitLineScalarAreaL2Equiv_scalar C σ hSmooth P A f

variable (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a : ℝ)
local notation "B" => OpenPartialHomeomorph.symm (complexFibreLineFrameChart C σ hSmooth O j) ''
  Metric.ball (0 : ℂ) (Real.exp a)

/-- Restriction to the literal original coordinate disk, as a bounded L² map. -/
def complexFibreScalarDiskRestriction : G →L[ℂ] Lp ℂ 2 ((μ).restrict B) :=
  (LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ μ 2 B).comp
    (complexFibreScalarEnergyInput C σ hSmooth P A)

/-- Variations vanish on the prescribed smaller disk in the actual area measure. -/
def complexFibreScalarDirichletVariations : Submodule ℂ G :=
  (complexFibreScalarDiskRestriction C σ hSmooth P A j a).ker

theorem complexFibreScalarDirichletVariations_isClosed :
    IsClosed (complexFibreScalarDirichletVariations C σ hSmooth P A j a : Set G) :=
  (complexFibreScalarDiskRestriction C σ hSmooth P A j a).isClosed_ker

/-- Membership is actual a.e. vanishing, not a supplied abstract boundary condition. -/
theorem mem_complexFibreScalarDirichletVariations_iff (v : G) :
    v ∈ complexFibreScalarDirichletVariations C σ hSmooth P A j a ↔
      complexFibreScalarEnergyInput C σ hSmooth P A v =ᵐ[(μ).restrict B] 0 := by
  change complexFibreScalarDiskRestriction C σ hSmooth P A j a v = 0 ↔ _
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have h := LpToLpRestrictCLM_coeFn ℂ B (complexFibreScalarEnergyInput C σ hSmooth P A v)
  exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

/-- The derivative of actual disk-vanishing variations has closed range.
Compactness and the original graph estimate produce this property. -/
theorem complexFibreScalarDirichletDerivative_isClosed_range :
    IsClosed (Set.range ((complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H).comp
      (complexFibreScalarDirichletVariations C σ hSmooth P A j a).subtypeL)) := by
  exact dirichlet_closedRange_restrict
    (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H)
    (complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H)
    (complexFibreIntegratedGlobalGraphInput_isCompactOperator C σ hSmooth O P A H)
    (complexFibreScalarDirichletVariations C σ hSmooth P A j a)
    (complexFibreScalarDirichletVariations_isClosed C σ hSmooth P A j a)
    (complexFibreIntegratedGlobalGraph_norm_le C σ hSmooth O P A H)

end ArithCoh.Archimedean
end
