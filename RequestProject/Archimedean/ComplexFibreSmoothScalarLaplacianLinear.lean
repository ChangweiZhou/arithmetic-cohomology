module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacian
public import RequestProject.Archimedean.ComplexFibreScalarAreaL2Equivalence

set_option autoImplicit false

/-! Complex linearity of the actual original smooth scalar Laplacian,
derived from the independently constructed linear closed T*T graph and the
injective original smooth scalar L² realization. The elementary injectivity
argument follows the accepted Faltings real-correction proof, without importing
its unrelated inverse regularity or their additional held inputs. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance smoothScalarLaplacianLinearTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance smoothScalarLaplacianLinearMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance smoothScalarLaplacianLinearBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "J" => complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
local notation "L" => complexFibreScalarPositiveDbar C σ hSmooth P A
local notation "Δ" => complexFibreSmoothScalarLaplacian C σ hSmooth A

private theorem boundary_smoothScalarToAreaL2_injective : Function.Injective J := by
  intro f g hfg
  have h : complexFibreLineL2Embedding C σ hSmooth O P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm
          (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)) =
      complexFibreLineL2Embedding C σ hSmooth O P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm
          (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g)) := by
    apply (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).injective
    rw [complexFibreUnitLineScalarAreaL2Equiv_scalar C σ hSmooth P A f,
      complexFibreUnitLineScalarAreaL2Equiv_scalar C σ hSmooth P A g]
    exact hfg
  have h' := (complexFibreLineL2Embedding C σ hSmooth O P A H).injective h
  have h'' := (complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm.injective h'
  exact (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).injective h''

private theorem boundary_smoothScalar_graph (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (J f, J (Δ f)) ∈ (L).graph := by
  have h := (L).mem_graph
    ⟨J f, complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A f⟩
  rwa [complexFibreScalarPositiveDbar_smooth_laplacian C σ hSmooth P A f] at h

/-- The genuine smooth scalar operator is a complex linear map on its
original smooth carrier; no action identity is assumed. -/
def complexFibreSmoothScalarLaplacianLinearMap :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℂ]
      complexFibreSmoothScalarSubmodule C σ hSmooth where
  toFun := Δ
  map_add' f g := by
    apply boundary_smoothScalarToAreaL2_injective C σ hSmooth P A
    rw [map_add]
    exact (L).mem_graph_snd_inj (boundary_smoothScalar_graph C σ hSmooth P A (f + g))
      ((L).graph.add_mem (boundary_smoothScalar_graph C σ hSmooth P A f)
        (boundary_smoothScalar_graph C σ hSmooth P A g)) (map_add J f g)
  map_smul' c f := by
    apply boundary_smoothScalarToAreaL2_injective C σ hSmooth P A
    rw [map_smul]
    exact (L).mem_graph_snd_inj (boundary_smoothScalar_graph C σ hSmooth P A (c • f))
      ((L).graph.smul_mem c (boundary_smoothScalar_graph C σ hSmooth P A f)) (map_smul J c f)

@[simp] theorem complexFibreSmoothScalarLaplacianLinearMap_apply
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarLaplacianLinearMap C σ hSmooth P A f = Δ f := rfl

end ArithCoh.Archimedean
end
