module

public import RequestProject.Archimedean.ComplexFibreIntegratedGlobalGraph

/-!
# The actual densely defined closed global line Dolbeault operator

The operator is obtained from the closure of its literal smooth graph in the
two integrated Hilbert completions. The graph input is injective by the proved
localization comparison. The domain contains every original smooth section,
and the action there is precisely the original smooth global differential.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedDbarOperatorPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

def complexFibreIntegratedDbarProductGraph :
    Submodule ℂ (ComplexFibreLineL2 C σ hSmooth L P A H × ComplexFibreFormL2 C σ hSmooth L P H) :=
  (complexFibreIntegratedGlobalGraph C σ hSmooth L P A H).comap
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap

theorem complexFibreIntegratedDbarProductGraph_zero
    {v : ComplexFibreFormL2 C σ hSmooth L P H}
    (hv : (0, v) ∈ complexFibreIntegratedDbarProductGraph C σ hSmooth L P A H) : v = 0 := by
  let g : complexFibreIntegratedGlobalGraph C σ hSmooth L P A H :=
    ⟨WithLp.toLp 2 (0, v), hv⟩
  have hg : g = 0 := (complexFibreIntegratedGlobalGraphInput_injective C σ hSmooth L P A H)
    (show complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g =
      complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H 0 from rfl)
  exact congrArg (fun q => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H q) hg

def complexFibreIntegratedDbarOperator :
    ComplexFibreLineL2 C σ hSmooth L P A H →ₗ.[ℂ] ComplexFibreFormL2 C σ hSmooth L P H :=
  (complexFibreIntegratedDbarProductGraph C σ hSmooth L P A H).toLinearPMap

theorem complexFibreIntegratedDbarOperator_graph :
    (complexFibreIntegratedDbarOperator C σ hSmooth L P A H).graph =
      complexFibreIntegratedDbarProductGraph C σ hSmooth L P A H := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨u, v⟩ hp hu
  change u = 0 at hu
  subst u
  exact complexFibreIntegratedDbarProductGraph_zero C σ hSmooth L P A H hp

theorem complexFibreIntegratedDbarOperator_isClosed :
    (complexFibreIntegratedDbarOperator C σ hSmooth L P A H).IsClosed := by
  rw [LinearPMap.IsClosed, complexFibreIntegratedDbarOperator_graph]
  exact (complexFibreIntegratedGlobalGraph_isClosed C σ hSmooth L P A H).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℂ
      (ComplexFibreLineL2 C σ hSmooth L P A H)
      (ComplexFibreFormL2 C σ hSmooth L P H)).symm.continuous

theorem complexFibreIntegratedDbarProductGraph_smooth
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    (complexFibreLineL2Embedding C σ hSmooth L P A H f,
      complexFibreLineL2SmoothDbar C σ hSmooth L P H A f) ∈
      complexFibreIntegratedDbarProductGraph C σ hSmooth L P A H :=
  (complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth L P A H f).property

theorem complexFibreLineL2Embedding_mem_dbarDomain
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreLineL2Embedding C σ hSmooth L P A H f ∈
      (complexFibreIntegratedDbarOperator C σ hSmooth L P A H).domain := by
  have hg := complexFibreIntegratedDbarProductGraph_smooth C σ hSmooth L P A H f
  rw [← complexFibreIntegratedDbarOperator_graph, LinearPMap.mem_graph_iff] at hg
  obtain ⟨g, hgf, _⟩ := hg
  change (g : ComplexFibreLineL2 C σ hSmooth L P A H) =
    complexFibreLineL2Embedding C σ hSmooth L P A H f at hgf
  rw [← hgf]
  exact g.property

theorem complexFibreIntegratedDbarOperator_denseDomain :
    Dense ((complexFibreIntegratedDbarOperator C σ hSmooth L P A H).domain :
      Set (ComplexFibreLineL2 C σ hSmooth L P A H)) := by
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).mono
  rintro _ ⟨f, rfl⟩
  exact complexFibreLineL2Embedding_mem_dbarDomain C σ hSmooth L P A H f

theorem complexFibreIntegratedDbarOperator_onSmooth
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreIntegratedDbarOperator C σ hSmooth L P A H
      ⟨complexFibreLineL2Embedding C σ hSmooth L P A H f,
        complexFibreLineL2Embedding_mem_dbarDomain C σ hSmooth L P A H f⟩ =
      complexFibreLineL2SmoothDbar C σ hSmooth L P H A f := by
  have hg := complexFibreIntegratedDbarProductGraph_smooth C σ hSmooth L P A H f
  rw [← complexFibreIntegratedDbarOperator_graph, LinearPMap.mem_graph_iff] at hg
  obtain ⟨g, hgf, hgD⟩ := hg
  have he : g = ⟨complexFibreLineL2Embedding C σ hSmooth L P A H f,
      complexFibreLineL2Embedding_mem_dbarDomain C σ hSmooth L P A H f⟩ := Subtype.ext hgf
  rw [← he]
  exact hgD

end ArithCoh.Archimedean
