module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedGlobalGraph

/-!
# The actual densely defined closed global line Dolbeault operator

The operator is obtained from the closure of its literal smooth graph in the
two integrated Hilbert completions. The graph input is injective by the proved
localization comparison. The domain contains every original smooth section,
and the action there is precisely the original smooth global differential.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

def complexFibreIntegratedDbarProductGraph :
    Submodule ℂ (ComplexFibreLineL2 𝔛 P A H × ComplexFibreFormL2 𝔛 P H) :=
  (complexFibreIntegratedGlobalGraph 𝔛 P A H).comap
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap

theorem complexFibreIntegratedDbarProductGraph_zero
    {v : ComplexFibreFormL2 𝔛 P H}
    (hv : (0, v) ∈ complexFibreIntegratedDbarProductGraph 𝔛 P A H) : v = 0 := by
  let g : complexFibreIntegratedGlobalGraph 𝔛 P A H :=
    ⟨WithLp.toLp 2 (0, v), hv⟩
  have hg : g = 0 := (complexFibreIntegratedGlobalGraphInput_injective 𝔛 P A H)
    (show complexFibreIntegratedGlobalGraphInput 𝔛 P A H g =
      complexFibreIntegratedGlobalGraphInput 𝔛 P A H 0 from rfl)
  exact congrArg (fun q => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H q) hg

def complexFibreIntegratedDbarOperator :
    ComplexFibreLineL2 𝔛 P A H →ₗ.[ℂ] ComplexFibreFormL2 𝔛 P H :=
  (complexFibreIntegratedDbarProductGraph 𝔛 P A H).toLinearPMap

theorem complexFibreIntegratedDbarOperator_graph :
    (complexFibreIntegratedDbarOperator 𝔛 P A H).graph =
      complexFibreIntegratedDbarProductGraph 𝔛 P A H := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨u, v⟩ hp hu
  change u = 0 at hu
  subst u
  exact complexFibreIntegratedDbarProductGraph_zero 𝔛 P A H hp

theorem complexFibreIntegratedDbarOperator_isClosed :
    (complexFibreIntegratedDbarOperator 𝔛 P A H).IsClosed := by
  rw [LinearPMap.IsClosed, complexFibreIntegratedDbarOperator_graph]
  exact (complexFibreIntegratedGlobalGraph_isClosed 𝔛 P A H).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℂ
      (ComplexFibreLineL2 𝔛 P A H)
      (ComplexFibreFormL2 𝔛 P H)).symm.continuous

theorem complexFibreIntegratedDbarProductGraph_smooth
    (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    (complexFibreLineL2Embedding 𝔛 P A H f,
      complexFibreLineL2SmoothDbar 𝔛 P H A f) ∈
      complexFibreIntegratedDbarProductGraph 𝔛 P A H :=
  (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f).property

theorem complexFibreLineL2Embedding_mem_dbarDomain
    (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    complexFibreLineL2Embedding 𝔛 P A H f ∈
      (complexFibreIntegratedDbarOperator 𝔛 P A H).domain := by
  have hg := complexFibreIntegratedDbarProductGraph_smooth 𝔛 P A H f
  rw [← complexFibreIntegratedDbarOperator_graph, LinearPMap.mem_graph_iff] at hg
  obtain ⟨g, hgf, _⟩ := hg
  change (g : ComplexFibreLineL2 𝔛 P A H) =
    complexFibreLineL2Embedding 𝔛 P A H f at hgf
  rw [← hgf]
  exact g.property

theorem complexFibreIntegratedDbarOperator_denseDomain :
    Dense ((complexFibreIntegratedDbarOperator 𝔛 P A H).domain :
      Set (ComplexFibreLineL2 𝔛 P A H)) := by
  apply (complexFibreLineL2Embedding_denseRange 𝔛 P A H).mono
  rintro _ ⟨f, rfl⟩
  exact complexFibreLineL2Embedding_mem_dbarDomain 𝔛 P A H f

theorem complexFibreIntegratedDbarOperator_onSmooth
    (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    complexFibreIntegratedDbarOperator 𝔛 P A H
      ⟨complexFibreLineL2Embedding 𝔛 P A H f,
        complexFibreLineL2Embedding_mem_dbarDomain 𝔛 P A H f⟩ =
      complexFibreLineL2SmoothDbar 𝔛 P H A f := by
  have hg := complexFibreIntegratedDbarProductGraph_smooth 𝔛 P A H f
  rw [← complexFibreIntegratedDbarOperator_graph, LinearPMap.mem_graph_iff] at hg
  obtain ⟨g, hgf, hgD⟩ := hg
  have he : g = ⟨complexFibreLineL2Embedding 𝔛 P A H f,
      complexFibreLineL2Embedding_mem_dbarDomain 𝔛 P A H f⟩ := Subtype.ext hgf
  rw [← he]
  exact hgD

end ArithCoh.Archimedean.AtlasPort