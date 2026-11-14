module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedWeakResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedDbarOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedGlobalClosedRange
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The weak resolvent solves the actual unbounded-adjoint equation

The completed-graph weak solution has derivative in the domain of the genuine
unbounded adjoint of the densely defined global Dolbeault operator. The adjoint
of its derivative is exactly the forcing term minus the solution input.
Thus the previously constructed compact operator solves the actual shifted
`I + dbar* dbar` equation, without a smooth-regularity assertion.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "G" => complexFibreIntegratedGlobalGraph 𝔛 P A H
local notation "E" => ComplexFibreLineL2 𝔛 P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput 𝔛 P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "T" => complexFibreIntegratedDbarOperator 𝔛 P A H
local notation "S" => complexFibreIntegratedWeakSolution 𝔛 P A H
local notation "R" => complexFibreIntegratedWeakResolvent 𝔛 P A H

/-- Every element of the closed operator domain lifts to the actual Hilbert graph. -/
def complexFibreIntegratedDbarDomainGraphLift (v : (T).domain) : G :=
  ⟨WithLp.toLp 2 ((v : E), T v), by
    change ((v : E), T v) ∈ complexFibreIntegratedDbarProductGraph 𝔛 P A H
    rw [← complexFibreIntegratedDbarOperator_graph]
    exact (T).mem_graph v⟩

theorem complexFibreIntegratedDbarDomainGraphLift_input (v : (T).domain) :
    J (complexFibreIntegratedDbarDomainGraphLift 𝔛 P A H v) = (v : E) := rfl

theorem complexFibreIntegratedDbarDomainGraphLift_derivative (v : (T).domain) :
    D (complexFibreIntegratedDbarDomainGraphLift 𝔛 P A H v) = T v := rfl

theorem complexFibreIntegratedGlobalGraph_mem_dbarGraph (u : G) :
    (J u, D u) ∈ (T).graph := by
  rw [complexFibreIntegratedDbarOperator_graph]
  exact u.property

theorem complexFibreIntegratedGlobalGraphInput_mem_dbarDomain (u : G) :
    J u ∈ (T).domain :=
  LinearPMap.mem_domain_of_mem_graph (f := T)
    (complexFibreIntegratedGlobalGraph_mem_dbarGraph 𝔛 P A H u)

theorem complexFibreIntegratedDbarOperator_onGraph (u : G) :
    T ⟨J u, complexFibreIntegratedGlobalGraphInput_mem_dbarDomain 𝔛 P A H u⟩ =
      D u := by
  apply (T).mem_graph_snd_inj
    ((T).mem_graph ⟨J u,
      complexFibreIntegratedGlobalGraphInput_mem_dbarDomain 𝔛 P A H u⟩)
    (complexFibreIntegratedGlobalGraph_mem_dbarGraph 𝔛 P A H u)
  rfl

/-- The actual unbounded operator and the Hilbert graph derivative have exactly the same range. -/
theorem complexFibreIntegratedDbarOperator_range_eq_graphDerivative_range :
    Set.range T = Set.range D := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨complexFibreIntegratedDbarDomainGraphLift 𝔛 P A H u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨J u, complexFibreIntegratedGlobalGraphInput_mem_dbarDomain 𝔛 P A H u⟩,
      complexFibreIntegratedDbarOperator_onGraph 𝔛 P A H u⟩

/-- Closed range of the genuine densely defined unbounded global Dolbeault operator. -/
theorem complexFibreIntegratedDbarOperator_isClosed_range : IsClosed (Set.range T) := by
  rw [complexFibreIntegratedDbarOperator_range_eq_graphDerivative_range]
  exact complexFibreIntegratedGlobalGraphDerivative_isClosed_range 𝔛 P A H

/-- The weak equation supplies exactly the bounded functional defining the unbounded adjoint. -/
theorem complexFibreIntegratedWeakSolution_adjoint_pairing (f : E) (v : (T).domain) :
    ⟪f - R f, (v : E)⟫_ℂ = ⟪D (S f), T v⟫_ℂ := by
  have hv := complexFibreIntegratedWeakSolution_variational 𝔛 P A H f
    (complexFibreIntegratedDbarDomainGraphLift 𝔛 P A H v)
  change ⟪R f, (v : E)⟫_ℂ + ⟪D (S f), T v⟫_ℂ = ⟪f, (v : E)⟫_ℂ at hv
  rw [inner_sub_left, ← hv]
  abel

theorem complexFibreIntegratedWeakSolution_derivative_mem_adjointDomain (f : E) :
    D (S f) ∈ (T).adjoint.domain :=
  LinearPMap.mem_adjoint_domain_of_exists («T» := T) _
    ⟨f - R f, complexFibreIntegratedWeakSolution_adjoint_pairing 𝔛 P A H f⟩

theorem complexFibreIntegratedWeakSolution_adjoint_derivative (f : E) :
    (T).adjoint ⟨D (S f),
      complexFibreIntegratedWeakSolution_derivative_mem_adjointDomain 𝔛 P A H f⟩ =
      f - R f :=
  LinearPMap.adjoint_apply_eq («T» := T)
    (complexFibreIntegratedDbarOperator_denseDomain 𝔛 P A H) _
    (complexFibreIntegratedWeakSolution_adjoint_pairing 𝔛 P A H f)

theorem complexFibreIntegratedWeakResolvent_mem_dbarDomain (f : E) :
    R f ∈ (T).domain :=
  complexFibreIntegratedGlobalGraphInput_mem_dbarDomain 𝔛 P A H (S f)

theorem complexFibreIntegratedWeakResolvent_dbar (f : E) :
    T ⟨R f, complexFibreIntegratedWeakResolvent_mem_dbarDomain 𝔛 P A H f⟩ =
      D (S f) :=
  complexFibreIntegratedDbarOperator_onGraph 𝔛 P A H (S f)

/-- The literal shifted Laplacian equation in the genuine integrated degree-zero space. -/
theorem complexFibreIntegratedWeakResolvent_shiftedEquation (f : E) :
    R f + (T).adjoint ⟨D (S f),
      complexFibreIntegratedWeakSolution_derivative_mem_adjointDomain 𝔛 P A H f⟩ =
      f := by
  rw [complexFibreIntegratedWeakSolution_adjoint_derivative]
  abel

/-- Any solution in the genuine domain of `dbar* dbar` equals the constructed resolvent. -/
theorem complexFibreIntegratedWeakResolvent_shiftedEquation_unique (f : E) (u : (T).domain)
    (hu : T u ∈ (T).adjoint.domain)
    (hsol : (u : E) + (T).adjoint ⟨T u, hu⟩ = f) : (u : E) = R f := by
  have hg : ComplexFibreIntegratedWeakEquation 𝔛 P A H f
      (complexFibreIntegratedDbarDomainGraphLift 𝔛 P A H u) := by
    intro v
    let v' : (T).domain :=
      ⟨J v, complexFibreIntegratedGlobalGraphInput_mem_dbarDomain 𝔛 P A H v⟩
    have ha := LinearPMap.adjoint_isFormalAdjoint («T» := T)
      (complexFibreIntegratedDbarOperator_denseDomain 𝔛 P A H)
      ⟨T u, hu⟩ v'
    change ⟪(T).adjoint ⟨T u, hu⟩, J v⟫_ℂ = ⟪T u, T v'⟫_ℂ at ha
    rw [complexFibreIntegratedDbarOperator_onGraph] at ha
    change ⟪(u : E), J v⟫_ℂ + ⟪T u, D v⟫_ℂ = ⟪f, J v⟫_ℂ
    rw [← ha, ← inner_add_left, hsol]
  have heq := complexFibreIntegratedWeakSolution_unique 𝔛 P A H f
    (complexFibreIntegratedDbarDomainGraphLift 𝔛 P A H u) hg
  exact congrArg J heq

end ArithCoh.Archimedean.AtlasPort