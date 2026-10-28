module

public import RequestProject.Jorgenson.Degeneration.SpinRadialWeakResolvent

/-! # Actual unbounded adjoint and radial Laplacian resolvent equation

The constructed weak solution belongs to the genuine closed-factor domain;
its derivative belongs to the genuine Hilbert adjoint domain. It solves
(I+A* A)u=f there. On original tests the Hilbert adjoint is exactly the
already derived formal-adjoint differential expression.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)

local notation "G" => factorHilbertGraph ℓ k hℓ
local notation "T" => closedFactor ℓ k hℓ
local notation "J" => graphInput ℓ k hℓ
local notation "D" => graphDerivative ℓ k hℓ
local notation "S" => weakSolution ℓ k hℓ
local notation "R" => weakResolvent ℓ k hℓ

def domainGraphLift (v : (T).domain) : G :=
  ⟨WithLp.toLp 2 ((v : RadialL2), T v), by
    change ((v : RadialL2), T v) ∈ factorClosedGraph ℓ k hℓ
    rw [← closedFactor_graph]
    exact (T).mem_graph v⟩

theorem graphInput_mem_domain (u : G) : J u ∈ (T).domain :=
  LinearPMap.mem_domain_of_mem_graph (f := T) (graph_mem ℓ k hℓ u)

theorem closedFactor_onGraph (u : G) : T ⟨J u, graphInput_mem_domain ℓ k hℓ u⟩ = D u := by
  apply (T).mem_graph_snd_inj ((T).mem_graph ⟨J u, graphInput_mem_domain ℓ k hℓ u⟩)
    (graph_mem ℓ k hℓ u)
  rfl

theorem weakSolution_adjoint_pairing (f : RadialL2) (v : (T).domain) :
    ⟪f - R f, (v : RadialL2)⟫_ℂ = ⟪D (S f), T v⟫_ℂ := by
  have hv := weakSolution_variational ℓ k hℓ f (domainGraphLift ℓ k hℓ v)
  change ⟪R f, (v : RadialL2)⟫_ℂ + ⟪D (S f), T v⟫_ℂ = ⟪f, (v : RadialL2)⟫_ℂ at hv
  rw [inner_sub_left, ← hv]
  abel

theorem weakSolution_derivative_mem_adjointDomain (f : RadialL2) :
    D (S f) ∈ (T).adjoint.domain :=
  LinearPMap.mem_adjoint_domain_of_exists («T» := T) _
    ⟨f - R f, weakSolution_adjoint_pairing ℓ k hℓ f⟩

/-- Genuine adjoint equation, including its proved domain membership. -/
theorem weakSolution_adjoint_derivative (f : RadialL2) :
    (T).adjoint ⟨D (S f), weakSolution_derivative_mem_adjointDomain ℓ k hℓ f⟩ = f - R f :=
  LinearPMap.adjoint_apply_eq («T» := T) (closedFactor_denseDomain ℓ k hℓ) _
    (weakSolution_adjoint_pairing ℓ k hℓ f)

theorem closedFactor_test_adjoint_pairing (t : RadialTest) (v : (T).domain) :
    ⟪testL2 (testAdjoint ℓ k hℓ t), (v : RadialL2)⟫_ℂ = ⟪testL2 t, T v⟫_ℂ := by
  have hp : ((v : RadialL2), T v) ∈ factorClosedGraph ℓ k hℓ := by
    rw [← closedFactor_graph]
    exact (T).mem_graph v
  have hi := factorClosedGraph_weak_identity ℓ k hℓ hp t
  simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) hi).symm

theorem testL2_mem_adjointDomain (t : RadialTest) : testL2 t ∈ (T).adjoint.domain :=
  LinearPMap.mem_adjoint_domain_of_exists («T» := T) _
    ⟨testL2 (testAdjoint ℓ k hℓ t), closedFactor_test_adjoint_pairing ℓ k hℓ t⟩

theorem closedFactor_adjoint_onTest (t : RadialTest) :
    (T).adjoint ⟨testL2 t, testL2_mem_adjointDomain ℓ k hℓ t⟩ = testL2 (testAdjoint ℓ k hℓ t) :=
  LinearPMap.adjoint_apply_eq («T» := T) (closedFactor_denseDomain ℓ k hℓ) _
    (closedFactor_test_adjoint_pairing ℓ k hℓ t)

theorem closedFactor_adjoint_denseDomain : Dense ((T).adjoint.domain : Set RadialL2) := by
  apply denseRange_testL2.mono
  rintro _ ⟨f, rfl⟩
  exact testL2_mem_adjointDomain ℓ k hℓ f

/-- Every forcing term has an actual unbounded (I+A* A)-solution. -/
theorem weakLaplacian_solution (f : RadialL2) :
    ∃ hu : R f ∈ (T).domain, ∃ hd : T ⟨R f, hu⟩ ∈ (T).adjoint.domain,
      (T).adjoint ⟨T ⟨R f, hu⟩, hd⟩ = f - R f := by
  have hu : R f ∈ (T).domain := graphInput_mem_domain ℓ k hℓ (S f)
  have he : T ⟨R f, hu⟩ = D (S f) := closedFactor_onGraph ℓ k hℓ (S f)
  have hd : T ⟨R f, hu⟩ ∈ (T).adjoint.domain :=
    he.symm ▸ weakSolution_derivative_mem_adjointDomain ℓ k hℓ f
  refine ⟨hu, hd, ?_⟩
  calc
    _ = (T).adjoint ⟨D (S f), weakSolution_derivative_mem_adjointDomain ℓ k hℓ f⟩ :=
      congrArg (T).adjoint (Subtype.ext he)
    _ = _ := weakSolution_adjoint_derivative ℓ k hℓ f

end ArithCoh.Jorgenson.Degeneration.Spin
