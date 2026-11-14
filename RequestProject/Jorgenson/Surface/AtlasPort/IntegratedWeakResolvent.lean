module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedGlobalGraph
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The actual degree-zero weak Dolbeault resolvent

For the closure of the literal smooth global differential graph, let `J` be
its injective inclusion into the genuine integrated degree-zero Hilbert space.
The adjoint `J† f` is the unique graph element solving the weak equation, and
`J ∘ J†` is its degree-zero input. Its compactness, self-adjointness, positivity
and injectivity follow from the already proved properties of this actual graph.

This constructs the weak `(I + dbar* dbar)` resolvent. It does not assert smooth
regularity or finite dimension of the degree-one cokernel.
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

/-- The graph pairing is literally the input pairing plus the differential pairing. -/
theorem complexFibreIntegratedWeakGraph_inner (u v : G) :
    ⟪u, v⟫_ℂ = ⟪J u, J v⟫_ℂ + ⟪D u, D v⟫_ℂ := rfl

/-- The Riesz weak solution in the actual completed differential graph. -/
def complexFibreIntegratedWeakSolution : E →L[ℂ] G := (J).adjoint

/-- The weak resolvent on the genuine degree-zero integrated Hilbert space. -/
def complexFibreIntegratedWeakResolvent : E →L[ℂ] E :=
  (J).comp (complexFibreIntegratedWeakSolution 𝔛 P A H)

/-- The literal weak equation, tested against every element of the genuine graph. -/
def ComplexFibreIntegratedWeakEquation (f : E) (u : G) : Prop :=
  ∀ v : G, ⟪J u, J v⟫_ℂ + ⟪D u, D v⟫_ℂ = ⟪f, J v⟫_ℂ

theorem complexFibreIntegratedWeakSolution_variational (f : E) :
    ComplexFibreIntegratedWeakEquation 𝔛 P A H f
      (complexFibreIntegratedWeakSolution 𝔛 P A H f) := by
  intro v
  rw [← complexFibreIntegratedWeakGraph_inner]
  exact (J).adjoint_inner_left v f

theorem complexFibreIntegratedWeakSolution_unique (f : E) (u : G)
    (hu : ComplexFibreIntegratedWeakEquation 𝔛 P A H f u) :
    u = complexFibreIntegratedWeakSolution 𝔛 P A H f := by
  apply ext_inner_right ℂ
  intro v
  rw [complexFibreIntegratedWeakGraph_inner,
    complexFibreIntegratedWeakGraph_inner]
  exact (hu v).trans
    ((complexFibreIntegratedWeakSolution_variational 𝔛 P A H f) v).symm

theorem complexFibreIntegratedWeakEquation_iff (f : E) (u : G) :
    ComplexFibreIntegratedWeakEquation 𝔛 P A H f u ↔
      u = complexFibreIntegratedWeakSolution 𝔛 P A H f := by
  constructor
  · exact complexFibreIntegratedWeakSolution_unique 𝔛 P A H f u
  · rintro rfl
    exact complexFibreIntegratedWeakSolution_variational 𝔛 P A H f

theorem complexFibreIntegratedWeakEquation_existsUnique (f : E) :
    ∃! u : G, ComplexFibreIntegratedWeakEquation 𝔛 P A H f u :=
  ⟨complexFibreIntegratedWeakSolution 𝔛 P A H f,
    complexFibreIntegratedWeakSolution_variational 𝔛 P A H f,
    fun u hu => complexFibreIntegratedWeakSolution_unique 𝔛 P A H f u hu⟩

/-- Smooth test sections give the original smooth global differential on the test side. -/
theorem complexFibreIntegratedWeakSolution_variational_smooth (f : E)
    (v : ComplexFibreLineEnergySection 𝔛 P A H) :
    ⟪complexFibreIntegratedWeakResolvent 𝔛 P A H f,
        complexFibreLineL2Embedding 𝔛 P A H v⟫_ℂ +
      ⟪D (complexFibreIntegratedWeakSolution 𝔛 P A H f),
        complexFibreLineL2SmoothDbar 𝔛 P H A v⟫_ℂ =
      ⟪f, complexFibreLineL2Embedding 𝔛 P A H v⟫_ℂ :=
  complexFibreIntegratedWeakSolution_variational 𝔛 P A H f
    (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H v)

theorem complexFibreIntegratedWeakResolvent_isCompactOperator :
    IsCompactOperator (complexFibreIntegratedWeakResolvent 𝔛 P A H) :=
  (complexFibreIntegratedGlobalGraphInput_isCompactOperator 𝔛 P A H).comp_clm
    (complexFibreIntegratedWeakSolution 𝔛 P A H)

theorem complexFibreIntegratedWeakResolvent_isSelfAdjoint :
    IsSelfAdjoint (complexFibreIntegratedWeakResolvent 𝔛 P A H) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
  simp only [complexFibreIntegratedWeakResolvent, complexFibreIntegratedWeakSolution,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

theorem complexFibreIntegratedWeakResolvent_isPositive :
    (complexFibreIntegratedWeakResolvent 𝔛 P A H).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint J

/-- The quadratic form is exactly the squared norm of the graph-valued weak solution. -/
theorem complexFibreIntegratedWeakResolvent_inner (f : E) :
    ⟪f, complexFibreIntegratedWeakResolvent 𝔛 P A H f⟫_ℂ =
      ⟪complexFibreIntegratedWeakSolution 𝔛 P A H f,
        complexFibreIntegratedWeakSolution 𝔛 P A H f⟫_ℂ :=
  ((J).adjoint_inner_left ((J).adjoint f) f).symm

theorem complexFibreIntegratedWeakResolvent_energy (f : E) :
    (⟪f, complexFibreIntegratedWeakResolvent 𝔛 P A H f⟫_ℂ).re =
      ‖complexFibreIntegratedWeakResolvent 𝔛 P A H f‖ ^ 2 +
      ‖D (complexFibreIntegratedWeakSolution 𝔛 P A H f)‖ ^ 2 := by
  rw [complexFibreIntegratedWeakResolvent_inner]
  calc
    _ = ‖complexFibreIntegratedWeakSolution 𝔛 P A H f‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    _ = _ := complexFibreIntegratedGlobalGraph_norm_sq 𝔛 P A H
      (complexFibreIntegratedWeakSolution 𝔛 P A H f)

/-- Density of the actual graph input implies injectivity of its Riesz solution map. -/
theorem complexFibreIntegratedWeakSolution_injective :
    Function.Injective (complexFibreIntegratedWeakSolution 𝔛 P A H) := by
  intro f g hfg
  apply ext_inner_right ℂ
  have heq : (fun v : E => ⟪f, v⟫_ℂ) = fun v : E => ⟪g, v⟫_ℂ := by
    apply (complexFibreIntegratedGlobalGraphInput_denseRange 𝔛 P A H).equalizer
      (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    funext v
    change ⟪f, J v⟫_ℂ = ⟪g, J v⟫_ℂ
    rw [← (J).adjoint_inner_left, ← (J).adjoint_inner_left]
    exact congrArg (fun u : G => ⟪u, v⟫_ℂ) hfg
  exact congrFun heq

theorem complexFibreIntegratedWeakResolvent_injective :
    Function.Injective (complexFibreIntegratedWeakResolvent 𝔛 P A H) :=
  (complexFibreIntegratedGlobalGraphInput_injective 𝔛 P A H).comp
    (complexFibreIntegratedWeakSolution_injective 𝔛 P A H)

theorem complexFibreIntegratedWeakGraph_input_norm_le (u : G) : ‖J u‖ ≤ ‖u‖ := by
  have hs := complexFibreIntegratedGlobalGraph_norm_sq 𝔛 P A H u
  nlinarith [norm_nonneg u, norm_nonneg (J u), sq_nonneg ‖D u‖]

theorem complexFibreIntegratedWeakGraph_derivative_norm_le (u : G) : ‖D u‖ ≤ ‖u‖ := by
  have hs := complexFibreIntegratedGlobalGraph_norm_sq 𝔛 P A H u
  nlinarith [norm_nonneg u, norm_nonneg (D u), sq_nonneg ‖J u‖]

set_option synthInstance.maxHeartbeats 100000 in
theorem complexFibreIntegratedWeakGraph_input_opNorm_le : ‖J‖ ≤ 1 := by
  apply (J).opNorm_le_bound zero_le_one
  intro u
  simpa only [one_mul] using complexFibreIntegratedWeakGraph_input_norm_le 𝔛 P A H u

set_option synthInstance.maxHeartbeats 100000 in
theorem complexFibreIntegratedWeakSolution_opNorm_le :
    ‖complexFibreIntegratedWeakSolution 𝔛 P A H‖ ≤ 1 := by
  change ‖(J).adjoint‖ ≤ 1
  rw [LinearIsometryEquiv.norm_map]
  exact complexFibreIntegratedWeakGraph_input_opNorm_le 𝔛 P A H

theorem complexFibreIntegratedWeakSolution_norm_le (f : E) :
    ‖complexFibreIntegratedWeakSolution 𝔛 P A H f‖ ≤ ‖f‖ := by
  calc
    _ ≤ ‖complexFibreIntegratedWeakSolution 𝔛 P A H‖ * ‖f‖ :=
      (complexFibreIntegratedWeakSolution 𝔛 P A H).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right
      (complexFibreIntegratedWeakSolution_opNorm_le 𝔛 P A H) (norm_nonneg f)
    _ = ‖f‖ := one_mul _

theorem complexFibreIntegratedWeakResolvent_norm_le (f : E) :
    ‖complexFibreIntegratedWeakResolvent 𝔛 P A H f‖ ≤ ‖f‖ :=
  (complexFibreIntegratedWeakGraph_input_norm_le 𝔛 P A H
    (complexFibreIntegratedWeakSolution 𝔛 P A H f)).trans
      (complexFibreIntegratedWeakSolution_norm_le 𝔛 P A H f)

theorem complexFibreIntegratedWeakResolvent_opNorm_le :
    ‖complexFibreIntegratedWeakResolvent 𝔛 P A H‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using complexFibreIntegratedWeakResolvent_norm_le 𝔛 P A H f

theorem complexFibreIntegratedWeakSolution_derivative_norm_le (f : E) :
    ‖D (complexFibreIntegratedWeakSolution 𝔛 P A H f)‖ ≤ ‖f‖ :=
  (complexFibreIntegratedWeakGraph_derivative_norm_le 𝔛 P A H
    (complexFibreIntegratedWeakSolution 𝔛 P A H f)).trans
      (complexFibreIntegratedWeakSolution_norm_le 𝔛 P A H f)

end ArithCoh.Archimedean.AtlasPort