module

public import RequestProject.Archimedean.CompactSelfAdjointReducedInverse
public import RequestProject.Archimedean.ComplexFibreScalarPositiveKernelCarrier
public import RequestProject.Archimedean.ComplexFibreScalarResolventUniqueness

/-!
# The genuine unshifted scalar inverse on the actual kernel complement

The kernel is defined from the graph of the independently constructed scalar
positive operator. Its equality with ker(1 - R) is proved using the actual
shifted resolvent equation and uniqueness. Compact self-adjoint closed-range
theory constructs a bounded inverse on its orthogonal complement, and the
resolvent graph equation proves its actual unbounded-domain membership/action.
No connectedness, kernel-equals-constants, or canonical measure is assumed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set InnerProductSpace
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance complexFibreScalarReducedInversePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance complexFibreScalarReducedInversePointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance complexFibreScalarReducedInversePointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
local notation "L" => complexFibreScalarPositiveDbar C σ hSmooth P A
local notation "R" => complexFibreScalarWeakResolvent C σ hSmooth P A

/-- The genuine unbounded kernel is exactly the fixed-point kernel of the
constructed resolvent. Both implications use actual graph/domain facts. -/
theorem complexFibreScalarPositiveKernel_eq_resolventKernel :
    complexFibreScalarPositiveKernel C σ hSmooth P A =
      LinearMap.ker (1 - R : E →L[ℂ] E).toLinearMap := by
  ext f
  rw [complexFibreScalarPositiveKernel_mem, LinearMap.mem_ker]
  change (f, 0) ∈ (L).graph ↔ f - R f = 0
  constructor
  · intro hf
    let u : (L).domain := ⟨f, LinearPMap.mem_domain_of_mem_graph hf⟩
    have hu : L u = 0 := (L).mem_graph_snd_inj ((L).mem_graph u) hf rfl
    have he := complexFibreScalarWeakResolvent_shiftedEquation_unique C σ hSmooth P A f u
      (by rw [hu, add_zero])
    exact sub_eq_zero.mpr he
  · intro hf
    have he : R f = f := (sub_eq_zero.mp hf).symm
    simpa only [he, sub_self] using
      complexFibreScalarWeakResolvent_mem_positiveGraph C σ hSmooth P A f

theorem complexFibreScalarPositiveKernel_isClosed :
    IsClosed (complexFibreScalarPositiveKernel C σ hSmooth P A : Set E) := by
  rw [complexFibreScalarPositiveKernel_eq_resolventKernel]
  exact (1 - R : E →L[ℂ] E).isClosed_ker

/-- The source and target are the orthogonal complement of the actual graph-defined kernel. -/
def complexFibreScalarPositiveKernelComplement : Submodule ℂ E :=
  (complexFibreScalarPositiveKernel C σ hSmooth P A)ᗮ

theorem complexFibreScalarPositiveKernelComplement_eq :
    complexFibreScalarPositiveKernelComplement C σ hSmooth P A =
      compactResolventComplement R := by
  unfold complexFibreScalarPositiveKernelComplement compactResolventComplement
  rw [complexFibreScalarPositiveKernel_eq_resolventKernel]

/-- The comparison is the identity on actual scalar vectors. -/
def complexFibreScalarReducedComplementEquiv :
    complexFibreScalarPositiveKernelComplement C σ hSmooth P A ≃ₗᵢ[ℂ]
      compactResolventComplement R :=
  LinearIsometryEquiv.ofEq _ _ (complexFibreScalarPositiveKernelComplement_eq C σ hSmooth P A)

local notation "Nperp" => complexFibreScalarPositiveKernelComplement C σ hSmooth P A
local notation "e" => complexFibreScalarReducedComplementEquiv C σ hSmooth P A

/-- The actual bounded reduced unshifted inverse, defined on the complete
orthogonal complement of the genuine positive-operator kernel. -/
def complexFibreScalarReducedInverse : Nperp →L[ℂ] Nperp :=
  (e).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((compactSelfAdjointReducedInverse R
      (complexFibreScalarWeakResolvent_isCompactOperator C σ hSmooth P A)
      (complexFibreScalarWeakResolvent_isSelfAdjoint C σ hSmooth P A)).comp
        (e).toContinuousLinearEquiv.toContinuousLinearMap)

local notation "G" => complexFibreScalarReducedInverse C σ hSmooth P A

/-- Literal equality in the original full scalar Hilbert space. -/
theorem complexFibreScalarReducedInverse_resolvent (f : Nperp) :
    (G f : E) = R ((G f : E) + (f : E)) :=
  compactSelfAdjointReducedInverse_resolvent R
    (complexFibreScalarWeakResolvent_isCompactOperator C σ hSmooth P A)
    (complexFibreScalarWeakResolvent_isSelfAdjoint C σ hSmooth P A) (e f)

/-- The reduced solution lies in the actual independently constructed
positive graph and has precisely the unshifted forcing as its output. -/
theorem complexFibreScalarReducedInverse_mem_positiveGraph (f : Nperp) :
    ((G f : E), (f : E)) ∈ (L).graph := by
  have h := complexFibreScalarWeakResolvent_mem_positiveGraph C σ hSmooth P A
    ((G f : E) + (f : E))
  simpa only [← complexFibreScalarReducedInverse_resolvent C σ hSmooth P A f,
    add_sub_cancel_left] using h

theorem complexFibreScalarReducedInverse_mem_positiveDomain (f : Nperp) :
    (G f : E) ∈ (L).domain :=
  LinearPMap.mem_domain_of_mem_graph
    (complexFibreScalarReducedInverse_mem_positiveGraph C σ hSmooth P A f)

/-- Genuine unbounded-operator action, rather than a formal conjugate formula. -/
theorem complexFibreScalarReducedInverse_positive_apply (f : Nperp) :
    L ⟨(G f : E), complexFibreScalarReducedInverse_mem_positiveDomain C σ hSmooth P A f⟩ =
      (f : E) :=
  (L).mem_graph_snd_inj ((L).mem_graph _)
    (complexFibreScalarReducedInverse_mem_positiveGraph C σ hSmooth P A f) rfl

/-- Uniqueness holds in the actual kernel complement, with actual graph membership. -/
theorem complexFibreScalarReducedInverse_unique (f u : Nperp)
    (hu : ((u : E), (f : E)) ∈ (L).graph) : u = G f := by
  let ud : (L).domain := ⟨u.val, LinearPMap.mem_domain_of_mem_graph hu⟩
  have hLu : L ud = (f : E) := (L).mem_graph_snd_inj ((L).mem_graph ud) hu rfl
  have he : (u : E) = R ((u : E) + (f : E)) :=
    complexFibreScalarWeakResolvent_shiftedEquation_unique C σ hSmooth P A
      ((u : E) + (f : E)) ud (by rw [hLu])
  have hg := compactSelfAdjointReducedInverse_unique R
    (complexFibreScalarWeakResolvent_isCompactOperator C σ hSmooth P A)
    (complexFibreScalarWeakResolvent_isSelfAdjoint C σ hSmooth P A) (e f) (e u) he
  calc
    u = (e).symm (e u) := ((e).symm_apply_apply u).symm
    _ = (e).symm ((compactSelfAdjointReducedInverse R
      (complexFibreScalarWeakResolvent_isCompactOperator C σ hSmooth P A)
      (complexFibreScalarWeakResolvent_isSelfAdjoint C σ hSmooth P A)) (e f)) :=
        congrArg (e).symm hg
    _ = G f := rfl

/-- A bounded genuine inverse on every forcing in the actual orthogonal
complement; kernel dimension and identification with constants remain separate. -/
theorem complexFibreScalarReducedInverse_existsUnique (f : Nperp) :
    ∃! u : Nperp, ((u : E), (f : E)) ∈ (L).graph := by
  refine ⟨G f, complexFibreScalarReducedInverse_mem_positiveGraph C σ hSmooth P A f, ?_⟩
  intro u hu
  exact complexFibreScalarReducedInverse_unique C σ hSmooth P A f u hu

end ArithCoh.Archimedean
