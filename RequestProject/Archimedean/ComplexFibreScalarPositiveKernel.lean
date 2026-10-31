module

public import RequestProject.Archimedean.ComplexFibreScalarPositiveKernelCarrier
public import RequestProject.Archimedean.ComplexFibreScalarHolomorphicConstants
public import RequestProject.Archimedean.ComplexFibreIntegratedDbarSmoothRegularity

/-!
# The kernel of the actual scalar positive operator consists of constants

Zero differential in the independently closed scalar graph transfers to the
original integrated unit-line graph. Its proved weak-to-smooth regularity and
the genuine unit-frame reconstruction yield an original global smooth scalar.
The actual scalar differential vanishes by single-valuedness of the graph.
The preceding holomorphic theorem then gives local constancy, and gives global
constancy under an explicit preconnectedness premise on the original points.

For the literal positive composition, its adjoint energy proves that its
zero graph equals the zero graph of the closed scalar dbar. Thus constants
belong to both genuine unbounded domains, and the actual positive kernel is
exactly the range of the literal constant-function map into scalar area L2.
The original curve, embedding, smoothness hypothesis, partition and arbitrary
area density remain unchanged. No canonical probability normalization or
Faltings Laplacian scale is asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarPositiveKernelPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance scalarPositiveKernelPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance scalarPositiveKernelPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
local notation "T" => complexFibreScalarClosedDbar C σ hSmooth P A
local notation "Tstar" => complexFibreScalarDbarAdjoint C σ hSmooth P A
local notation "Lscalar" => complexFibreScalarPositiveDbar C σ hSmooth P A
local notation "ScalarEmbedding" => complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
local notation "FormEmbedding" => complexFibreSmoothScalarFormToL2 C σ hSmooth P
local notation "UnitEquiv" => complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A
local notation "OpenEquiv" => complexFibreScalarOpenUnitCoreEquiv C σ hSmooth
local notation "EnergyEquiv" => complexFibreLineEnergySectionEquiv C σ hSmooth O P A H
local notation "Embedding" => complexFibreLineL2Embedding C σ hSmooth O P A H
local notation "Graph" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H

/-- The proved original line regularity, followed by the actual canonical
unit-frame inverse, gives a genuine smooth scalar representative of every
zero-differential scalar graph element. No regularity premise is introduced. -/
theorem complexFibreScalarClosedDbar_zero_exists_smooth
    (u : E) (hu : (u, 0) ∈ (T).graph) :
    ∃ f : complexFibreSmoothScalarSubmodule C σ hSmooth,
      ScalarEmbedding f = u ∧ complexFibreGlobalScalarDbar C σ hSmooth f = 0 := by
  have hunit := (complexFibreScalarClosedDbar_graph_unit_iff
    C σ hSmooth P A u 0).mp hu
  rw [map_zero, complexFibreIntegratedDbarOperator_graph] at hunit
  let g : Graph := ⟨WithLp.toLp 2 ((UnitEquiv).symm u, 0), hunit⟩
  obtain ⟨s, hs⟩ := complexFibreIntegratedGlobalGraph_exists_smooth_input
    C σ hSmooth O P A H g 0 (by simp only [map_zero]; rfl)
  change Embedding ((EnergyEquiv).symm s) = (UnitEquiv).symm u at hs
  let f := (OpenEquiv).symm s
  have hsf : OpenEquiv f = s := (OpenEquiv).apply_symm_apply s
  have hinput : ScalarEmbedding f = u := by
    rw [← complexFibreUnitLineScalarAreaL2Equiv_scalar C σ hSmooth P A f,
      hsf, hs, LinearIsometryEquiv.apply_symm_apply]
  have hsmooth := complexFibreScalarDbarProductGraph_smooth C σ hSmooth P A f
  rw [← complexFibreScalarClosedDbar_graph, hinput] at hsmooth
  have hzero : FormEmbedding (complexFibreGlobalScalarDbar C σ hSmooth f) = 0 :=
    (T).mem_graph_snd_inj hsmooth hu rfl
  refine ⟨f, hinput, ?_⟩
  apply complexFibreSmoothScalarFormToL2_injective C σ hSmooth P
  simpa only [map_zero] using hzero

/-- The compact, possibly disconnected, curve has locally constant smooth
representatives for its entire actual closed scalar kernel. -/
theorem complexFibreScalarClosedDbar_zero_exists_locallyConstant
    (u : E) (hu : (u, 0) ∈ (T).graph) :
    ∃ f : complexFibreSmoothScalarSubmodule C σ hSmooth,
      ScalarEmbedding f = u ∧ IsLocallyConstant f.val := by
  obtain ⟨f, hf, hdf⟩ := complexFibreScalarClosedDbar_zero_exists_smooth
    C σ hSmooth P A u hu
  exact ⟨f, hf,
    complexFibreSmoothScalar_isLocallyConstant_of_dbar_zero C σ hSmooth f hdf⟩

/-- The literal adjoint energy identifies the actual positive zero graph
with the actual scalar dbar zero graph, including both domain conditions. -/
theorem complexFibreScalarPositiveDbar_graph_zero_iff_dbar
    (u : E) : (u, 0) ∈ (Lscalar).graph ↔ (u, 0) ∈ (T).graph := by
  rw [complexFibreScalarPositiveDbar_graph]
  constructor
  · rintro ⟨v, huv, hv0⟩
    have he := linearPMapAdjointCompositionGraph_energy T
      (complexFibreScalarClosedDbar_denseDomain C σ hSmooth P A)
      (show (u, 0) ∈ linearPMapCompositionGraph T (T).adjoint from ⟨v, huv, hv0⟩) huv
    have hv : v = 0 := by
      simpa only [inner_zero_right, inner_self_eq_zero] using he.symm
    simpa only [hv] using huv
  · intro hu
    exact ⟨0, hu, (Tstar).graph.zero_mem⟩

/-- The literal scalar area-L2 class of a constant function, complex-linearly
in that constant; this map uses the original global Borel area measure. -/
def complexFibreScalarAreaL2Constants : ℂ →ₗ[ℂ] E where
  toFun c := ScalarEmbedding (complexFibreSmoothScalarConstant C σ hSmooth c)
  map_add' a b := by
    rw [← map_add]
    rfl
  map_smul' a b := by
    rw [← map_smul]
    rfl

/-- The constant map really is the a.e. class of the literal constant function. -/
theorem complexFibreScalarAreaL2Constants_ae (c : ℂ) :
    complexFibreScalarAreaL2Constants C σ hSmooth P A c =ᵐ[
      complexFibreGlobalAreaMeasure C σ hSmooth O P A] (fun _ => c) :=
  complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A
    (complexFibreSmoothScalarConstant C σ hSmooth c)

/-- Constants are in the actual zero graph of the closed scalar differential. -/
theorem complexFibreScalarAreaL2Constants_mem_dbar_graph (c : ℂ) :
    (complexFibreScalarAreaL2Constants C σ hSmooth P A c, 0) ∈ (T).graph := by
  have h := complexFibreScalarDbarProductGraph_smooth C σ hSmooth P A
    (complexFibreSmoothScalarConstant C σ hSmooth c)
  rw [← complexFibreScalarClosedDbar_graph,
    complexFibreSmoothScalarConstant_dbar, map_zero] at h
  exact h

/-- Exact kernel characterization of the independently closed scalar dbar,
with connectedness explicit on the original complex-rational-point carrier. -/
theorem complexFibreScalarClosedDbar_graph_zero_iff_constant
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) (u : E) :
    (u, 0) ∈ (T).graph ↔
      ∃ c : ℂ, u = complexFibreScalarAreaL2Constants C σ hSmooth P A c := by
  constructor
  · intro hu
    obtain ⟨f, hf, hdf⟩ := complexFibreScalarClosedDbar_zero_exists_smooth
      C σ hSmooth P A u hu
    obtain ⟨c, hc⟩ := (complexFibreSmoothScalar_dbar_zero_iff_constant
      C σ hSmooth hConnected f).mp hdf
    refine ⟨c, ?_⟩
    rw [← hf, hc]
    rfl
  · rintro ⟨c, rfl⟩
    exact complexFibreScalarAreaL2Constants_mem_dbar_graph C σ hSmooth P A c

/-- The actual scalar positive operator has precisely the constant functions
as its zero graph. The forward implication uses proved smooth regularity and
holomorphicity; the reverse implication establishes both operator domains. -/
theorem complexFibreScalarPositiveDbar_graph_zero_iff_constant
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) (u : E) :
    (u, 0) ∈ (Lscalar).graph ↔
      ∃ c : ℂ, u = complexFibreScalarAreaL2Constants C σ hSmooth P A c :=
  (complexFibreScalarPositiveDbar_graph_zero_iff_dbar C σ hSmooth P A u).trans
    (complexFibreScalarClosedDbar_graph_zero_iff_constant C σ hSmooth P A hConnected u)

/-- The same characterization for the literal partial-map application on
its genuine positive domain. -/
theorem complexFibreScalarPositiveDbar_eq_zero_iff_constant
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (u : (Lscalar).domain) :
    Lscalar u = 0 ↔
      ∃ c : ℂ, (u : E) = complexFibreScalarAreaL2Constants C σ hSmooth P A c := by
  constructor
  · intro hu
    apply (complexFibreScalarPositiveDbar_graph_zero_iff_constant
      C σ hSmooth P A hConnected u.val).mp
    simpa only [hu] using (Lscalar).mem_graph u
  · intro hu
    have hg := (complexFibreScalarPositiveDbar_graph_zero_iff_constant
      C σ hSmooth P A hConnected u.val).mpr hu
    exact (Lscalar).mem_graph_snd_inj ((Lscalar).mem_graph u) hg rfl

/-- Equality of the actual positive kernel with the range of the literal
constant-function map, rather than an abstract one-dimensional surrogate. -/
theorem complexFibreScalarPositiveKernel_eq_constants
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) :
    complexFibreScalarPositiveKernel C σ hSmooth P A =
      LinearMap.range (complexFibreScalarAreaL2Constants C σ hSmooth P A) := by
  ext u
  change (u, 0) ∈ (Lscalar).graph ↔
    ∃ c, complexFibreScalarAreaL2Constants C σ hSmooth P A c = u
  rw [complexFibreScalarPositiveDbar_graph_zero_iff_constant
    C σ hSmooth P A hConnected]
  exact exists_congr fun c => eq_comm

end ArithCoh.Archimedean
