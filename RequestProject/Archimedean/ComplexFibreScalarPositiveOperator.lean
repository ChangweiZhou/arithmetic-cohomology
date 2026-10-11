module

public import RequestProject.Archimedean.ComplexFibreScalarAdjointComparison

/-!
# The actual positive scalar dbar-adjoint composition and literal energy

The scalar positive operator is constructed from the literal graphs of the
independently closed scalar dbar and its actual Hilbert adjoint. Its full graph
and both domain conditions correspond to those of the original integrated
operator composition. Positivity is the adjoint identity, and on smooth
inputs its differential energy is the independently specified scalar chart
integral. Membership in the second operator domain is retained explicitly.

This is dbar* dbar for the arbitrary geometric area measure mu[P,A]. No
canonical Faltings probability measure, normalization factor for Delta_F, or
pointwise scalar Laplacian formula is claimed.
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
local instance complexFibreScalarPositiveOperatorPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance complexFibreScalarPositiveOperatorPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance complexFibreScalarPositiveOperatorPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
local notation "F" => ComplexFibreScalarFormL2 C σ hSmooth P
local notation "T" => complexFibreScalarClosedDbar C σ hSmooth P A
local notation "Tstar" => complexFibreScalarDbarAdjoint C σ hSmooth P A
local notation "Tunit" => complexFibreIntegratedDbarOperator C σ hSmooth O P A
  (complexFibreCanonicalUnitMetric C σ hSmooth)
local notation "U" => LinearIsometryEquiv.symm (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A)
local notation "V" => complexFibreScalarUnitFormL2Equiv C σ hSmooth P

/-- Actual scalar dbar* dbar, defined from its two literal operator graphs. -/
def complexFibreScalarPositiveDbar : E →ₗ.[ℂ] E :=
  linearPMapActualComposition T Tstar

local notation "Lscalar" => complexFibreScalarPositiveDbar C σ hSmooth P A

theorem complexFibreScalarPositiveDbar_graph :
    (Lscalar).graph = linearPMapCompositionGraph T Tstar :=
  linearPMapActualComposition_graph T Tstar

/-- Both genuine unbounded domain conditions, with no full-domain claim. -/
theorem complexFibreScalarPositiveDbar_domain (u : E) :
    u ∈ (Lscalar).domain ↔
      ∃ hu : u ∈ (T).domain, T ⟨u, hu⟩ ∈ (Tstar).domain :=
  linearPMapActualComposition_domain T Tstar u

/-- Equality of the actual positive-composition graphs under the unit map. -/
theorem complexFibreScalarPositiveDbar_graph_unit_iff (u w : E) :
    (u, w) ∈ (Lscalar).graph ↔
      (U u, U w) ∈ (linearPMapActualComposition Tunit (Tunit).adjoint).graph := by
  rw [complexFibreScalarPositiveDbar_graph, linearPMapActualComposition_graph]
  exact linearPMapCompositionGraph_unitary_iff T Tstar Tunit (Tunit).adjoint
    (U).toLinearEquiv (V).toLinearEquiv (U).toLinearEquiv
    (complexFibreScalarClosedDbar_graph_unit_iff C σ hSmooth P A)
    (complexFibreScalarDbarAdjoint_graph_unit_iff C σ hSmooth P A) u w

theorem complexFibreScalarPositiveDbar_domain_unit_iff (u : E) :
    u ∈ (Lscalar).domain ↔
      U u ∈ (linearPMapActualComposition Tunit (Tunit).adjoint).domain := by
  rw [LinearPMap.mem_domain_iff, LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨U w, (complexFibreScalarPositiveDbar_graph_unit_iff C σ hSmooth P A u w).mp hw⟩
  · rintro ⟨w', hw'⟩
    obtain ⟨w, rfl⟩ := (U).surjective w'
    exact ⟨w, (complexFibreScalarPositiveDbar_graph_unit_iff C σ hSmooth P A u w).mpr hw'⟩

theorem complexFibreScalarPositiveDbar_apply_unit (u : (Lscalar).domain) :
    U (Lscalar u) =
      linearPMapActualComposition Tunit (Tunit).adjoint
        ⟨U u.val, (complexFibreScalarPositiveDbar_domain_unit_iff C σ hSmooth P A u.val).mp u.property⟩ := by
  apply (linearPMapActualComposition Tunit (Tunit).adjoint).mem_graph_snd_inj
    ((complexFibreScalarPositiveDbar_graph_unit_iff C σ hSmooth P A u.val (Lscalar u)).mp
      ((Lscalar).mem_graph u))
    ((linearPMapActualComposition Tunit (Tunit).adjoint).mem_graph _)
  rfl

theorem complexFibreScalarPositiveDbar_mem_dbarDomain (u : (Lscalar).domain) :
    (u : E) ∈ (T).domain :=
  ((complexFibreScalarPositiveDbar_domain C σ hSmooth P A u.val).mp u.property).choose

/-- Exact energy identity for every input in the actual positive domain. -/
theorem complexFibreScalarPositiveDbar_energy (u : (Lscalar).domain) :
    ⟪(u : E), Lscalar u⟫_ℂ =
      ⟪T ⟨u.val, complexFibreScalarPositiveDbar_mem_dbarDomain C σ hSmooth P A u⟩,
        T ⟨u.val, complexFibreScalarPositiveDbar_mem_dbarDomain C σ hSmooth P A u⟩⟫_ℂ := by
  have hg := (Lscalar).mem_graph u
  rw [complexFibreScalarPositiveDbar_graph] at hg
  exact linearPMapAdjointCompositionGraph_energy T
    (complexFibreScalarClosedDbar_denseDomain C σ hSmooth P A) hg
    ((T).mem_graph ⟨u.val, complexFibreScalarPositiveDbar_mem_dbarDomain C σ hSmooth P A u⟩)

theorem complexFibreScalarPositiveDbar_energy_real (u : (Lscalar).domain) :
    (⟪(u : E), Lscalar u⟫_ℂ).re =
      ‖T ⟨u.val, complexFibreScalarPositiveDbar_mem_dbarDomain C σ hSmooth P A u⟩‖ ^ 2 := by
  rw [complexFibreScalarPositiveDbar_energy, norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

theorem complexFibreScalarPositiveDbar_nonneg (u : (Lscalar).domain) :
    0 ≤ (⟪(u : E), Lscalar u⟫_ℂ).re := by
  rw [complexFibreScalarPositiveDbar_energy_real]
  exact sq_nonneg _

/-- Literal scalar dbar energy, without a line metric or an area-density
factor in the degree-one integrand. -/
def complexFibreScalarDbarEnergy
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) : ℝ :=
  ∑ i : P.frames, ∫ z : ℂ,
    complexFibrePartitionChartWeight C σ hSmooth O P i z *
      Complex.normSq (complexFibreOriginalScalarFormCoefficient C σ hSmooth
        (complexFibreGlobalScalarDbar C σ hSmooth f) i.val z)

theorem complexFibreIntegratedScalarFormPairing_dbar_self
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreIntegratedScalarFormPairing C σ hSmooth P
        (complexFibreGlobalScalarDbar C σ hSmooth f)
        (complexFibreGlobalScalarDbar C σ hSmooth f) =
      (complexFibreScalarDbarEnergy C σ hSmooth P f : ℂ) := by
  unfold complexFibreIntegratedScalarFormPairing complexFibreScalarDbarEnergy
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : complexFibreSupportedScalarFormPairingDensity C σ hSmooth P
      (complexFibreGlobalScalarDbar C σ hSmooth f)
      (complexFibreGlobalScalarDbar C σ hSmooth f) i =
      fun z => ((complexFibrePartitionChartWeight C σ hSmooth O P i z *
        Complex.normSq (complexFibreOriginalScalarFormCoefficient C σ hSmooth
          (complexFibreGlobalScalarDbar C σ hSmooth f) i.val z) : ℝ) : ℂ) := by
    funext z
    simp only [complexFibreSupportedScalarFormPairingDensity, Complex.ofReal_mul,
      Complex.normSq_eq_conj_mul_self, mul_assoc]
    rfl
  rw [hd]
  exact integral_complex_ofReal

/-- Unconditional smooth differential energy in the actual scalar form
completion, before imposing the second unbounded domain condition. -/
theorem complexFibreSmoothScalarDbar_norm_sq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ‖complexFibreSmoothScalarFormToL2 C σ hSmooth P
        (complexFibreGlobalScalarDbar C σ hSmooth f)‖ ^ 2 =
      complexFibreScalarDbarEnergy C σ hSmooth P f := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), complexFibreSmoothScalarFormToL2_inner,
    complexFibreIntegratedScalarFormPairing_dbar_self]
  rfl

/-- On a smooth input belonging to the literal positive domain, the actual
positive operator pairing is exactly the independently defined chart integral. -/
theorem complexFibreScalarPositiveDbar_smooth_energy
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f ∈ (Lscalar).domain) :
    (⟪complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f,
      Lscalar ⟨complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f, hf⟩⟫_ℂ).re =
      complexFibreScalarDbarEnergy C σ hSmooth P f := by
  have he := complexFibreScalarPositiveDbar_energy_real C σ hSmooth P A
    ⟨complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f, hf⟩
  rw [complexFibreScalarClosedDbar_onSmooth] at he
  exact he.trans (complexFibreSmoothScalarDbar_norm_sq C σ hSmooth P f)

end ArithCoh.Archimedean
