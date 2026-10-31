module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarAdjointPairing
public import RequestProject.Archimedean.ComplexFibreScalarPositiveOperator

/-!
# Every original smooth scalar form is in the genuine Hilbert-adjoint domain

The proved compact-test identity extends through original smooth graph density
to the full closed operator domain. Mathlib's adjoint-domain criterion gives
the original unit-line adjoint pair; the previously proved full graph
comparison then gives the independently defined scalar Hilbert adjoint.

Applying this to the original smooth scalar dbar also puts every original
smooth scalar in the genuine positive composition domain, with the actual
constructed formal adjoint as its value. The area density remains arbitrary.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance smoothScalarAdjointDomainPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance smoothScalarAdjointDomainPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance smoothScalarAdjointDomainPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "Tunit" => complexFibreIntegratedDbarOperator C σ hSmooth O P A H
local notation "Tstar" => complexFibreScalarDbarAdjoint C σ hSmooth P A
local notation "Lscalar" => complexFibreScalarPositiveDbar C σ hSmooth P A
local notation "U" => LinearIsometryEquiv.symm
  (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A)
local notation "J₀" => complexFibreLineL2Embedding C σ hSmooth O P A H
local notation "E₀" => complexFibreLineEnergySectionEquiv C σ hSmooth O P A H

/-- The original smooth scalar form and the actual negative area-normalized
partial derivative form a pair in the independent scalar adjoint graph. -/
theorem complexFibreScalarDbarAdjoint_graph_ofSmooth
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    (complexFibreSmoothScalarFormToL2 C σ hSmooth P form,
      complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
        (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A form)) ∈ (Tstar).graph := by
  let eta := complexFibreSmoothFormToL2 C σ hSmooth O P H
    (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth form)
  let q := complexFibreSmoothScalarFormalAdjoint C σ hSmooth A form
  let qUnit := J₀ ((E₀).symm (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth q))
  have hpair (v : (Tunit).domain) :
      ⟪qUnit, (v : ComplexFibreLineL2 C σ hSmooth O P A H)⟫_ℂ = ⟪eta, Tunit v⟫_ℂ := by
    have h := complexFibreSmoothScalarForm_inner_graphDerivative C σ hSmooth P A form
      (complexFibreIntegratedDbarDomainGraphLift C σ hSmooth O P A H v)
    change ⟪Tunit v, eta⟫_ℂ = ⟪(v : ComplexFibreLineL2 C σ hSmooth O P A H), qUnit⟫_ℂ at h
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h.symm
  have hmem : eta ∈ (Tunit).adjoint.domain :=
    LinearPMap.mem_adjoint_domain_of_exists («T» := Tunit) eta ⟨qUnit, hpair⟩
  have happ : (Tunit).adjoint ⟨eta, hmem⟩ = qUnit :=
    LinearPMap.adjoint_apply_eq («T» := Tunit)
      (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth O P A H) _ hpair
  have hgraph : (eta, qUnit) ∈ (Tunit).adjoint.graph := by
    have h := (Tunit).adjoint.mem_graph ⟨eta, hmem⟩
    rw [happ] at h
    exact h
  apply (complexFibreScalarDbarAdjoint_graph_unit_iff C σ hSmooth P A _ _).mpr
  rw [complexFibreScalarUnitFormL2Equiv_ofSmooth]
  have hq : U (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A q) = qUnit := by
    apply (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (complexFibreUnitLineScalarAreaL2Equiv_scalar C σ hSmooth P A q).symm
  change (eta, U (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A q)) ∈ (Tunit).adjoint.graph
  rw [hq]
  exact hgraph

/-- No second-domain premise is supplied: membership follows from the
actual geometric integration-by-parts proof. -/
theorem complexFibreSmoothScalarFormToL2_mem_adjointDomain
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreSmoothScalarFormToL2 C σ hSmooth P form ∈ (Tstar).domain :=
  LinearPMap.mem_domain_of_mem_graph
    (complexFibreScalarDbarAdjoint_graph_ofSmooth C σ hSmooth P A form)

/-- The independent Hilbert adjoint acts by the actual constructed smooth
scalar, retaining the original area and Wirtinger normalization. -/
theorem complexFibreScalarDbarAdjoint_onSmooth
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    Tstar ⟨complexFibreSmoothScalarFormToL2 C σ hSmooth P form,
      complexFibreSmoothScalarFormToL2_mem_adjointDomain C σ hSmooth P A form⟩ =
      complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
        (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A form) := by
  apply (Tstar).mem_graph_snd_inj ((Tstar).mem_graph _)
    (complexFibreScalarDbarAdjoint_graph_ofSmooth C σ hSmooth P A form)
  rfl

/-- Both actual graph conditions hold for every original smooth scalar;
the middle witness is its original coherent smooth scalar dbar. -/
theorem complexFibreScalarPositiveDbar_graph_ofSmooth
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f,
      complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
        (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A
          (complexFibreGlobalScalarDbar C σ hSmooth f))) ∈ (Lscalar).graph := by
  rw [complexFibreScalarPositiveDbar_graph]
  refine ⟨complexFibreSmoothScalarFormToL2 C σ hSmooth P
    (complexFibreGlobalScalarDbar C σ hSmooth f), ?_, ?_⟩
  · rw [complexFibreScalarClosedDbar_graph]
    exact complexFibreScalarDbarProductGraph_smooth C σ hSmooth P A f
  · exact complexFibreScalarDbarAdjoint_graph_ofSmooth C σ hSmooth P A
      (complexFibreGlobalScalarDbar C σ hSmooth f)

/-- Every genuine original smooth scalar belongs to the actual T* T domain. -/
theorem complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f ∈ (Lscalar).domain :=
  LinearPMap.mem_domain_of_mem_graph
    (complexFibreScalarPositiveDbar_graph_ofSmooth C σ hSmooth P A f)

/-- Literal smooth action of the independently defined positive operator. -/
theorem complexFibreScalarPositiveDbar_onSmooth
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    Lscalar ⟨complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f,
      complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A f⟩ =
      complexFibreSmoothScalarToAreaL2 C σ hSmooth P A
        (complexFibreSmoothScalarFormalAdjoint C σ hSmooth A
          (complexFibreGlobalScalarDbar C σ hSmooth f)) := by
  apply (Lscalar).mem_graph_snd_inj ((Lscalar).mem_graph _)
    (complexFibreScalarPositiveDbar_graph_ofSmooth C σ hSmooth P A f)
  rfl

end ArithCoh.Archimedean
