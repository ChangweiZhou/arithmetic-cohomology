module

public import RequestProject.Archimedean.ComplexFibreScalarPositiveOperator
public import RequestProject.Archimedean.ComplexFibreIntegratedResolventComparison

/-!
# A genuine shifted resolvent for the independently constructed scalar operator

The established compact unit-line resolvent is moved through the proved full
scalar L2 isometry. Its image is then proved to lie in the actual independently
constructed scalar dbar-adjoint composition graph, and to solve its shifted
equation. This is a bounded inverse construction for I + dbar* dbar; no zero-mode
normalization, canonical probability area, or Green singularity is asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

-- Keep the already constructed completion equivalence as a theorem-level
-- interface here; elaboration must not unfold its extendOfIsometry body.
attribute [local irreducible] complexFibreUnitLineScalarAreaL2Equiv
-- Its type contains only the line completion. Unfolding its value introduces
-- the entire degree-zero/degree-one graph and must not be used for conversion.
attribute [local irreducible] complexFibreIntegratedWeakResolvent

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance scalarWeakResolventPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance scalarWeakResolventPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance scalarWeakResolventPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "E" => Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth O P A)
local notation "Eunit" => ComplexFibreLineL2 C σ hSmooth O P A H
local notation "e" => complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A
local notation "U" => LinearIsometryEquiv.symm (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A)
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth O P A H
local notation "S" => complexFibreIntegratedWeakSolution C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local notation "R" => complexFibreIntegratedWeakResolvent C σ hSmooth O P A H
local notation "Lscalar" => complexFibreScalarPositiveDbar C σ hSmooth P A

/-- The compact resolvent moved through the already proved complete scalar
isometry, before proving that it solves the independent scalar equation. -/
def complexFibreScalarWeakResolvent : E →L[ℂ] E :=
  linearIsometryEquivOperatorConjugate («E» := Eunit) («F» := E) e R

local notation "Rs" => complexFibreScalarWeakResolvent C σ hSmooth P A

/-- Literal application of the abstract conjugation constructor. -/
theorem complexFibreScalarWeakResolvent_apply (f : E) :
    Rs f = e (R (U f)) := by
  unfold complexFibreScalarWeakResolvent
  exact linearIsometryEquivOperatorConjugate_apply («E» := Eunit) («F» := E) e R f

theorem complexFibreScalarWeakResolvent_unit (f : E) :
    U (Rs f) = R (U f) := by
  unfold complexFibreScalarWeakResolvent
  exact linearIsometryEquivOperatorConjugate_unit («E» := Eunit) («F» := E) e R f

/-- An explicit graph witness avoids dependent substitution through the
adjoint graph. Both unit-line domain conditions are already established. -/
theorem complexFibreUnitWeakResolvent_mem_positiveGraph
    (g : ComplexFibreLineL2 C σ hSmooth O P A H) :
    (R g, g - R g) ∈ (linearPMapActualComposition T (T).adjoint).graph :=
  complexFibreIntegratedWeakResolvent_mem_positiveGraph C σ hSmooth O P A H g

/-- Its output belongs to both actual scalar unbounded domains, and the
positive-operator output is exactly forcing minus solution. -/
theorem complexFibreScalarWeakResolvent_mem_positiveGraph (f : E) :
    (Rs f, f - Rs f) ∈ (Lscalar).graph := by
  rw [complexFibreScalarPositiveDbar_graph_unit_iff,
    complexFibreScalarWeakResolvent_unit, map_sub,
    complexFibreScalarWeakResolvent_unit]
  exact complexFibreUnitWeakResolvent_mem_positiveGraph C σ hSmooth P A (U f)

theorem complexFibreScalarWeakResolvent_mem_positiveDomain (f : E) :
    Rs f ∈ (Lscalar).domain :=
  LinearPMap.mem_domain_of_mem_graph
    (complexFibreScalarWeakResolvent_mem_positiveGraph C σ hSmooth P A f)

theorem complexFibreScalarWeakResolvent_positive_apply (f : E) :
    Lscalar ⟨Rs f, complexFibreScalarWeakResolvent_mem_positiveDomain C σ hSmooth P A f⟩ =
      f - Rs f := by
  exact (Lscalar).mem_graph_snd_inj ((Lscalar).mem_graph _)
    (complexFibreScalarWeakResolvent_mem_positiveGraph C σ hSmooth P A f) rfl

/-- The literal shifted equation on the full actual scalar area-L2 space. -/
theorem complexFibreScalarWeakResolvent_shiftedEquation (f : E) :
    Rs f + Lscalar
      ⟨Rs f, complexFibreScalarWeakResolvent_mem_positiveDomain C σ hSmooth P A f⟩ = f := by
  rw [complexFibreScalarWeakResolvent_positive_apply]
  abel

/-- The scalar resolvent retains actual compactness under the proved
continuous isometric comparison. -/
theorem complexFibreScalarWeakResolvent_isCompactOperator : IsCompactOperator Rs := by
  unfold complexFibreScalarWeakResolvent
  exact linearIsometryEquivOperatorConjugate_isCompactOperator («E» := Eunit) («F» := E) e R
    (complexFibreIntegratedWeakResolvent_isCompactOperator C σ hSmooth O P A H)

/-- The genuine full scalar isometry preserves the symmetry of the actual
unit-line resolvent, hence the scalar resolvent is self-adjoint. -/
theorem complexFibreScalarWeakResolvent_isSelfAdjoint : IsSelfAdjoint Rs := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪Rs f, g⟫_ℂ = ⟪f, Rs g⟫_ℂ
  calc
    _ = ⟪U (Rs f), U g⟫_ℂ := ((U).inner_map_map _ _).symm
    _ = ⟪R (U f), U g⟫_ℂ := by rw [complexFibreScalarWeakResolvent_unit]
    _ = ⟪U f, R (U g)⟫_ℂ :=
      (complexFibreIntegratedWeakResolvent_isSelfAdjoint C σ hSmooth O P A H).isSymmetric
        (U f) (U g)
    _ = ⟪U f, U (Rs g)⟫_ℂ := by rw [complexFibreScalarWeakResolvent_unit]
    _ = _ := (U).inner_map_map _ _

/-- No new kernel is introduced by the full scalar realization. -/
theorem complexFibreScalarWeakResolvent_injective : Function.Injective Rs := by
  intro f g hfg
  have h := congrArg U hfg
  rw [complexFibreScalarWeakResolvent_unit, complexFibreScalarWeakResolvent_unit] at h
  exact (U).injective (complexFibreIntegratedWeakResolvent_injective C σ hSmooth O P A H h)

end ArithCoh.Archimedean
