module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingClosedDbar
public import RequestProject.Archimedean.ComplexFibreIntegratedHarmonicOne
public import Mathlib.Analysis.Normed.Group.Quotient

/-! The normalized form unitary transports the actual closed derivative
range. It therefore induces an isometry of the genuine weak H1 quotients.
Both range directions follow from the already proved original dbar domain
and action transport. No range equality or quotient compatibility is assumed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricWeakH1PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "E0" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "F0" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "F1" => ComplexFibreFormL2 C σ hSmooth L P Hd
local notation "T0" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "T1" => complexFibreIntegratedDbarOperator C σ hSmooth L P A Hd
local notation "D0" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "D1" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A Hd
local notation "B0" => LinearMap.range (ContinuousLinearMap.toLinearMap D0)
local notation "B1" => LinearMap.range (ContinuousLinearMap.toLinearMap D1)
local notation "Q0" => ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H
local notation "Q1" => ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A Hd
local notation "U" => complexFibreLineL2LineMetricScaleUnitary C σ hSmooth L P A H d hd
local notation "V" => complexFibreFormL2LineMetricScaleUnitary C σ hSmooth L P H d hd

/-- Membership in the defining weak range is transported in both directions. -/
theorem complexFibreIntegratedGlobalGraphDerivative_range_lineMetricScale_iff (y : F0) :
    y ∈ B0 ↔ V y ∈ B1 := by
  rw [← complexFibreIntegratedDbarOperator_linear_range_eq C σ hSmooth L P A H,
    ← complexFibreIntegratedDbarOperator_linear_range_eq C σ hSmooth L P A Hd]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨U (x : E0), (complexFibreIntegratedDbarOperator_domain_lineMetricScale_iff
      C σ hSmooth L P A H d hd (x : E0)).mp x.property⟩, ?_⟩
    exact complexFibreIntegratedDbarOperator_lineMetricScale_apply
      C σ hSmooth L P A H d hd (x : E0) x.property
  · rintro ⟨z, hz⟩
    obtain ⟨x, _, hT⟩ := complexFibreLineMetricScale_closedDbar_on_invUnitary
      C σ hSmooth L P A H d hd z
    exact ⟨x, (V).injective (hT.symm.trans hz)⟩

/-- Equality of the actual derivative submodules after the completed form unitary. -/
theorem complexFibreIntegratedGlobalGraphDerivative_range_map_lineMetricScale :
    (B0).map (V).toLinearEquiv.toLinearMap = B1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (complexFibreIntegratedGlobalGraphDerivative_range_lineMetricScale_iff
      C σ hSmooth L P A H d hd x).mp hx
  · intro hy
    refine ⟨(V).symm y, ?_, (V).apply_symm_apply y⟩
    apply (complexFibreIntegratedGlobalGraphDerivative_range_lineMetricScale_iff
      C σ hSmooth L P A H d hd ((V).symm y)).mpr
    simpa only [(V).apply_symm_apply] using hy

/-- The quotient equivalence is induced by the actual normalized form map. -/
def complexFibreIntegratedWeakL2H1LineMetricScaleEquiv : Q0 ≃ₗ[ℂ] Q1 :=
  Submodule.Quotient.equiv B0 B1 (V).toLinearEquiv
    (complexFibreIntegratedGlobalGraphDerivative_range_map_lineMetricScale
      C σ hSmooth L P A H d hd)

local notation "qE" => complexFibreIntegratedWeakL2H1LineMetricScaleEquiv C σ hSmooth L P A H d hd

@[simp] theorem complexFibreIntegratedWeakL2H1LineMetricScaleEquiv_mk (y : F0) :
    qE ((B0).mkQ y) = (B1).mkQ (V y) := rfl

@[simp] theorem complexFibreIntegratedWeakL2H1LineMetricScaleEquiv_symm_mk (y : F1) :
    (qE).symm ((B1).mkQ y) = (B0).mkQ ((V).symm y) := rfl

/-- Both quotient norm bounds follow from arbitrarily close representatives
and the actual form isometry. No choice of harmonic representative is needed. -/
theorem complexFibreIntegratedWeakL2H1LineMetricScaleEquiv_norm (q : Q0) :
    ‖qE q‖ = ‖q‖ := by
  have hf : ∀ q : Q0, ‖qE q‖ ≤ ‖q‖ := by
    intro q
    apply le_of_forall_pos_le_add
    intro eps heps
    obtain ⟨y, hy, hynorm⟩ := Submodule.Quotient.norm_mk_lt q heps
    calc
      ‖qE q‖ = ‖(B1).mkQ (V y)‖ := by
        rw [← hy]
        rfl
      _ ≤ ‖V y‖ := Submodule.Quotient.norm_mk_le B1 (V y)
      _ = ‖y‖ := (V).norm_map y
      _ ≤ ‖q‖ + eps := hynorm.le
  have hb : ∀ q : Q1, ‖(qE).symm q‖ ≤ ‖q‖ := by
    intro q
    apply le_of_forall_pos_le_add
    intro eps heps
    obtain ⟨y, hy, hynorm⟩ := Submodule.Quotient.norm_mk_lt q heps
    calc
      ‖(qE).symm q‖ = ‖(B0).mkQ ((V).symm y)‖ := by
        rw [← hy]
        rfl
      _ ≤ ‖(V).symm y‖ := Submodule.Quotient.norm_mk_le B0 ((V).symm y)
      _ = ‖y‖ := (V).symm.norm_map y
      _ ≤ ‖q‖ + eps := hynorm.le
  apply le_antisymm (hf q)
  simpa only [(qE).symm_apply_apply] using hb (qE q)

/-- Normalized unitary transport of the actual weak H1 quotient. -/
def complexFibreIntegratedWeakL2H1LineMetricScaleUnitary : Q0 ≃ₗᵢ[ℂ] Q1 where
  toLinearEquiv := qE
  norm_map' := complexFibreIntegratedWeakL2H1LineMetricScaleEquiv_norm
    C σ hSmooth L P A H d hd

@[simp] theorem complexFibreIntegratedWeakL2H1LineMetricScaleUnitary_mk (y : F0) :
    complexFibreIntegratedWeakL2H1LineMetricScaleUnitary C σ hSmooth L P A H d hd
      ((B0).mkQ y) = (B1).mkQ (V y) := rfl

end ArithCoh.Archimedean
