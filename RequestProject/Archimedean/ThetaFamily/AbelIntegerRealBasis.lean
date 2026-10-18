module

public import RequestProject.Archimedean.ThetaFamily.AbelCharacterRankBound
public import RequestProject.Archimedean.ThetaFamily.AbelPeriodFiniteGeneration
public import RequestProject.Archimedean.ThetaFamily.AbelRealPeriodFullness
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! An actual integer basis of the original period group is also a real basis
of the actual ambient dual. The upper bound comes from the proved character
injection, while spanning comes from proved real-period separation. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Module Submodule
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelIntegerRealBasisTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local notation "V" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ
variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- Finite generation and torsion-freeness of the literal period subgroup
construct a finite integer basis. -/
def abelIntegerPeriodBasisData (p : ComplexRationalPoint C σ) :
    Σ n : ℕ, Basis (Fin n) ℤ (abelIntegralPeriods C σ hSmooth p) := by
  letI := Module.Finite.of_fg (abelIntegralPeriods_fg C σ hSmooth p)
  exact Module.basisOfFiniteTypeTorsionFree'

theorem abelIntegerBasis_span (p : ComplexRationalPoint C σ) {n : ℕ}
    (b : Basis (Fin n) ℤ (abelIntegralPeriods C σ hSmooth p)) :
    span ℤ (Set.range (fun i => (b i : V))) = abelIntegralPeriods C σ hSmooth p := by
  have H := congrArg (fun S => S.map (abelIntegralPeriods C σ hSmooth p).subtype) b.span_eq
  simpa only [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
    Submodule.range_subtype, Function.comp_def] using H

theorem abelIntegerBasis_real_span (p : ComplexRationalPoint C σ) {n : ℕ}
    (b : Basis (Fin n) ℤ (abelIntegralPeriods C σ hSmooth p)) :
    span ℝ (Set.range (fun i => (b i : V))) = ⊤ := by
  rw [← Submodule.span_span_of_tower ℤ ℝ, abelIntegerBasis_span C σ hSmooth p b]
  exact abelIntegralPeriods_real_span_eq_top C σ hSmooth p

theorem abelIntegerBasis_card_le (p : ComplexRationalPoint C σ) {n : ℕ}
    (b : Basis (Fin n) ℤ (abelIntegralPeriods C σ hSmooth p)) :
    n ≤ Module.finrank ℝ V := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) := b.constr ℝ
  have he : n = Module.finrank ℝ (abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) := by
    simpa only [Module.finrank_pi, Module.finrank_self, Fintype.card_fin, mul_one] using e.finrank_eq
  exact he.trans_le (abelPeriodCharacters_finrank_le C σ hSmooth p)

/-- The very same included integer-basis vectors form a real basis; no
independent sublattice or assumed period rank is introduced. -/
def abelRealBasisOfIntegerBasis (p : ComplexRationalPoint C σ) {n : ℕ}
    (b : Basis (Fin n) ℤ (abelIntegralPeriods C σ hSmooth p)) : Basis (Fin n) ℝ V :=
  Basis.mk
    (linearIndependent_of_top_le_span_of_card_le_finrank
      (abelIntegerBasis_real_span C σ hSmooth p b).ge
      (by simpa only [Fintype.card_fin] using abelIntegerBasis_card_le C σ hSmooth p b))
    (abelIntegerBasis_real_span C σ hSmooth p b).ge

@[simp] theorem abelRealBasisOfIntegerBasis_apply (p : ComplexRationalPoint C σ) {n : ℕ}
    (b : Basis (Fin n) ℤ (abelIntegralPeriods C σ hSmooth p)) (i : Fin n) :
    abelRealBasisOfIntegerBasis C σ hSmooth p b i = (b i : V) :=
  Basis.mk_apply _ _ _

/-- A real basis of the actual dual whose integer span is the entire period group. -/
def abelRealPeriodBasis (p : ComplexRationalPoint C σ) :
    Basis (Fin (abelIntegerPeriodBasisData C σ hSmooth p).1) ℝ V :=
  abelRealBasisOfIntegerBasis C σ hSmooth p (abelIntegerPeriodBasisData C σ hSmooth p).2

theorem abelIntegralPeriods_eq_span_realBasis (p : ComplexRationalPoint C σ) :
    abelIntegralPeriods C σ hSmooth p = span ℤ (Set.range (abelRealPeriodBasis C σ hSmooth p)) := by
  have he : (abelRealPeriodBasis C σ hSmooth p :
      Fin (abelIntegerPeriodBasisData C σ hSmooth p).1 → V) =
      fun i => ((abelIntegerPeriodBasisData C σ hSmooth p).2 i : V) := by
    funext i
    exact abelRealBasisOfIntegerBasis_apply C σ hSmooth p _ i
  rw [he]
  exact (abelIntegerBasis_span C σ hSmooth p _).symm

end ArithCoh.Archimedean.ThetaFamily
