module

public import RequestProject.Archimedean.ThetaFamily.AbelPathReversal
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Actual Abel periods of the fundamental group

The path integral descends using its proved endpoint-fixed homotopy invariance.
The fundamental-group multiplication convention reverses path composition;
commutativity of the target and the proved concatenation formula give the
additive period homomorphism. Its range is the actual group of loop periods.
No discreteness, full-span, lattice or Picard representation is asserted here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelLoopPeriodPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The constructed integral on genuine homotopy classes of based loops. -/
def abelLoopClassIntegral (p : ComplexRationalPoint C σ) :
    Path.Homotopic.Quotient p p →
      (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ) :=
  _root_.Quotient.lift (abelPathIntegral C σ hSmooth)
    (fun _ _ h => abelPathIntegral_eq_of_homotopic C σ hSmooth h)

@[simp] theorem abelLoopClassIntegral_mk (p : ComplexRationalPoint C σ) (γ : Path p p) :
    abelLoopClassIntegral C σ hSmooth p (Path.Homotopic.Quotient.mk γ) =
      abelPathIntegral C σ hSmooth γ := rfl

/-- Periods of the actual fundamental group, with no supplied group realization. -/
def abelPeriodHom (p : ComplexRationalPoint C σ) :
    Additive (FundamentalGroup (ComplexRationalPoint C σ) p) →+
      (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ) where
  toFun a := abelLoopClassIntegral C σ hSmooth p (FundamentalGroup.toPath a.toMul)
  map_zero' := by
    change abelPathIntegral C σ hSmooth (Path.refl p) = 0
    exact abelPathIntegral_refl C σ hSmooth p
  map_add' a b := by
    change abelLoopClassIntegral C σ hSmooth p
        ((FundamentalGroup.toPath b.toMul).trans (FundamentalGroup.toPath a.toMul)) =
      abelLoopClassIntegral C σ hSmooth p (FundamentalGroup.toPath a.toMul) +
        abelLoopClassIntegral C σ hSmooth p (FundamentalGroup.toPath b.toMul)
    refine Path.Homotopic.Quotient.ind₂ ?_
      (FundamentalGroup.toPath a.toMul) (FundamentalGroup.toPath b.toMul)
    intro α β
    change abelPathIntegral C σ hSmooth (β.trans α) =
      abelPathIntegral C σ hSmooth α + abelPathIntegral C σ hSmooth β
    exact abelPathIntegral_trans β α |>.trans (add_comm _ _)

@[simp] theorem abelPeriodHom_loop (p : ComplexRationalPoint C σ) (γ : Path p p) :
    abelPeriodHom C σ hSmooth p
      (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
        abelPathIntegral C σ hSmooth γ := rfl

/-- The actual subgroup of integral periods, defined as the based-loop image. -/
def abelPeriodGroup (p : ComplexRationalPoint C σ) :
    AddSubgroup (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ) :=
  (abelPeriodHom C σ hSmooth p).range

/-- Membership is represented by an actual continuous based loop. -/
theorem mem_abelPeriodGroup_iff (p : ComplexRationalPoint C σ)
    (v : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ) :
    v ∈ abelPeriodGroup C σ hSmooth p ↔
      ∃ γ : Path p p, abelPathIntegral C σ hSmooth γ = v := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath a.toMul)
    refine ⟨γ, ?_⟩
    change abelLoopClassIntegral C σ hSmooth p (FundamentalGroup.toPath a.toMul) = v at ha
    rw [← hγ] at ha
    exact ha
  · rintro ⟨γ, rfl⟩
    exact ⟨Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)), rfl⟩

/-- Integer module structure on the same actual group of periods. -/
def abelIntegralPeriods (p : ComplexRationalPoint C σ) :
    Submodule ℤ (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ) :=
  (abelPeriodGroup C σ hSmooth p).toIntSubmodule

@[simp] theorem mem_abelIntegralPeriods_iff (p : ComplexRationalPoint C σ)
    (v : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ) :
    v ∈ abelIntegralPeriods C σ hSmooth p ↔
      ∃ γ : Path p p, abelPathIntegral C σ hSmooth γ = v :=
  mem_abelPeriodGroup_iff C σ hSmooth p v

end ArithCoh.Archimedean.ThetaFamily
