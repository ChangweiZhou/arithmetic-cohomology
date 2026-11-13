module

public import RequestProject.Archimedean.ComplexFibreHolomorphicOneFormFinite
public import RequestProject.Archimedean.ThetaFamily.AbelLoopPeriods
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The normed continuous-dual realization of the actual Abel periods

The existing energy-section carrier has the norm coming from the actual
integrated holomorphic-form pairing. We use its constructed canonical partition
and its proved finite-dimensionality. Precomposition with the inverse of the
actual forms-to-energy equivalence therefore gives a continuous functional.

This identifies the original algebraic dual and its literal integer-period
submodule with a normed continuous dual and the exact image submodule. No norm
or topology is installed on the original coefficient-Pi or algebraic-dual
carrier, and no discreteness assertion is made here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth
local notation "P" => complexFibreCanonicalUnitPartition C σ hSmooth
local notation "Energy" => ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P

local instance abelNormedPeriodPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The continuous dual of the actual canonical energy-section carrier. -/
abbrev AbelNormedPeriodSpace := Energy →L[ℂ] ℂ

/-- The original algebraic dual is identified with the continuous energy dual
by the actual inverse energy equivalence and proved finite-dimensionality. -/
def abelDualToNormedEquiv :
    (Forms →ₗ[ℂ] ℂ) ≃ₗ[ℂ] AbelNormedPeriodSpace C σ hSmooth :=
  (complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth P).symm.dualMap.trans
    LinearMap.toContinuousLinearMap

@[simp] theorem abelDualToNormedEquiv_apply (v : Forms →ₗ[ℂ] ℂ) (ω : Energy) :
    abelDualToNormedEquiv C σ hSmooth v ω =
      v ((complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth P).symm ω) := rfl

/-- The image of the original integer-period module under that exact dual
identification, with its inherited normed-space subspace topology. -/
def abelNormedIntegralPeriods (p : ComplexRationalPoint C σ) :
    Submodule ℤ (AbelNormedPeriodSpace C σ hSmooth) :=
  (abelIntegralPeriods C σ hSmooth p).map
    ((abelDualToNormedEquiv C σ hSmooth).toLinearMap.restrictScalars ℤ)

/-- The image preserves the actual integer module, rather than replacing its
generators or supplying a new lattice. -/
def abelIntegralPeriodsNormedEquiv (p : ComplexRationalPoint C σ) :
    abelIntegralPeriods C σ hSmooth p ≃ₗ[ℤ] abelNormedIntegralPeriods C σ hSmooth p :=
  ((abelDualToNormedEquiv C σ hSmooth).restrictScalars ℤ).submoduleMap
    (abelIntegralPeriods C σ hSmooth p)

@[simp] theorem abelIntegralPeriodsNormedEquiv_coe (p : ComplexRationalPoint C σ)
    (v : abelIntegralPeriods C σ hSmooth p) :
    (abelIntegralPeriodsNormedEquiv C σ hSmooth p v : AbelNormedPeriodSpace C σ hSmooth) =
      abelDualToNormedEquiv C σ hSmooth v.val := rfl

/-- Every point of the normed period image is still represented by an actual
continuous based loop and the original constructed Abel integral. -/
theorem mem_abelNormedIntegralPeriods_iff (p : ComplexRationalPoint C σ)
    (w : AbelNormedPeriodSpace C σ hSmooth) :
    w ∈ abelNormedIntegralPeriods C σ hSmooth p ↔
      ∃ γ : Path p p, abelDualToNormedEquiv C σ hSmooth
        (abelPathIntegral C σ hSmooth γ) = w := by
  constructor
  · intro hw
    obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp hw
    obtain ⟨γ, hγ⟩ := (mem_abelIntegralPeriods_iff C σ hSmooth p v).mp hv
    exact ⟨γ, (congrArg (abelDualToNormedEquiv C σ hSmooth) hγ).trans he⟩
  · rintro ⟨γ, rfl⟩
    exact Submodule.mem_map.mpr ⟨abelPathIntegral C σ hSmooth γ,
      (mem_abelIntegralPeriods_iff C σ hSmooth p _).mpr ⟨γ, rfl⟩, rfl⟩

end ArithCoh.Archimedean.ThetaFamily
