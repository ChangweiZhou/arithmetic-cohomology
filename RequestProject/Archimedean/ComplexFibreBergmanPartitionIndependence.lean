module

public import RequestProject.Archimedean.ComplexFibreNonnegativeBergmanDensity

/-!
# Partition independence of the actual Bergman coefficients

The identity on the actual differential carrier preserves the independently
defined pairing. It is therefore a linear isometry between the partition-tagged
energy spaces. Transporting an orthonormal basis along this identity changes
none of its coefficient values. Finite Parseval then removes the basis choice.

Source-only candidate pending the serial dependency and proof gate.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O

variable (P Q : ComplexFibreFiniteFramePartition C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf))

/-- The actual identity on differential coefficients is an isometry for the
partition-tagged normed spaces because their literal pairings agree. -/
def complexFibreHolomorphicOneFormPartitionIsometry :
    ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P ≃ₗᵢ[ℂ]
      ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth Q :=
  ((complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth P).symm.trans
    (complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth Q)).isometryOfInner
      (by
        intro ω ψ
        change complexFibreHolomorphicOneFormPairing C σ hSmooth Q ω ψ =
          complexFibreHolomorphicOneFormPairing C σ hSmooth P ω ψ
        exact (complexFibreHolomorphicOneFormPairing_partition_independent
          C σ hSmooth P Q ω ψ).symm)

@[simp] theorem complexFibreHolomorphicOneFormPartitionIsometry_coefficient
    (ω : ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P) (i : I) (z : ℂ) :
    (complexFibreHolomorphicOneFormPartitionIsometry C σ hSmooth P Q ω).val i z =
      ω.val i z := rfl

theorem complexFibreHolomorphicOneFormPartitionIsometry_finrank :
    Module.finrank ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P) =
      Module.finrank ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth Q) :=
  (complexFibreHolomorphicOneFormPartitionIsometry C σ hSmooth P Q).toLinearEquiv.finrank_eq

theorem complexFibreBergmanDensityOfBasis_partition_transport
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P))
    (i : I) (z : ℂ) :
    complexFibreBergmanDensityOfBasis C σ hSmooth Q
      (b.map (complexFibreHolomorphicOneFormPartitionIsometry C σ hSmooth P Q)) i z =
        complexFibreBergmanDensityOfBasis C σ hSmooth P b i z := by
  simp only [complexFibreBergmanDensityOfBasis, OrthonormalBasis.map_apply,
    complexFibreHolomorphicOneFormPartitionIsometry_coefficient,
    complexFibreHolomorphicOneFormPartitionIsometry_finrank C σ hSmooth P Q]

variable
  [FiniteDimensional ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P)]
  [FiniteDimensional ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth Q)]

/-- The normalized Bergman coefficient is independent of both the original
finite subordinate partition and the orthonormal basis used to write it. -/
theorem complexFibreNonnegativeBergmanDensity_partition_independent (i : I) (z : ℂ) :
    complexFibreNonnegativeBergmanDensity C σ hSmooth P i z =
      complexFibreNonnegativeBergmanDensity C σ hSmooth Q i z := by
  let b := stdOrthonormalBasis ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P)
  calc
    _ = complexFibreBergmanDensityOfBasis C σ hSmooth P b i z := rfl
    _ = complexFibreBergmanDensityOfBasis C σ hSmooth Q
        (b.map (complexFibreHolomorphicOneFormPartitionIsometry C σ hSmooth P Q)) i z :=
      (complexFibreBergmanDensityOfBasis_partition_transport C σ hSmooth P Q b i z).symm
    _ = _ := (complexFibreNonnegativeBergmanDensity_eq_basis C σ hSmooth Q _ i z).symm

end ArithCoh.Archimedean
