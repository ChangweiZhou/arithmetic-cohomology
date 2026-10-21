import ActualOriginalNativeProfileGlobal

/-!
# The arithmetic degree of the actual full native-profile global collection

The already constructed all-place collection uses the full native branch,
Ind2 and categorical-procession hulls, the original common-M normalization,
and the actual archimedean determinant lines. This file gives its explicit
arithmetic degree using the DERIVED finite exceptional-place support and
all original native rho factors. No new support or local-degree formula is
assumed, and no archimedean coordinate is discarded.

This computes the actual existing arithmetic collection. It does not assert
that this collection is the whole all-log source output or prove a q bound.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceBindingGlobalDegree
open NumberField Iut.Frobenioid Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualInitialThetaWeightedSupport
open ActualSourceCommonRootNormalization ActualOriginalNativeProfileGlobal

variable (D : Iut.InitialThetaData.{u})
variable (logs : ∀ p : Nat.Primes, NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (R : ActualInitialThetaInd1Procession.NativeReconstruction D logs)
variable (QI : Iut.QPilotInputs D)

/-- These are the existing source bad/ramification/2 exceptions, not a
comparison-dependent cutoff chosen after estimating the degree. -/
def actualExceptionPlaces : Finset (FinitePlace (ModField D)) :=
  (exceptionalPlaces_finite D QI).toFinset

/-- The ACTUAL common-M collection has zero finite coordinate away from
the already proved source arithmetic exceptions. -/
theorem global_finite_zero_of_good (w : FinitePlace (ModField D))
    (hw : residueChar w ∉ exceptionalChars D QI) :
    (globalObject D logs htwo i R QI).α.1 w = 0 := by
  have hzero :
      (ActualOriginalNativeProfileSupportWeighted.divisor D logs htwo i R
        (ActualNonarchGlobalCollection.placePrime w) ⟨w,rfl⟩ : ℝ) = 0 :=
    congrArg (fun x : PAdicGalois.gammaQ => (x : ℝ))
      (ActualOriginalNativeProfileSupportWeighted.allFinite_divisor_zero
        D logs htwo i R QI w hw)
  rw [global_finite_coordinate,divisor_power,hzero,mul_zero,zero_div]

/-- No unspecified finite-support premise: the actual Finsupp support is
contained in the named earlier arithmetic exception set. -/
theorem global_finite_support_subset :
    (globalObject D logs htwo i R QI).α.1.support ⊆ actualExceptionPlaces D QI := by
  classical
  intro w hw
  apply (Set.Finite.mem_toFinset (exceptionalPlaces_finite D QI)).mpr
  change residueChar w ∈ exceptionalChars D QI
  by_contra hgood
  exact (Finsupp.mem_support_iff.mp hw)
    (global_finite_zero_of_good D logs htwo i R QI w hgood)

/-- Explicit degree of the actual full-profile all-place arithmetic object.
The finite coefficients retain the prescribed rho; infinite terms retain
the original real/complex multiplicity and determinant metric. -/
theorem global_degree_formula :
    (globalObject D logs htwo i R QI).degree =
      (∑ w ∈ actualExceptionPlaces D QI,
        ((divisor D logs htwo i R (ActualNonarchGlobalCollection.placePrime w) ⟨w,rfl⟩ : ℝ) /
          ActualNonarchGlobalCollection.scale D.V.sectFin w) * Real.log (primeNorm w)) +
      ∑ v : InfinitePlace (ModField D), (v.mult : ℝ) *
        (Real.log ‖(archProcessionCoefficient D i v : ℂ)‖ /
          ActualArchGlobalLocalization.archScale v) := by
  classical
  rw [GlobalRealified.degree,degArith_apply]
  rw [Finsupp.sum_of_support_subset _
    (global_finite_support_subset D logs htwo i R QI) _ (by intro w hw; simp)]
  congr 1
  · apply Finset.sum_congr rfl
    intro w hw
    rw [global_finite_coordinate]
  · apply Finset.sum_congr rfl
    intro v hv
    rw [global_arch_coordinate]

/-- The normalized degree uses the SAME original global number-field degree;
no rescaled q, new rho or altered degree map is selected. -/
theorem global_degreeNorm_formula :
    (globalObject D logs htwo i R QI).degreeNorm =
      ((∑ w ∈ actualExceptionPlaces D QI,
        ((divisor D logs htwo i R (ActualNonarchGlobalCollection.placePrime w) ⟨w,rfl⟩ : ℝ) /
          ActualNonarchGlobalCollection.scale D.V.sectFin w) * Real.log (primeNorm w)) +
      ∑ v : InfinitePlace (ModField D), (v.mult : ℝ) *
        (Real.log ‖(archProcessionCoefficient D i v : ℂ)‖ /
          ActualArchGlobalLocalization.archScale v)) / Module.finrank ℚ (ModField D) := by
  rw [GlobalRealified.degreeNorm,global_degree_formula]

end Iut.SourceFaithful.LocalSourceBindingGlobalDegree

#print axioms Iut.SourceFaithful.LocalSourceBindingGlobalDegree.actualExceptionPlaces
#print axioms Iut.SourceFaithful.LocalSourceBindingGlobalDegree.global_finite_zero_of_good
#print axioms Iut.SourceFaithful.LocalSourceBindingGlobalDegree.global_finite_support_subset
#print axioms Iut.SourceFaithful.LocalSourceBindingGlobalDegree.global_degree_formula
#print axioms Iut.SourceFaithful.LocalSourceBindingGlobalDegree.global_degreeNorm_formula
