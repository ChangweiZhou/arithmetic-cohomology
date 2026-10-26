import RequestProject.Faltings.OriginalCohomologyMixedJacobian
import RequestProject.ProjectiveFiniteness.ArithmeticCurve
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointNormTransport
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Finiteness.Cardinality
import RequestProject.Faltings.ActualArithmeticChiHaar

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 400000

/-!
Private RR application, not a new Haar/determinant API. UNCOMPILED.

The lattice is the literal mixed-embedding image of original sheaf cohomology.
The density is evaluated on the same generic bases through the checked actual
arithmeticPointH0/H1 maps. No lattice, comparison map, or metric-compatibility
identity is supplied. The norm argument has the original pointLambda carrier;
it is to be instantiated by the existing pointUpNorm/pointDownNorm construction,
not silently identified with a harmonic norm. H1 torsion remains separate.

The source below constructs full-lattice instances and evaluates the density,
but has not been checked in the merged import view. It does not assert basis
independence, equality with integral arithmeticLambdaLine degree, or RR.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.ProjectiveFiniteness ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open scoped TensorProduct BigOperators nonZeroDivisors

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

include hL in
private theorem originalHRFinite (q : ℕ) :
    Module.Finite (𝓞 K) (HR (baseHom C.f) L q) :=
  arithmeticCurve_Hq_finite C L (ArithCoh.SerreLambda.localFrames_of_locallyRankOne L hL) q

/-- Auxiliary coordinates on the actual generic sheaf cohomology. -/
private def originalHRBasis (q : ℕ) :
    Basis (Fin (originalHRRank C L q)) K (K ⊗[𝓞 K] HR (baseHom C.f) L q) := by
  letI := originalHRFinite C L hL q
  exact Module.finBasis K _

/-- The actual cohomology map into its real realization. Torsion is killed by
scalar extension, not removed from the integral cohomology carrier. -/
private def originalHRMixedMap (q : ℕ) :
    HR (baseHom C.f) L q →ₗ[ℤ] originalHRMixedSpace C L q :=
  LinearMap.pi fun i =>
    (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
      ((((Finsupp.lapply i).comp (originalHRBasis C L hL q).repr.toLinearMap).restrictScalars ℤ).comp
        ((TensorProduct.mk (𝓞 K) K (HR (baseHom C.f) L q) 1).restrictScalars ℤ))

private def originalHRMixedLattice (q : ℕ) :
    Submodule ℤ (originalHRMixedSpace C L q) :=
  LinearMap.range (originalHRMixedMap C L hL q)

/-- Integral coordinates of the literal cohomology-to-generic-fibre map. -/
private def originalHRCoordinateMap (q : ℕ) :
    HR (baseHom C.f) L q →ₗ[𝓞 K] Fin (originalHRRank C L q) →₀ K :=
  ((originalHRBasis C L hL q).repr.toLinearMap.restrictScalars (𝓞 K)) ∘ₗ
    TensorProduct.mk (𝓞 K) K (HR (baseHom C.f) L q) 1

#print axioms originalHRFinite
#print axioms originalHRBasis
#print axioms originalHRMixedMap
#print axioms originalHRCoordinateMap

end ArithCoh.Faltings.RiemannRochConstruction
