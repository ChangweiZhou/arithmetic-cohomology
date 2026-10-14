module

public import RequestProject.Mumford.LocalPositiveNormRatioCore

public import RequestProject.Mumford.PositiveNormRatioCore

public import RequestProject.Mumford.FiniteNormGeometricNaturality
public import RequestProject.DRR.PairingMaps.Evaluation

/-!
# Positive-sign original finite-divisor norm ratio from genuine multiplication

The preceding modules constructed an ACTUAL integral norm square for the
true product-section module T of invertible B-modules P and P:

  det_R T ⊗ det_R B  ≃  det_R P ⊗ det_R P.

This file uses canonical invertible-line evaluation (NOT Picard classes,
rational generators, or a supplied norm map) to obtain its precisely
normalized "quotient-line" form:

  det_R T ⊗ (det_R P)^vee
      ≃ det_R P ⊗ (det_R B)^vee.

The latter is the POSITIVE norm of the coefficient line and is the
orientation needed to compare the original S6 quotient Q2/Q1 with the
intrinsic norm-defined Deligne pairing.

First construct the cancellation for arbitrary actual invertible
R-modules, then instantiate the true local finite-algebra exterior
determinants, then specialize to the genuine affine Cartier divisor
chart multiplication. Local freeness is DEDUCED from invertibility over
the finite local algebra, not supplied as an independent line map.

The global comparison with the ORIGINAL geometric S6 quotient
lattices, gluing across primes, choice-independence of the canonical
divisor, and the exponent-13 Mumford theorem remain necessary.
Source-only candidate; NO Lean or Lake compilation was run.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open AlgebraicGeometry ArithCoh.Geom ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.FiniteNormSquare

-- CanonicalTensorDualCancellation moved to PositiveNormRatioCore.

-- ActualFiniteLocalAlgebra moved to LocalPositiveNormRatioCore.

section ActualAffineDivisor

variable {R : Type} [CommRing R] [IsLocalRing R]
  {Y : Scheme.{0}} [IsAffine Y] {ι : Type} [Fintype ι]
  (V : ι → Y.Opens)
  (hcov : (⨆ i, V i) = ⊤)
  (hV : ∀ i, IsCompact (V i).1)
  [Algebra R Γ(Y, ⊤)] [Module.Finite R Γ(Y, ⊤)]
  {n : ℕ}

/-- The original coefficient-section norm on the ACTUAL affine finite
divisor and its actual product line bundle: an integral line equivalence
in the required positive Q2/Q1 orientation. The map uses the existing
geometric chart-section multiplication, not an unspecified norm
isomorphism. -/
def actualChartPositiveNormRatio
    (b : Module.Basis (Fin n) R Γ(Y, ⊤))
    (k : ChartCocycle V) :
    ((⋀[R]^n (RestrictScalars R Γ(Y, ⊤)
        Γ(chartModule V (productChartCocycle k k), ⊤))) ⊗[R]
      Module.Dual R (⋀[R]^n
        (RestrictScalars R Γ(Y, ⊤) Γ(chartModule V k, ⊤)))) ≃ₗ[R]
      ((⋀[R]^n (RestrictScalars R Γ(Y, ⊤)
        Γ(chartModule V k, ⊤))) ⊗[R]
       Module.Dual R (⋀[R]^n Γ(Y, ⊤))) := by
  letI := rs_chartSec_invertible R hcov hV k
  exact localOriginalPositiveNormRatio b
    (chartMulEquiv R hcov hV
      (k₁ := k) (k₂ := k) (k := productChartCocycle k k)
      (fun i j => rfl))

end ActualAffineDivisor

end ArithCoh.Mumford.FiniteNormSquare
