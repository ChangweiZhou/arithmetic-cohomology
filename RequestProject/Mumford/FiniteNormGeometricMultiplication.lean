module

public import RequestProject.Mumford.FiniteNormMultiplicationCore

public import RequestProject.Mumford.LocalFiniteNormSquare
public import RequestProject.DRR.Divisor.NormLineTensor

/-!
# The actual finite-flat divisor multiplication enters the determinant norm square

This is an integral **map-level** construction, not a Picard-class relation.

The existing local finite norm square starts with the B-module tensor product
P ⊗[B] Q.  In geometric applications the original coefficient sheaf supplies
a *different* target module T of actual finite-divisor sections and an actual
multiplication equivalence m : P ⊗[B] Q ≃ₗ[B] T.

First transport the genuine top exterior of T along that multiplication
equivalence, and THEN apply the previously proved normalized local norm square:

  det_R(T) ⊗ det_R(B)  ≃  det_R(P) ⊗ det_R(Q).

The construction below:
* is independent of the auxiliary R-basis of B;
* sends the top wedge of the multiplication-transported tensor frame
  to the top wedges of the two input frames, with coefficient **one**;
* specializes m to the ACTUAL chart-section multiplication on an
  affine finite-flat Cartier divisor, rather than a supplied determinant
  comparison, arbitrary scalar, or Picard-class identification.

The local-base hypothesis is intentional.  These maps still have to be
identified with the ORIGINAL S6 quotient H0 lattices on the relative
Cartier divisor, descended from local rings to the Dedekind base, and
compared with the intrinsic Deligne norm line.  Neither the global
Mumford section nor its nodal orders follows from this local lemma.

SOURCE-ONLY CANDIDATE.  No Lean/Lake build or axiom audit was run.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open AlgebraicGeometry ArithCoh.Geom ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.FiniteNormSquare

-- OriginalMultiplication moved to FiniteNormMultiplicationCore.

section ActualDivisorChartSections

variable {R : Type} [CommRing R] [IsLocalRing R]
  {Y : Scheme.{0}} [IsAffine Y] {ι : Type} [Fintype ι]
  (V : ι → Y.Opens)
  (hcov : (⨆ i, V i) = ⊤)
  (hV : ∀ i, IsCompact (V i).1)
  [Algebra R Γ(Y, ⊤)] [Module.Finite R Γ(Y, ⊤)]
  {n : ℕ}

/-- The source is the genuine determinant of the product LINE BUNDLE'S
sections on the original affine finite divisor, not an abstract tensor
module.  The product of cocycles and the equivalence of their sections
come from the original geometric multiplication. -/
def actualChartNormSquare
    (b : Module.Basis (Fin n) R Γ(Y, ⊤))
    (k₁ k₂ : ChartCocycle V) :
    ((⋀[R]^n (RestrictScalars R Γ(Y, ⊤)
        Γ(chartModule V (productChartCocycle k₁ k₂), ⊤))) ⊗[R]
        (⋀[R]^n Γ(Y, ⊤))) ≃ₗ[R]
      ((⋀[R]^n (RestrictScalars R Γ(Y, ⊤)
          Γ(chartModule V k₁, ⊤))) ⊗[R]
        (⋀[R]^n (RestrictScalars R Γ(Y, ⊤)
          Γ(chartModule V k₂, ⊤)))) := by
  letI := rs_chartSec_invertible R hcov hV k₁
  letI := rs_chartSec_invertible R hcov hV k₂
  exact localNormSquareAlongMultiplication b
    (chartMulEquiv R hcov hV
      (k₁ := k₁) (k₂ := k₂) (k := productChartCocycle k₁ k₂)
      (fun i j => rfl))

/-- The geometric determinant comparison itself is independent of
the finite-flat algebra's local free basis. -/
theorem actualChartNormSquare_basis_independent
    (b b' : Module.Basis (Fin n) R Γ(Y, ⊤))
    (k₁ k₂ : ChartCocycle V) :
    actualChartNormSquare V hcov hV b' k₁ k₂ =
      actualChartNormSquare V hcov hV b k₁ k₂ := by
  letI := rs_chartSec_invertible R hcov hV k₁
  letI := rs_chartSec_invertible R hcov hV k₂
  unfold actualChartNormSquare
  exact localNormSquareAlongMultiplication_basis_independent b b'
    (chartMulEquiv R hcov hV
      (k₁ := k₁) (k₂ := k₂) (k := productChartCocycle k₁ k₂)
      (fun i j => rfl))

end ActualDivisorChartSections

end ArithCoh.Mumford.FiniteNormSquare
