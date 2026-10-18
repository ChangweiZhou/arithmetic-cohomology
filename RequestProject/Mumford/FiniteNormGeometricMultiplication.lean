module

public import RequestProject.Mumford.LocalFiniteNormSquare
public import RequestProject.DRR.Divisor.NormLineTensor
public import RequestProject.RelativeCanonical.ProductChartCocycleCore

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
open AlgebraicGeometry ArithCoh.Geom ArithCoh.DRR.Divisor ArithCoh.RelativeCanonical

attribute [local instance] RestrictScalars.moduleOrig

namespace ArithCoh.Mumford.FiniteNormSquare

section OriginalMultiplication

variable {R B P Q T : Type*}
  [CommRing R] [IsLocalRing R]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
  [Module.Invertible B P] [Module.Invertible B Q]
  {n : ℕ}

/-- The determinant of the ACTUAL multiplication target, compared to
the determinants of its coefficient modules.  The only additional
datum is a genuine B-linear multiplication map, not a determinant
line comparison. -/
def localNormSquareAlongMultiplication
    (b : Module.Basis (Fin n) R B)
    (m : P ⊗[B] Q ≃ₗ[B] T) :
    ((⋀[R]^n T) ⊗[R] (⋀[R]^n B)) ≃ₗ[R]
      ((⋀[R]^n P) ⊗[R] (⋀[R]^n Q)) :=
  (TensorProduct.congr
      (exteriorMapEquiv n (m.symm.restrictScalars R))
      (LinearEquiv.refl R (⋀[R]^n B))).trans
    (localFiniteNormSquare (P := P) (Q := Q) b)

/-- Independence is equality of integral maps on the same original
source and target, not equality of their classes in Pic(R). -/
theorem localNormSquareAlongMultiplication_basis_independent
    (b b' : Module.Basis (Fin n) R B)
    (m : P ⊗[B] Q ≃ₗ[B] T) :
    localNormSquareAlongMultiplication b' m =
      localNormSquareAlongMultiplication b m := by
  unfold localNormSquareAlongMultiplication
  rw [localFiniteNormSquare_basis_independent (P := P) (Q := Q) b b']

/-- The actual multiplication and the normalized finite norm square
carry the transported product-frame top wedge to the individual
top wedges, with **no residual scalar**. -/
theorem localNormSquareAlongMultiplication_generator
    (b : Module.Basis (Fin n) R B)
    (m : P ⊗[B] Q ≃ₗ[B] T)
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :
    localNormSquareAlongMultiplication b m
      (detVector ((frameBasis b (tensorFrame e f)).map (m.restrictScalars R))
        ⊗ₜ[R] detVector b) =
      detVector (frameBasis b e) ⊗ₜ[R] detVector (frameBasis b f) := by
  change localFiniteNormSquare (P := P) (Q := Q) b
    ((exteriorMapEquiv n (m.symm.restrictScalars R)
      (detVector ((frameBasis b (tensorFrame e f)).map (m.restrictScalars R))))
       ⊗ₜ[R] detVector b) = _
  rw [exteriorMapEquiv_detVector]
  have hFrames :
      ((frameBasis b (tensorFrame e f)).map (m.restrictScalars R)).map
          (m.symm.restrictScalars R) =
        frameBasis b (tensorFrame e f) := by
    ext i
    simp [Module.Basis.map_apply]
  rw [hFrames, localFiniteNormSquare_eq b e f, finiteNormSquare_generator]

end OriginalMultiplication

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
