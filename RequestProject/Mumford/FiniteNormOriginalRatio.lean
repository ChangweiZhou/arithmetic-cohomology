module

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
open AlgebraicGeometry ArithCoh.Geom ArithCoh.DRR.Divisor ArithCoh.RelativeCanonical

namespace ArithCoh.Mumford.FiniteNormSquare

attribute [local instance] RestrictScalars.moduleOrig

section CanonicalTensorDualCancellation

variable {R X Y Z : Type*} [CommRing R]
  [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [Module.Invertible R Y]
  [AddCommGroup Z] [Module R Z] [Module.Invertible R Z]

/-- The canonical "mate" of an integral determinant norm square.
It is assembled exclusively from the given square, symmetric-monoidal
tensor associativity, native inverse-line evaluation, and the existing
canonical cancellation of an invertible line. -/
def ratioFromNormSquare
    (s : X ⊗[R] Z ≃ₗ[R] Y ⊗[R] Y) :
    X ⊗[R] Module.Dual R Y ≃ₗ[R]
      Y ⊗[R] Module.Dual R Z := by
  let i : Z ⊗[R] X ≃ₗ[R] Y ⊗[R] Y :=
    (TensorProduct.comm R Z X).trans s
  let q : Module.Dual R Z ⊗[R] (Y ⊗[R] Y) ≃ₗ[R] X :=
    ArithCoh.DRR.PairingMaps.quotient i
  let evY : Y ⊗[R] Module.Dual R Y ≃ₗ[R] R :=
    (TensorProduct.comm R Y (Module.Dual R Y)).trans
      (Module.Invertible.linearEquiv R Y)
  let a₁ := (q.rTensor (Module.Dual R Y)).symm
  let a₂ := TensorProduct.assoc R (Module.Dual R Z)
    (Y ⊗[R] Y) (Module.Dual R Y)
  let a₃ := (TensorProduct.assoc R Y Y (Module.Dual R Y)).lTensor
    (Module.Dual R Z)
  let a₄ := (evY.lTensor Y).lTensor (Module.Dual R Z)
  let a₅ := (TensorProduct.rid R Y).lTensor (Module.Dual R Z)
  let a₆ := TensorProduct.comm R (Module.Dual R Z) Y
  exact (((((a₁.trans a₂).trans a₃).trans a₄).trans a₅).trans a₆)

end CanonicalTensorDualCancellation

section ActualFiniteLocalAlgebra

variable {R B P T : Type*}
  [CommRing R] [IsLocalRing R]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
  [Module.Invertible B P]
  {n : ℕ}

/-- The actual **integral positive finite norm** of P, expressed
through the determinant of the original product-section module T.
Both determinant lines are invertible because the finite B-algebra
and P become free over the local base; no arbitrary determinant-line
trivialization is an input. -/
def localOriginalPositiveNormRatio
    (b : Module.Basis (Fin n) R B)
    (m : P ⊗[B] P ≃ₗ[B] T) :
    ((⋀[R]^n T) ⊗[R] Module.Dual R (⋀[R]^n P)) ≃ₗ[R]
      ((⋀[R]^n P) ⊗[R] Module.Dual R (⋀[R]^n B)) := by
  letI : Module.Free B P := invertible_free_of_finite_local (R := R) (B := B) P
  let e : P ≃ₗ[B] B := freeInvertibleFrame (P := P)
  letI : Module.Invertible R (⋀[R]^n P) :=
    Module.Invertible.congr (detCoordinate (frameBasis b e)).symm
  letI : Module.Invertible R (⋀[R]^n B) :=
    Module.Invertible.congr (detCoordinate b).symm
  exact ratioFromNormSquare
    (localNormSquareAlongMultiplication (P := P) (Q := P) b m)

/-- The positive quotient-line map is the SAME canonical map for
any two auxiliary local bases of the finite-flat divisor algebra.
The dual-line cancellation is fixed; only the already proved local
norm square varies with the basis, and that variation is trivial. -/
theorem localOriginalPositiveNormRatio_basis_independent
    (b b' : Module.Basis (Fin n) R B)
    (m : P ⊗[B] P ≃ₗ[B] T) :
    localOriginalPositiveNormRatio b' m =
      localOriginalPositiveNormRatio b m := by
  unfold localOriginalPositiveNormRatio
  dsimp only
  rw [localNormSquareAlongMultiplication_basis_independent
      (P := P) (Q := P) b b' m]

end ActualFiniteLocalAlgebra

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
