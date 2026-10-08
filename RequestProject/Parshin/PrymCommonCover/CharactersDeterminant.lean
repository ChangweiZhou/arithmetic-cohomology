import RequestProject.Parshin.PrymCommonCover.Characters
import RequestProject.SerreLambda.IntegralDeterminantLineMaps
import RequestProject.RelativeCanonical.DeterminantLocalFrame
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Actual H⁰/H¹ determinant coordinate and tensor-line transport. Both
cohomological degrees are retained. This constructs no integral lattice
comparison, Quillen isometry, or arithmetic one-sided bound. -/

noncomputable section
set_option autoImplicit false
open scoped BigOperators
open scoped TensorProduct
namespace ArithCoh.Parshin.PrymCommonCover

section BothCohomologicalDegrees
open ArithCoh.SerreLambda
variable {K V0 V1 W0 W1 : Type*} [Field K]
  [AddCommGroup V0] [Module K V0] [AddCommGroup V1] [Module K V1]
  [AddCommGroup W0] [Module K W0] [AddCommGroup W1] [Module K W1]
  {ι0 ι1 : Type*} [Fintype ι0] [DecidableEq ι0] [Fintype ι1] [DecidableEq ι1]

/-- The induced coordinate map on determinant-of-cohomology retains the
actual H¹ comparison in the inverse factor. Geometric cohomology splitting
provides the actual e0/e1 separately, with no final lambda-class identity
or determinant metric identity in its input. -/
def cohomologyDeterminantScalar
    (b0 : Module.Basis ι0 K V0) (b1 : Module.Basis ι1 K V1)
    (c0 : Module.Basis ι0 K W0) (c1 : Module.Basis ι1 K W1)
    (e0 : V0 ≃ₗ[K] W0) (e1 : V1 ≃ₗ[K] W1) : K :=
  determinantScalar b0 c0 e0 / determinantScalar b1 c1 e1

theorem cohomologyDeterminantScalar_ne_zero
    (b0 : Module.Basis ι0 K V0) (b1 : Module.Basis ι1 K V1)
    (c0 : Module.Basis ι0 K W0) (c1 : Module.Basis ι1 K W1)
    (e0 : V0 ≃ₗ[K] W0) (e1 : V1 ≃ₗ[K] W1) :
    cohomologyDeterminantScalar b0 b1 c0 c1 e0 e1 ≠ 0 :=
  div_ne_zero (determinantScalar_ne_zero b0 c0 e0) (determinantScalar_ne_zero b1 c1 e1)

/-- Compatible bases transported through both actual cohomology
comparisons give scalar one in each degree, preserving the H¹ trace
rather than discarding that factor. This is coordinate evidence only;
no integral lattice or Hermitian normalization is inferred. -/
theorem cohomologyDeterminantScalar_mapped_bases
    (b0 : Module.Basis ι0 K V0) (b1 : Module.Basis ι1 K V1)
    (e0 : V0 ≃ₗ[K] W0) (e1 : V1 ≃ₗ[K] W1) :
    cohomologyDeterminantScalar b0 b1 (b0.map e0) (b1.map e1) e0 e1 = 1 := by
  simp [cohomologyDeterminantScalar]

end BothCohomologicalDegrees

section ActualDeterminantOfCohomologyLine
open ArithCoh.RelativeCanonical
variable {K V0 V1 W0 W1 : Type*} [CommRing K]
  [AddCommGroup V0] [Module K V0] [AddCommGroup V1] [Module K V1]
  [AddCommGroup W0] [Module K W0] [AddCommGroup W1] [Module K W1]

/-- The actual top-exterior/dual tensor line retains the negative H¹
factor. Ranks are supplied by the standard geometric dimension theorem,
not used to discard H¹. -/
abbrev actualCohomologyLine (n0 n1 : ℕ) :=
  (⋀[K]^n0 V0) ⊗[K] Module.Dual K (⋀[K]^n1 V1)

/-- Exterior powers transport actual linear equivalences, with inverse
given by the actual inverse cohomology comparison. No bases are chosen. -/
def exteriorComparison (n : ℕ) {A B : Type*}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (e : A ≃ₗ[K] B) : (⋀[K]^n A) ≃ₗ[K] (⋀[K]^n B) :=
  LinearEquiv.ofLinear (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap)
    (by
      rw [← exteriorPower.map_comp]
      have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext; simp
      rw [he, exteriorPower.map_id])
    (by
      rw [← exteriorPower.map_comp]
      have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext; simp
      rw [he, exteriorPower.map_id])

/-- Actual determinant-of-cohomology comparison induced by both actual
cohomological equivalences. In degree one the inverse is dualized, as
required by the determinant functor's negative exponent. -/
def actualCohomologyLineComparison (n0 n1 : ℕ)
    (e0 : V0 ≃ₗ[K] W0) (e1 : V1 ≃ₗ[K] W1) :
    actualCohomologyLine (K := K) (V0 := V0) (V1 := V1) n0 n1 ≃ₗ[K]
      actualCohomologyLine (K := K) (V0 := W0) (V1 := W1) n0 n1 :=
  TensorProduct.congr (exteriorComparison n0 e0) (exteriorComparison n1 e1).symm.dualMap

@[simp] theorem actualCohomologyLineComparison_tmul (n0 n1 : ℕ)
    (e0 : V0 ≃ₗ[K] W0) (e1 : V1 ≃ₗ[K] W1)
    (v : ⋀[K]^n0 V0) (φ : Module.Dual K (⋀[K]^n1 V1)) :
    actualCohomologyLineComparison n0 n1 e0 e1 (v ⊗ₜ[K] φ) =
      exteriorPower.map n0 e0.toLinearMap v ⊗ₜ[K]
        (exteriorComparison n1 e1).symm.dualMap φ := by
  simp only [actualCohomologyLineComparison, TensorProduct.congr_tmul]
  rfl

/-- Genuine bases of H⁰ and H¹ give a frame of the actual tensor line;
this is a coordinate frame, not a lattice or Hermitian trivialization. -/
def actualCohomologyLineFrame {n0 n1 : ℕ}
    (b0 : Module.Basis (Fin n0) K V0) (b1 : Module.Basis (Fin n1) K V1) :
    actualCohomologyLine (K := K) (V0 := V0) (V1 := V1) n0 n1 ≃ₗ[K] K :=
  (TensorProduct.congr (determinantFrame b0) (dualDeterminantFrame b1)).trans
    (TensorProduct.lid K K)

theorem actualCohomologyLineFrame_tmul {n0 n1 : ℕ}
    (b0 : Module.Basis (Fin n0) K V0) (b1 : Module.Basis (Fin n1) K V1)
    (v : ⋀[K]^n0 V0) (φ : Module.Dual K (⋀[K]^n1 V1)) :
    actualCohomologyLineFrame b0 b1 (v ⊗ₜ[K] φ) =
      determinantFrame b0 v * dualDeterminantFrame b1 φ := by
  simp [actualCohomologyLineFrame, TensorProduct.congr_tmul, smul_eq_mul]

end ActualDeterminantOfCohomologyLine

section DerivedCharacterLineComparison
variable {K V0 V1 : Type*} [Field K] [CharZero K]
  [AddCommGroup V0] [Module K V0] [AddCommGroup V1] [Module K V1]

/-- The actual determinant-of-cohomology comparison associated to the
constructed Fourier decomposition in both degrees. No final cohomology
splitting is an input: only the actual deck representations are needed.
Identifying the resulting sectors with twisted cohomology on the base
curve is the remaining standard geometric comparison. -/
def actualCharacterCohomologyLineComparison (n0 n1 g : ℕ)
    (ρ0 : Representation K (Multiplicative (DeckGroup g)) V0)
    (ρ1 : Representation K (Multiplicative (DeckGroup g)) V1) :
    actualCohomologyLine (K := K) (V0 := V0) (V1 := V1) n0 n1 ≃ₗ[K]
      actualCohomologyLine (K := K)
        (V0 := (a : DeckGroup g) → linearCharacterSector g ρ0 (scalarDeckCharacter K g a))
        (V1 := (a : DeckGroup g) → linearCharacterSector g ρ1 (scalarDeckCharacter K g a))
        n0 n1 :=
  actualCohomologyLineComparison n0 n1 (characterDecomposition g ρ0)
    (characterDecomposition g ρ1)

end DerivedCharacterLineComparison

end ArithCoh.Parshin.PrymCommonCover
