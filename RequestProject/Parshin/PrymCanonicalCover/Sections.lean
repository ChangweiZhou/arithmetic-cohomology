import RequestProject.Parshin.PrymCanonicalCover.Coordinates
import RequestProject.Parshin.PrymCanonicalCover.Quadratic
import Mathlib.LinearAlgebra.Basis.Prod

/-!
Nine independent degree-two sections in the actual covering algebra, with
the complete product block law and the original Petri map as a factor.
The eigenspace action is the negative deck action appropriate to adjunction.
Identifying this polynomial module with H⁰ of the geometric dualizing sheaf
is not claimed: it requires the smooth Proj and adjunction realization.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymCanonicalCover
open PrymDoubleConic

variable {R : Type*} [CommRing R]

abbrev CoverCoefficientAlgebra (s : R) :=
  DoubleCover (WeightedPencilRing s) (finiteChartVariable s 3)

def coverCoefficientPresentation (s : R) :
    CoverCoordinateRing s ≃ₐ[R] CoverCoefficientAlgebra s :=
  (coverPresentationEquiv s).trans
    ((doubleCoverEquivAdjoinRoot (finiteChartVariable s 3)).restrictScalars R).symm

abbrev CoverSectionPiece (s : R) := WeightedLinearPiece s × WeightedQuadraticPiece s

def coverSectionBasis (s : R) :
    Module.Basis (Fin 3 ⊕ Fin 6) R (CoverSectionPiece s) :=
  (weightedLinearBasis s).prod (weightedQuadraticBasis s)

theorem coverSection_finrank [StrongRankCondition R] (s : R) :
    Module.finrank R (CoverSectionPiece s) = 9 := by
  rw [Module.finrank_eq_card_basis (coverSectionBasis s)]
  simp

/-- In the local adjunction coefficient convention, a base linear section
is multiplied by z, while a base quadratic section has even coefficient. -/
def coverSectionRingMap (s : R) : CoverSectionPiece s →ₗ[R] CoverCoefficientAlgebra s where
  toFun p := ⟨weightedQuadraticCoordinateRingMap s p.2,
    weightedLinearCoordinateRingMap s p.1⟩
  map_add' p q := by ext <;> simp
  map_smul' a p := by ext <;> simp

theorem coverSectionRingMap_injective (s : R) :
    Function.Injective (coverSectionRingMap s) := by
  intro p q hpq
  apply Prod.ext
  · apply weightedLinearCoordinateRingMap_injective s
    exact congrArg QuadraticAlgebra.im hpq
  · apply weightedQuadraticCoordinateRingMap_injective s
    exact congrArg QuadraticAlgebra.re hpq

/-- All nine generators embed into the actual (2,4) quotient via the
proved ring presentation, not just into a free formal coordinate module. -/
def coverSectionCoordinateMap (s : R) : CoverSectionPiece s →ₗ[R] CoverCoordinateRing s :=
  (coverCoefficientPresentation s).symm.toLinearMap.comp (coverSectionRingMap s)

theorem coverSectionCoordinateMap_injective (s : R) :
    Function.Injective (coverSectionCoordinateMap s) :=
  (coverCoefficientPresentation s).symm.injective.comp (coverSectionRingMap_injective s)

def coverSectionAction (s : R) : CoverSectionPiece s ≃ₗ[R] CoverSectionPiece s where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [add_comm]
  map_smul' a p := by simp

theorem coverSectionAction_ring (s : R) (p : CoverSectionPiece s) :
    coverSectionRingMap s (coverSectionAction s p) =
      differentialInvolution (finiteChartVariable s 3) (coverSectionRingMap s p) := by
  ext <;> simp [coverSectionAction, coverSectionRingMap, differentialInvolution]

theorem coverSection_fixed_iff (s : R) (hTwo : TwoRegular (WeightedPencilRing s))
    (p : CoverSectionPiece s) : coverSectionAction s p = p ↔ p.2 = 0 := by
  constructor
  · intro hp
    have h := differential_fixed_iff_re_zero (finiteChartVariable s 3) hTwo
      (coverSectionRingMap s p)
    have he : differentialInvolution (finiteChartVariable s 3)
        (coverSectionRingMap s p) = coverSectionRingMap s p := by
      rw [← coverSectionAction_ring, hp]
    apply weightedQuadraticCoordinateRingMap_injective s
    simpa [coverSectionRingMap] using h.mp he
  · intro hp
    apply Prod.ext <;> simp [coverSectionAction, hp]

theorem coverSection_anti_iff (s : R) (hTwo : TwoRegular (WeightedPencilRing s))
    (p : CoverSectionPiece s) : coverSectionAction s p = -p ↔ p.1 = 0 := by
  constructor
  · intro hp
    have he : weightedLinearCoordinateRingMap s p.1 =
        -weightedLinearCoordinateRingMap s p.1 := by
      have := congrArg (fun q : CoverSectionPiece s =>
        weightedLinearCoordinateRingMap s q.1) hp
      simpa [coverSectionAction] using this
    have hz : 2 * weightedLinearCoordinateRingMap s p.1 = 0 := by
      linear_combination he
    apply weightedLinearCoordinateRingMap_injective s
    simpa using hTwo _ hz
  · intro hp
    apply Prod.ext <;> simp [coverSectionAction, hp]

/-- The full multiplication law, including the mixed invariant/anti block.
This is multiplication in the actual finite-free algebra z²=w. -/
theorem coverSection_product_blocks (s : R) (p q : CoverSectionPiece s) :
    coverSectionRingMap s p * coverSectionRingMap s q =
      (⟨finiteChartVariable s 3 *
          (weightedLinearCoordinateRingMap s p.1 * weightedLinearCoordinateRingMap s q.1) +
          weightedQuadraticCoordinateRingMap s p.2 * weightedQuadraticCoordinateRingMap s q.2,
        weightedLinearCoordinateRingMap s p.1 * weightedQuadraticCoordinateRingMap s q.2 +
          weightedQuadraticCoordinateRingMap s p.2 * weightedLinearCoordinateRingMap s q.1⟩ :
          CoverCoefficientAlgebra s) := by
  ext <;> simp [coverSectionRingMap, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

def invariantProductMap (s : R) : QuadraticCoordinates R →ₗ[R] CoverCoefficientAlgebra s where
  toFun u := ⟨finiteChartVariable s 3 * weightedQuadraticCoordinateRingMap s
      (weightedQuadraticMultiplication s u), 0⟩
  map_add' u v := by ext <;> simp [mul_add]
  map_smul' a u := by
    ext <;> simp only [map_smul, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul]
    · simp only [Algebra.smul_def, RingHom.id_apply]
      ring
    · simp

def branchMultiply (s : R) : WeightedQuadraticPiece s →ₗ[R] CoverCoefficientAlgebra s where
  toFun u := ⟨finiteChartVariable s 3 * weightedQuadraticCoordinateRingMap s u, 0⟩
  map_add' u v := by ext <;> simp [mul_add]
  map_smul' a u := by ext <;> simp [Algebra.smul_def] <;> ring

/-- The original Petri multiplication is retained before multiplication
by the branch section. No determinant of the resulting rectangular map
is asserted to equal the original square Petri determinant. -/
theorem invariantProductMap_factorization (s : R) :
    invariantProductMap s = (branchMultiply s).comp (weightedQuadraticMultiplication s) := rfl

theorem invariantProductMap_basis (s : R) (j : Fin 6) :
    invariantProductMap s (Pi.basisFun R (Fin 6) j) =
      coverConstant (finiteChartVariable s 3)
        (finiteChartVariable s 3 * Ideal.Quotient.mk (weightedPencilIdeal s)
          (ordinaryQuadraticPolynomials j)) := by
  change (⟨finiteChartVariable s 3 * weightedQuadraticCoordinateRingMap s
    (weightedQuadraticMultiplication s (Pi.basisFun R (Fin 6) j)), 0⟩ :
    CoverCoefficientAlgebra s) = _
  rw [weightedQuadraticMultiplication_basis_ring]
  rfl

/-- The six columns are actual products of invariant generators zX,zY,zZ. -/
theorem invariantProductMap_actual_products (s : R) :
    (fun j => invariantProductMap s (Pi.basisFun R (Fin 6) j)) =
      let a := fun i : Fin 3 => invariantDifferentialCoefficient (finiteChartVariable s 3)
        (finiteChartVariable s (Fin.castSucc i))
      ![a 0 * a 0, a 0 * a 1, a 1 * a 1, a 1 * a 2, a 2 * a 2, a 0 * a 2] := by
  funext j
  rw [invariantProductMap_basis]
  fin_cases j <;>
    simp [invariantDifferentialCoefficient_product,
      ordinaryQuadraticPolynomials, finiteChartVariable, coverConstant, pow_two]

theorem invariantPetri_det (s : R) :
    (LinearMap.toMatrix (Pi.basisFun R (Fin 6)) (weightedQuadraticBasis s)
      (weightedQuadraticMultiplication s)).det = s := by
  rw [weightedQuadraticMultiplication_matrix]
  exact petriMatrix_det s

/-- The branch factor preserves kernels when the actual branch section
is regular. This regularity is explicit; it is not inferred from the
surjectivity of an unrelated multiplication map. -/
theorem branchMultiply_injective (s : R)
    (hRegular : Function.Injective (fun x : WeightedPencilRing s => finiteChartVariable s 3 * x)) :
    Function.Injective (branchMultiply s) := by
  intro a b h
  apply weightedQuadraticCoordinateRingMap_injective s
  apply hRegular
  exact congrArg QuadraticAlgebra.re h

theorem invariantProductMap_kernel (s : R)
    (hRegular : Function.Injective (fun x : WeightedPencilRing s => finiteChartVariable s 3 * x)) :
    LinearMap.ker (invariantProductMap s) = LinearMap.ker (weightedQuadraticMultiplication s) := by
  ext u
  change invariantProductMap s u = 0 ↔ weightedQuadraticMultiplication s u = 0
  change branchMultiply s (weightedQuadraticMultiplication s u) = 0 ↔ _
  constructor
  · intro h
    apply branchMultiply_injective s hRegular
    simpa using h
  · intro h
    rw [h, map_zero]

end ArithCoh.Parshin.PrymCanonicalCover
