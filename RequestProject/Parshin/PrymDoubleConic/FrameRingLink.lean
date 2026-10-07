import RequestProject.Parshin.PrymDoubleConic.Overlap
import RequestProject.Parshin.PrymDoubleConic.Frames

/-!
Actual graded-piece restrictions of the proved coordinate-ring overlap.
The coordinate-ring naturality diagrams and uniqueness are established
before computing their matrices. The residue factor from Frames then
produces the Hodge and quadratic frame matrices. Relative adjunction and
the geometric direct-image identification are separate standard inputs.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators
open MvPolynomial

namespace ArithCoh.Parshin.PrymDoubleConic

variable {R : Type*} [CommRing R]

def finiteQuadraticBasisPolynomials : Fin 6 → MvPolynomial (Fin 4) R :=
  ![X 0 ^ 2, X 0 * X 1, X 1 ^ 2, X 1 * X 2, X 2 ^ 2, X 3]

def infinityQuadraticBasisPolynomials : Fin 6 → MvPolynomial (Fin 3) R :=
  ![X 0 ^ 2, X 0 * X 1, X 1 ^ 2, X 1 * X 2, X 2 ^ 2, X 0 * X 2]

theorem finiteQuadraticBasis_ring (s : R) (j : Fin 6) :
    weightedQuadraticCoordinateRingMap s (weightedQuadraticBasis s j) =
      Ideal.Quotient.mk (weightedPencilIdeal s) (finiteQuadraticBasisPolynomials j) := by
  change Ideal.Quotient.mk (weightedPencilIdeal s)
      (rawQuadraticPolynomial (quadraticSection (Pi.basisFun R (Fin 6) j))) = _
  apply congrArg (Ideal.Quotient.mk (weightedPencilIdeal s))
  fin_cases j <;>
    simp [rawQuadraticPolynomial, Fintype.linearCombination_apply,
      quadraticSection, Pi.basisFun_apply, quadraticExponents,
      finiteQuadraticBasisPolynomials, Fin.sum_univ_succ, monomial_add_single,
      ← MvPolynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def]

theorem infinityQuadraticBasis_ring (r : R) (j : Fin 6) :
    infinityQuadraticCoordinateRingMap r (infinityQuadraticBasis r j) =
      Ideal.Quotient.mk (infinityPencilIdeal r) (infinityQuadraticBasisPolynomials j) := by
  change Ideal.Quotient.mk (infinityPencilIdeal r)
      (infinityQuadraticPolynomialEquiv (R := R) (Pi.basisFun R (Fin 6) j)).1 = _
  apply congrArg (Ideal.Quotient.mk (infinityPencilIdeal r))
  fin_cases j <;>
    simp [infinityQuadraticPolynomialEquiv, enumeratedWeightedMonomialEquiv,
      enumeratedWeightedMonomialMap, Fintype.linearCombination_apply,
      Pi.basisFun_apply, infinityQuadraticExponents, infinityQuadraticBasisPolynomials,
      Fin.sum_univ_succ, monomial_add_single,
      ← MvPolynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def]

/-- These are the actual polynomial images under w=r*(XZ-Y²), in the
proved infinity quadratic piece. -/
def quadraticBasisOverlapImages (r : R) (j : Fin 6) : InfinityQuadraticPiece r :=
  if j = 5 then r • (infinityQuadraticBasis r 5 - infinityQuadraticBasis r 2)
  else infinityQuadraticBasis r j

def quadraticPieceOverlapMap (s r : R) :
    WeightedQuadraticPiece s →ₗ[R] InfinityQuadraticPiece r :=
  (weightedQuadraticBasis s).constr R (quadraticBasisOverlapImages r)

@[simp] theorem quadraticPieceOverlapMap_basis (s r : R) (j : Fin 6) :
    quadraticPieceOverlapMap s r (weightedQuadraticBasis s j) =
      quadraticBasisOverlapImages r j := by
  exact (weightedQuadraticBasis s).constr_basis R (quadraticBasisOverlapImages r) j

/-- Naturality with the actual ring overlap proves that this map is its
restriction to the actual coordinate-ring degree-two pieces. -/
theorem quadraticPieceOverlapMap_ring (s r : R) (hsr : s*r=1) :
    (infinityQuadraticCoordinateRingMap r).comp (quadraticPieceOverlapMap s r) =
      (finiteToInfinity s r hsr).toLinearMap.comp (weightedQuadraticCoordinateRingMap s) := by
  apply (weightedQuadraticBasis s).ext
  intro j
  change infinityQuadraticCoordinateRingMap r
      (quadraticPieceOverlapMap s r (weightedQuadraticBasis s j)) =
    finiteToInfinity s r hsr
      (weightedQuadraticCoordinateRingMap s (weightedQuadraticBasis s j))
  rw [quadraticPieceOverlapMap_basis, finiteQuadraticBasis_ring]
  fin_cases j <;>
    simp [quadraticBasisOverlapImages, infinityQuadraticBasis_ring,
      finiteQuadraticBasisPolynomials, infinityQuadraticBasisPolynomials,
      finiteToInfinityPolynomial, infinityChartConic, infinityChartVariable,
      Algebra.smul_def]

theorem quadraticPieceOverlapMap_unique (s r : R) (hsr : s*r=1)
    (g : WeightedQuadraticPiece s →ₗ[R] InfinityQuadraticPiece r)
    (hg : (infinityQuadraticCoordinateRingMap r).comp g =
      (finiteToInfinity s r hsr).toLinearMap.comp (weightedQuadraticCoordinateRingMap s)) :
    g = quadraticPieceOverlapMap s r := by
  apply LinearMap.ext
  intro x
  apply infinityQuadraticCoordinateRingMap_injective r
  exact (LinearMap.congr_fun hg x).trans
    (LinearMap.congr_fun (quadraticPieceOverlapMap_ring s r hsr) x).symm

/-- Matrix of the proved actual piece map; no matrix is supplied as input. -/
def quadraticPolynomialTransitionMatrix (s r : R) : Matrix (Fin 6) (Fin 6) R :=
  LinearMap.toMatrix (weightedQuadraticBasis s) (infinityQuadraticBasis r)
    (quadraticPieceOverlapMap s r)

theorem quadraticPolynomialTransitionMatrix_entry (s r : R) (i j : Fin 6) :
    quadraticPolynomialTransitionMatrix s r i j =
      if j = 5 then r * (if i = 5 then 1 else 0) - r * (if i = 2 then 1 else 0)
      else if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [quadraticPolynomialTransitionMatrix, LinearMap.toMatrix_apply,
      quadraticPieceOverlapMap_basis, quadraticBasisOverlapImages,
      Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.sub_apply, smul_eq_mul]

theorem quadraticPolynomialTransitionMatrix_det (s r : R) :
    (quadraticPolynomialTransitionMatrix s r).det = r := by
  have hu : (quadraticPolynomialTransitionMatrix s r).BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [quadraticPolynomialTransitionMatrix_entry]
  rw [Matrix.det_of_upperTriangular hu]
  simp [quadraticPolynomialTransitionMatrix_entry]

/-- The residue square scales the actual polynomial matrix to the
explicit frame matrix from Frames. -/
theorem quadraticPolynomialTransitionMatrix_residue (s r : R) :
    (r^2) • quadraticPolynomialTransitionMatrix s r = quadraticFrameTransition r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticPolynomialTransitionMatrix_entry, quadraticFrameTransition,
      Matrix.smul_apply, smul_eq_mul, Matrix.cons_val_two] <;> ring

theorem quadraticPieceOverlapMap_residue_matrix (s r : R) :
    LinearMap.toMatrix (weightedQuadraticBasis s) (infinityQuadraticBasis r)
      ((r^2) • quadraticPieceOverlapMap s r) = quadraticFrameTransition r := by
  rw [map_smul]
  exact quadraticPolynomialTransitionMatrix_residue s r

theorem quadraticPieceOverlapMap_residue_det (s r : R) :
    (LinearMap.toMatrix (weightedQuadraticBasis s) (infinityQuadraticBasis r)
      ((r^2) • quadraticPieceOverlapMap s r)).det = r^13 := by
  rw [quadraticPieceOverlapMap_residue_matrix]
  exact quadraticFrameTransition_det r

section InfinityLinearPiece

def infinityLinearExponents : Fin 3 → (Fin 3 →₀ ℕ) := fun i => Finsupp.single i 1

theorem infinityLinearExponents_weight (i : Fin 3) :
    Finsupp.weight infinityWeights (infinityLinearExponents i) = 1 := by
  simp [infinityLinearExponents, infinityWeights, Finsupp.weight_single]

theorem infinityLinearExponents_injective : Function.Injective infinityLinearExponents := by
  intro i j hij
  have h0 := congrArg (fun d => d 0) hij
  have h1 := congrArg (fun d => d 1) hij
  have h2 := congrArg (fun d => d 2) hij
  fin_cases i <;> fin_cases j <;>
    simp [infinityLinearExponents] at h0 h1 h2 <;> simp_all

theorem infinityLinearExponents_exhaust (d : Fin 3 →₀ ℕ)
    (hd : Finsupp.weight infinityWeights d = 1) : ∃ i : Fin 3, d = infinityLinearExponents i := by
  rw [infinity_weight_formula] at hd
  have hc : (d 0=1 ∧ d 1=0 ∧ d 2=0) ∨
      (d 0=0 ∧ d 1=1 ∧ d 2=0) ∨ (d 0=0 ∧ d 1=0 ∧ d 2=1) := by omega
  rcases hc with h | h | h
  · exact ⟨0, by ext i; fin_cases i <;> simp_all [infinityLinearExponents]⟩
  · exact ⟨1, by ext i; fin_cases i <;> simp_all [infinityLinearExponents]⟩
  · exact ⟨2, by ext i; fin_cases i <;> simp_all [infinityLinearExponents]⟩

abbrev InfinityLinearPiece := weightedHomogeneousSubmodule R infinityWeights 1

def infinityLinearPolynomialEquiv : (Fin 3 → R) ≃ₗ[R] InfinityLinearPiece (R := R) :=
  enumeratedWeightedMonomialEquiv infinityWeights 1 infinityLinearExponents
    infinityLinearExponents_weight infinityLinearExponents_injective infinityLinearExponents_exhaust

def infinityLinearBasis : Module.Basis (Fin 3) R (InfinityLinearPiece (R := R)) :=
  (Pi.basisFun R (Fin 3)).map infinityLinearPolynomialEquiv

def infinityLinearCoordinateRingMap (r : R) :
    InfinityLinearPiece (R := R) →ₗ[R] InfinityPencilRing r :=
  (Ideal.Quotient.mkₐ R (infinityPencilIdeal r)).toLinearMap.comp
    (weightedHomogeneousSubmodule R infinityWeights 1).subtype

/-- No relation from the quartic ideal is present in degree one, so this
really embeds as the degree-one piece of the actual infinity ring. -/
theorem infinityLinearCoordinateRingMap_injective (r : R) :
    Function.Injective (infinityLinearCoordinateRingMap r) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff (LinearMap.ker (infinityLinearCoordinateRingMap r))).mpr
  intro z hz
  apply Subtype.ext
  have hI : z.1 ∈ infinityPencilIdeal r := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact hz
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hI
  calc
    z.1 = weightedHomogeneousComponent infinityWeights 1 z.1 :=
      z.2.weightedHomogeneousComponent_same.symm
    _ = weightedHomogeneousComponent infinityWeights 1 (a * infinityEquation r) :=
      congrArg _ ha.symm
    _ = 0 := lower_degree_product_projection infinityWeights
      (infinityEquation_homogeneous r) (by decide) a

theorem finiteLinearBasis_ring (s : R) (j : Fin 3) :
    weightedLinearCoordinateRingMap s (weightedLinearBasis s j) =
      finiteChartVariable s (Fin.castSucc j) := by
  change Ideal.Quotient.mk (weightedPencilIdeal s)
      (finiteLinearPolynomialEquiv (R := R) (Pi.basisFun R (Fin 3) j)).1 = _
  fin_cases j <;>
    simp [finiteLinearPolynomialEquiv, enumeratedWeightedMonomialEquiv,
      enumeratedWeightedMonomialMap, Fintype.linearCombination_apply,
      Pi.basisFun_apply, linearExponents, finiteChartVariable, Fin.sum_univ_succ,
      ← MvPolynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def]

theorem infinityLinearBasis_ring (r : R) (j : Fin 3) :
    infinityLinearCoordinateRingMap r (infinityLinearBasis (R := R) j) =
      infinityChartVariable r j := by
  change Ideal.Quotient.mk (infinityPencilIdeal r)
      (infinityLinearPolynomialEquiv (R := R) (Pi.basisFun R (Fin 3) j)).1 = _
  fin_cases j <;>
    simp [infinityLinearPolynomialEquiv, enumeratedWeightedMonomialEquiv,
      enumeratedWeightedMonomialMap, Fintype.linearCombination_apply,
      Pi.basisFun_apply, infinityLinearExponents, infinityChartVariable, Fin.sum_univ_succ,
      ← MvPolynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def]

def linearPieceOverlapMap (s : R) :
    WeightedLinearPiece s →ₗ[R] InfinityLinearPiece (R := R) :=
  (weightedLinearBasis s).constr R (infinityLinearBasis (R := R))

@[simp] theorem linearPieceOverlapMap_basis (s : R) (j : Fin 3) :
    linearPieceOverlapMap s (weightedLinearBasis s j) = infinityLinearBasis j := by
  exact (weightedLinearBasis s).constr_basis R infinityLinearBasis j

theorem linearPieceOverlapMap_ring (s r : R) (hsr : s*r=1) :
    (infinityLinearCoordinateRingMap r).comp (linearPieceOverlapMap s) =
      (finiteToInfinity s r hsr).toLinearMap.comp (weightedLinearCoordinateRingMap s) := by
  apply (weightedLinearBasis s).ext
  intro j
  change infinityLinearCoordinateRingMap r
      (linearPieceOverlapMap s (weightedLinearBasis s j)) =
    finiteToInfinity s r hsr (weightedLinearCoordinateRingMap s (weightedLinearBasis s j))
  rw [linearPieceOverlapMap_basis, infinityLinearBasis_ring, finiteLinearBasis_ring,
    finiteToInfinity_infinity_variable]

theorem linearPieceOverlapMap_unique (s r : R) (hsr : s*r=1)
    (g : WeightedLinearPiece s →ₗ[R] InfinityLinearPiece (R := R))
    (hg : (infinityLinearCoordinateRingMap r).comp g =
      (finiteToInfinity s r hsr).toLinearMap.comp (weightedLinearCoordinateRingMap s)) :
    g = linearPieceOverlapMap s := by
  apply LinearMap.ext
  intro x
  apply infinityLinearCoordinateRingMap_injective r
  exact (LinearMap.congr_fun hg x).trans
    (LinearMap.congr_fun (linearPieceOverlapMap_ring s r hsr) x).symm

theorem linearPieceOverlapMap_matrix (s : R) :
    LinearMap.toMatrix (weightedLinearBasis s) (infinityLinearBasis (R := R))
      (linearPieceOverlapMap s) = (1 : Matrix (Fin 3) (Fin 3) R) := by
  ext i j
  simp [LinearMap.toMatrix_apply, linearPieceOverlapMap_basis,
    Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, eq_comm]

theorem linearPieceOverlapMap_residue_matrix (s r : R) :
    LinearMap.toMatrix (weightedLinearBasis s) (infinityLinearBasis (R := R))
      ((-r) • linearPieceOverlapMap s) = hodgeFrameTransition r := by
  rw [map_smul, linearPieceOverlapMap_matrix]
  rfl

theorem linearPieceOverlapMap_residue_det (s r : R) :
    (LinearMap.toMatrix (weightedLinearBasis s) (infinityLinearBasis (R := R))
      ((-r) • linearPieceOverlapMap s)).det = -r^3 := by
  rw [linearPieceOverlapMap_residue_matrix]
  exact hodgeFrameTransition_det r

end InfinityLinearPiece

end ArithCoh.Parshin.PrymDoubleConic
