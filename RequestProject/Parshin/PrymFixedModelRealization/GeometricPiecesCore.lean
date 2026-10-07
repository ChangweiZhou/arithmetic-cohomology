import RequestProject.Parshin.PrymDoubleConic.FrameRingLink
import RequestProject.RelativeCanonical.TensorLocalFrames

/-!
# Canonical section multiplication on the actual tensor square

This file constructs the map from sections of an actual coefficient sheaf
`ω` to sections of its actual sheaf tensor square. The map is the unit of
module-sheafification applied to pure tensors. In particular the second
coefficient sheaf is not an independently supplied symbol.

The subsequent geometric adapter takes the standard weighted-Proj Koszul
H⁰ comparison and residue-adjunction naturality as named foundational
inputs. It does not construct the stable weighted Proj family.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct BigOperators

namespace ArithCoh.Parshin.PrymFixedModelRealization

open ArithCoh.RelativeCanonical
open ArithCoh.Parshin.PrymDoubleConic

variable {X : Scheme.{0}} (ω : X.Modules) (W : X.Opens)

/-- Canonical map from the tensor product of sections to sections of the
actual tensor sheaf. No assertion that tensor commutes with H⁰ is made. -/
def sectionTensorMap :
    Γ(ω, W) ⊗[Γ(X, W)] Γ(ω, W) →ₗ[Γ(X, W)]
      Γ(sheafTensor ω ω, W) :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
    (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) ω.val ω.val)).app
      (op W)).hom

/-- Actual multiplication of two sections of `ω` into `ω ⊗ ω`. -/
def sectionProduct (a b : Γ(ω, W)) : Γ(sheafTensor ω ω, W) :=
  sectionTensorMap ω W (a ⊗ₜ[Γ(X, W)] b)

@[simp] theorem sectionProduct_add_left (a b c : Γ(ω, W)) :
    sectionProduct ω W (a + b) c =
      sectionProduct ω W a c + sectionProduct ω W b c := by
  simp [sectionProduct, TensorProduct.add_tmul]

@[simp] theorem sectionProduct_add_right (a b c : Γ(ω, W)) :
    sectionProduct ω W a (b + c) =
      sectionProduct ω W a b + sectionProduct ω W a c := by
  simp [sectionProduct, TensorProduct.tmul_add]

@[simp] theorem sectionProduct_smul_left (r : Γ(X, W)) (a b : Γ(ω, W)) :
    sectionProduct ω W (r • a) b = r • sectionProduct ω W a b := by
  unfold sectionProduct
  rw [← TensorProduct.smul_tmul', map_smul]

@[simp] theorem sectionProduct_smul_right (r : Γ(X, W)) (a b : Γ(ω, W)) :
    sectionProduct ω W a (r • b) = r • sectionProduct ω W a b := by
  simp [sectionProduct, TensorProduct.tmul_smul]

/-- The actual tensor square of an actual invertible coefficient sheaf
is again locally rank one. -/
theorem canonicalSquare_locallyRankOne (hω : LocallyRankOne ω) :
    LocallyRankOne (sheafTensor ω ω) :=
  sheafTensor_locallyRankOne ω ω hω hω

/-- Ordered ordinary quadratic monomials `X², XY, Y², YZ, Z², XZ`. -/
def quadraticMonomialPairs : Fin 6 → Fin 3 × Fin 3 :=
  ![(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (0, 2)]

/-- Standard weighted-Proj Koszul/adjunction comparison on an actual
scheme open. These are precise H⁰ comparison and polynomial-product
naturality inputs, rather than a prescribed matrix or determinant.

When applied to the pencil, `ω` must be identified with the actual relative
dualizing line by the accepted adjunction theorem. The standard relative
Proj/cohomology theorem supplies the two comparisons. -/
structure FiniteKoszulAdjunctionInput (s : Γ(X, W)) where
  locally_rank_one : LocallyRankOne ω
  linear : WeightedLinearPiece s ≃ₗ[Γ(X, W)] Γ(ω, W)
  quadratic : WeightedQuadraticPiece s ≃ₗ[Γ(X, W)] Γ(sheafTensor ω ω, W)
  product_natural : ∀ a b : Γ(ω, W),
    weightedQuadraticCoordinateRingMap s
      (quadratic.symm (sectionProduct ω W a b)) =
        weightedLinearCoordinateRingMap s (linear.symm a) *
          weightedLinearCoordinateRingMap s (linear.symm b)

namespace FiniteKoszulAdjunctionInput

variable {ω W} {s : Γ(X, W)} (A : FiniteKoszulAdjunctionInput ω W s)

/-- Basis of actual H⁰(ω), transported from the proved quotient piece. -/
def hodgeBasis : Module.Basis (Fin 3) Γ(X, W) Γ(ω, W) :=
  (weightedLinearBasis s).map A.linear

/-- Basis of actual H⁰(ω²), on the actual tensor square. -/
def bicanonicalBasis :
    Module.Basis (Fin 6) Γ(X, W) Γ(sheafTensor ω ω, W) :=
  (weightedQuadraticBasis s).map A.quadratic

/-- Six actual section products, not a supplied Petri matrix. -/
def quadraticMonomialMap :
    (Fin 6 → Γ(X, W)) →ₗ[Γ(X, W)] Γ(sheafTensor ω ω, W) :=
  (Pi.basisFun Γ(X, W) (Fin 6)).constr Γ(X, W) (fun j =>
    sectionProduct ω W (A.hodgeBasis (quadraticMonomialPairs j).1)
      (A.hodgeBasis (quadraticMonomialPairs j).2))

@[simp] theorem quadraticMonomialMap_basis (j : Fin 6) :
    A.quadraticMonomialMap (Pi.basisFun Γ(X, W) (Fin 6) j) =
      sectionProduct ω W (A.hodgeBasis (quadraticMonomialPairs j).1)
        (A.hodgeBasis (quadraticMonomialPairs j).2) :=
  (Pi.basisFun Γ(X, W) (Fin 6)).constr_basis Γ(X, W) _ j

/-- Naturality of Proj multiplication identifies the actual monomial
map with the frozen coordinate-ring multiplication. -/
theorem quadraticMonomialMap_coordinate :
    A.quadratic.symm.toLinearMap.comp A.quadraticMonomialMap =
      weightedQuadraticMultiplication s := by
  apply (Pi.basisFun Γ(X, W) (Fin 6)).ext
  intro j
  apply weightedQuadraticCoordinateRingMap_injective s
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    A.quadraticMonomialMap_basis, A.product_natural,
    weightedQuadraticMultiplication_basis_ring]
  simp only [hodgeBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_apply,
    finiteLinearBasis_ring]
  fin_cases j <;>
    simp [quadraticMonomialPairs, ordinaryQuadraticPolynomials,
      finiteChartVariable, map_mul, map_pow, pow_two]

/-- The actual section-product matrix follows from the ring comparison. -/
theorem quadraticMonomialMap_matrix :
    LinearMap.toMatrix (Pi.basisFun Γ(X, W) (Fin 6)) A.bicanonicalBasis
      A.quadraticMonomialMap = petriMatrix s := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (weightedQuadraticBasis s).repr
    (A.quadratic.symm (A.quadraticMonomialMap
      (Pi.basisFun Γ(X, W) (Fin 6) j))) i = _
  have h := LinearMap.congr_fun A.quadraticMonomialMap_coordinate
    (Pi.basisFun Γ(X, W) (Fin 6) j)
  change A.quadratic.symm (A.quadraticMonomialMap
    (Pi.basisFun Γ(X, W) (Fin 6) j)) = _ at h
  rw [h]
  simpa only [LinearMap.toMatrix_apply] using
    congrArg (fun M => M i j) (weightedQuadraticMultiplication_matrix s)

/-- Finite Petri coordinate of the actual multiplication determinant. -/
theorem quadraticMonomialMap_det :
    (LinearMap.toMatrix (Pi.basisFun Γ(X, W) (Fin 6)) A.bicanonicalBasis
      A.quadraticMonomialMap).det = s := by
  rw [A.quadraticMonomialMap_matrix]
  exact petriMatrix_det s

end FiniteKoszulAdjunctionInput

/-- Ordinary quartic Proj H⁰ comparison and its product naturality on the
infinity chart. Again the target is the actual tensor square of `ω`. -/
structure InfinityKoszulAdjunctionInput (r : Γ(X, W)) where
  locally_rank_one : LocallyRankOne ω
  linear : InfinityLinearPiece (R := Γ(X, W)) ≃ₗ[Γ(X, W)] Γ(ω, W)
  quadratic : InfinityQuadraticPiece r ≃ₗ[Γ(X, W)] Γ(sheafTensor ω ω, W)
  product_natural : ∀ a b : Γ(ω, W),
    infinityQuadraticCoordinateRingMap r
      (quadratic.symm (sectionProduct ω W a b)) =
        infinityLinearCoordinateRingMap r (linear.symm a) *
          infinityLinearCoordinateRingMap r (linear.symm b)

namespace InfinityKoszulAdjunctionInput

variable {ω W} {r : Γ(X, W)} (A : InfinityKoszulAdjunctionInput ω W r)

def hodgeBasis : Module.Basis (Fin 3) Γ(X, W) Γ(ω, W) :=
  (infinityLinearBasis (R := Γ(X, W))).map A.linear

def bicanonicalBasis :
    Module.Basis (Fin 6) Γ(X, W) Γ(sheafTensor ω ω, W) :=
  (infinityQuadraticBasis r).map A.quadratic

def quadraticMonomialMap :
    (Fin 6 → Γ(X, W)) →ₗ[Γ(X, W)] Γ(sheafTensor ω ω, W) :=
  (Pi.basisFun Γ(X, W) (Fin 6)).constr Γ(X, W) (fun j =>
    sectionProduct ω W (A.hodgeBasis (quadraticMonomialPairs j).1)
      (A.hodgeBasis (quadraticMonomialPairs j).2))

@[simp] theorem quadraticMonomialMap_basis (j : Fin 6) :
    A.quadraticMonomialMap (Pi.basisFun Γ(X, W) (Fin 6) j) =
      sectionProduct ω W (A.hodgeBasis (quadraticMonomialPairs j).1)
        (A.hodgeBasis (quadraticMonomialPairs j).2) :=
  (Pi.basisFun Γ(X, W) (Fin 6)).constr_basis Γ(X, W) _ j

/-- Every infinity quadratic is its corresponding actual canonical
product. Injectivity of the quartic-ring degree piece proves the claim. -/
theorem quadraticMonomialMap_basis_eq (j : Fin 6) :
    A.quadraticMonomialMap (Pi.basisFun Γ(X, W) (Fin 6) j) =
      A.bicanonicalBasis j := by
  apply A.quadratic.symm.injective
  apply infinityQuadraticCoordinateRingMap_injective r
  rw [A.quadraticMonomialMap_basis, A.product_natural]
  simp only [hodgeBasis, bicanonicalBasis, Module.Basis.map_apply,
    LinearEquiv.symm_apply_apply, infinityLinearBasis_ring,
    infinityQuadraticBasis_ring]
  fin_cases j <;>
    simp [quadraticMonomialPairs, infinityQuadraticBasisPolynomials,
      infinityChartVariable, map_mul, map_pow, pow_two]

theorem quadraticMonomialMap_matrix :
    LinearMap.toMatrix (Pi.basisFun Γ(X, W) (Fin 6)) A.bicanonicalBasis
      A.quadraticMonomialMap = (1 : Matrix (Fin 6) (Fin 6) Γ(X, W)) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  change A.bicanonicalBasis.repr
    (A.quadraticMonomialMap (Pi.basisFun Γ(X, W) (Fin 6) j)) i = _
  rw [A.quadraticMonomialMap_basis_eq]
  simp [Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, eq_comm]

/-- Infinity Petri coordinate of the actual multiplication determinant. -/
theorem quadraticMonomialMap_det :
    (LinearMap.toMatrix (Pi.basisFun Γ(X, W) (Fin 6)) A.bicanonicalBasis
      A.quadraticMonomialMap).det = 1 := by
  rw [A.quadraticMonomialMap_matrix, Matrix.det_one]

end InfinityKoszulAdjunctionInput

end ArithCoh.Parshin.PrymFixedModelRealization
