import RequestProject.Parshin.PrymCanonicalCover.Sections
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# The complete degree-two coordinate-ring piece

The nine section classes from `Sections` exhaust the image of all ordinary
homogeneous quadratic polynomials in the actual (2,4) coordinate quotient.
The tenth quadratic monomial XZ is eliminated by the proved relation
XZ = Y² + s z².  No dimension or exhaustiveness assumption is used.

The resulting basis is a basis of an actual coordinate-ring submodule.
Identifying it with a geometric canonical cohomology group still requires
Proj, adjunction, and the global geometric realization.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymCanonicalCover
open MvPolynomial PrymDoubleConic

variable {R : Type*} [CommRing R]

def coverWeights : Fin 4 → ℕ := fun _ => 1

def coverQuadraticExponents : Fin 10 → (Fin 4 →₀ ℕ) :=
  ![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1,
    Finsupp.single 1 2, Finsupp.single 1 1 + Finsupp.single 2 1,
    Finsupp.single 2 2, Finsupp.single 3 2,
    Finsupp.single 0 1 + Finsupp.single 3 1,
    Finsupp.single 1 1 + Finsupp.single 3 1,
    Finsupp.single 2 1 + Finsupp.single 3 1,
    Finsupp.single 0 1 + Finsupp.single 2 1]

theorem coverQuadraticExponents_weight (i : Fin 10) :
    Finsupp.weight coverWeights (coverQuadraticExponents i) = 2 := by
  fin_cases i <;> simp [coverQuadraticExponents, coverWeights, map_add,
    Finsupp.weight_single]

theorem coverQuadraticExponents_injective :
    Function.Injective coverQuadraticExponents := by
  intro i j hij
  have h0 := congrArg (fun d => d 0) hij
  have h1 := congrArg (fun d => d 1) hij
  have h2 := congrArg (fun d => d 2) hij
  have h3 := congrArg (fun d => d 3) hij
  fin_cases i <;> fin_cases j <;>
    simp [coverQuadraticExponents] at h0 h1 h2 h3 <;> simp_all

theorem cover_weight_formula (d : Fin 4 →₀ ℕ) :
    Finsupp.weight coverWeights d = d 0 + d 1 + d 2 + d 3 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, coverWeights,
    Fin.sum_univ_succ]
  omega

theorem coverQuadraticExponents_exhaust (d : Fin 4 →₀ ℕ)
    (hd : Finsupp.weight coverWeights d = 2) :
    ∃ i : Fin 10, d = coverQuadraticExponents i := by
  rw [cover_weight_formula] at hd
  have hc :
      (d 0=2 ∧ d 1=0 ∧ d 2=0 ∧ d 3=0) ∨
      (d 0=1 ∧ d 1=1 ∧ d 2=0 ∧ d 3=0) ∨
      (d 0=0 ∧ d 1=2 ∧ d 2=0 ∧ d 3=0) ∨
      (d 0=0 ∧ d 1=1 ∧ d 2=1 ∧ d 3=0) ∨
      (d 0=0 ∧ d 1=0 ∧ d 2=2 ∧ d 3=0) ∨
      (d 0=0 ∧ d 1=0 ∧ d 2=0 ∧ d 3=2) ∨
      (d 0=1 ∧ d 1=0 ∧ d 2=0 ∧ d 3=1) ∨
      (d 0=0 ∧ d 1=1 ∧ d 2=0 ∧ d 3=1) ∨
      (d 0=0 ∧ d 1=0 ∧ d 2=1 ∧ d 3=1) ∨
      (d 0=1 ∧ d 1=0 ∧ d 2=1 ∧ d 3=0) := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, by ext i; fin_cases i <;> simp_all [coverQuadraticExponents]⟩
  · exact ⟨1, by ext i; fin_cases i <;> simp_all [coverQuadraticExponents]⟩
  · exact ⟨2, by ext i; fin_cases i <;> simp_all [coverQuadraticExponents]⟩
  · exact ⟨3, by ext i; fin_cases i <;> simp_all [coverQuadraticExponents]⟩
  · exact ⟨4, by ext i; fin_cases i <;> simp_all [coverQuadraticExponents]⟩
  · exact ⟨5, by ext i; fin_cases i <;> simp_all [coverQuadraticExponents]⟩
  · exact ⟨6, by ext i; fin_cases i <;> simp_all [coverQuadraticExponents]⟩
  · exact ⟨7, by ext i; fin_cases i <;> simp_all [coverQuadraticExponents]⟩
  · exact ⟨8, by ext i; fin_cases i <;> simp_all [coverQuadraticExponents]⟩
  · exact ⟨9, by ext i; fin_cases i <;> simp_all [coverQuadraticExponents]⟩

abbrev CoverQuadraticPolynomials (R : Type*) [CommRing R] :=
  weightedHomogeneousSubmodule R coverWeights 2

def coverQuadraticPolynomialEquiv : (Fin 10 → R) ≃ₗ[R] CoverQuadraticPolynomials R :=
  enumeratedWeightedMonomialEquiv coverWeights 2 coverQuadraticExponents
    coverQuadraticExponents_weight coverQuadraticExponents_injective
    coverQuadraticExponents_exhaust

def coverQuadraticPolynomialBasis : Module.Basis (Fin 10) R (CoverQuadraticPolynomials R) :=
  (Pi.basisFun R (Fin 10)).map coverQuadraticPolynomialEquiv

def coverQuadraticPolynomials : Fin 10 → MvPolynomial (Fin 4) R :=
  ![X 0 ^ 2, X 0 * X 1, X 1 ^ 2, X 1 * X 2, X 2 ^ 2, X 3 ^ 2,
    X 0 * X 3, X 1 * X 3, X 2 * X 3, X 0 * X 2]

theorem coverQuadraticPolynomialBasis_polynomial (i : Fin 10) :
    (coverQuadraticPolynomialBasis (R := R) i).1 = coverQuadraticPolynomials i := by
  change (enumeratedWeightedMonomialMap coverWeights 2 coverQuadraticExponents
    coverQuadraticExponents_weight (Pi.basisFun R (Fin 10) i)).1 = _
  fin_cases i <;>
    simp [enumeratedWeightedMonomialMap, Fintype.linearCombination_apply,
      Pi.basisFun_apply, coverQuadraticExponents, coverQuadraticPolynomials,
      Fin.sum_univ_succ, monomial_add_single,
      ← MvPolynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def]

/-- The literal image of ordinary homogeneous quadratic polynomials. -/
def coverDegreeTwoRingMap (s : R) :
    CoverQuadraticPolynomials R →ₗ[R] CoverCoordinateRing s :=
  (Ideal.Quotient.mkₐ R (coverIdeal s)).toLinearMap.comp
    (weightedHomogeneousSubmodule R coverWeights 2).subtype

abbrev CoverDegreeTwoPiece (s : R) := LinearMap.range (coverDegreeTwoRingMap s)

theorem coverCoefficientPresentation_symm_coefficients (s : R)
    (a b : WeightedPencilRing s) :
    (coverCoefficientPresentation s).symm
      (⟨a,b⟩ : CoverCoefficientAlgebra s) =
      baseToCover s a + baseToCover s b * coverVariable s 3 := by
  have hx : (⟨a,b⟩ : CoverCoefficientAlgebra s) =
      coverConstant (finiteChartVariable s 3) a +
        coverConstant (finiteChartVariable s 3) b * coverGenerator (finiteChartVariable s 3) := by
    ext <;> simp [coverConstant, coverGenerator]
  change fromExtension s (doubleCoverToQuotient (finiteChartVariable s 3) ⟨a,b⟩) = _
  rw [hx, map_add, map_mul, doubleCoverToQuotient_generator]
  have hc (c : WeightedPencilRing s) :
      doubleCoverToQuotient (finiteChartVariable s 3)
        (coverConstant (finiteChartVariable s 3) c) =
        AdjoinRoot.of (squarePolynomial s) c :=
    (doubleCoverToQuotient (finiteChartVariable s 3)).commutes c
  rw [hc a, hc b]
  rw [map_add, map_mul]
  change fromExtension s (AdjoinRoot.of (squarePolynomial s) a) +
      fromExtension s (AdjoinRoot.of (squarePolynomial s) b) *
        fromExtension s (extensionGenerator s) = _
  simp [fromExtension, extensionGenerator]

def coverSectionPolynomials : (Fin 3 ⊕ Fin 6) → MvPolynomial (Fin 4) R :=
  Sum.elim
    (fun i => X (Fin.castSucc i) * X 3)
    (fun j => ![X 0 ^ 2, X 0 * X 1, X 1 ^ 2, X 1 * X 2, X 2 ^ 2, X 3 ^ 2] j)

theorem coverSectionCoordinateMap_basis_polynomial (s : R) (j : Fin 3 ⊕ Fin 6) :
    coverSectionCoordinateMap s (coverSectionBasis s j) =
      Ideal.Quotient.mk (coverIdeal s) (coverSectionPolynomials j) := by
  cases j with
  | inl i =>
    change (coverCoefficientPresentation s).symm
      (coverSectionRingMap s (coverSectionBasis s (Sum.inl i))) = _
    have hb : coverSectionRingMap s (coverSectionBasis s (Sum.inl i)) =
        (⟨0, finiteChartVariable s (Fin.castSucc i)⟩ : CoverCoefficientAlgebra s) := by
      simp [coverSectionRingMap, coverSectionBasis, Module.Basis.prod_apply,
        finiteLinearBasis_ring]
    rw [hb, coverCoefficientPresentation_symm_coefficients]
    fin_cases i <;>
      simp [baseToCover_variable, coverSectionPolynomials, coverVariable]
  | inr i =>
    change (coverCoefficientPresentation s).symm
      (coverSectionRingMap s (coverSectionBasis s (Sum.inr i))) = _
    have hb : coverSectionRingMap s (coverSectionBasis s (Sum.inr i)) =
        (⟨Ideal.Quotient.mk (weightedPencilIdeal s) (finiteQuadraticBasisPolynomials i),0⟩ :
          CoverCoefficientAlgebra s) := by
      simp [coverSectionRingMap, coverSectionBasis, Module.Basis.prod_apply,
        finiteQuadraticBasis_ring]
    rw [hb, coverCoefficientPresentation_symm_coefficients]
    fin_cases i <;>
      simp [baseToCover, baseToCoverPolynomial, finiteQuadraticBasisPolynomials,
        coverSectionPolynomials, coverVariable]

theorem coverSectionPolynomials_homogeneous (j : Fin 3 ⊕ Fin 6) :
    IsWeightedHomogeneous coverWeights (coverSectionPolynomials (R := R) j) 2 := by
  have hX (i : Fin 4) : IsWeightedHomogeneous coverWeights (X i : MvPolynomial (Fin 4) R) 1 := by
    simpa [coverWeights] using isWeightedHomogeneous_X (R := R) coverWeights i
  cases j with
  | inl i => exact (hX _).mul (hX 3)
  | inr i =>
    fin_cases i <;> dsimp [coverSectionPolynomials]
    · simpa using (hX 0).pow 2
    · exact (hX 0).mul (hX 1)
    · simpa using (hX 1).pow 2
    · exact (hX 1).mul (hX 2)
    · simpa using (hX 2).pow 2
    · simpa using (hX 3).pow 2

def coverSectionPolynomialMap (s : R) :
    CoverSectionPiece s →ₗ[R] CoverQuadraticPolynomials R :=
  (coverSectionBasis s).constr R
    (fun j => ⟨coverSectionPolynomials j, coverSectionPolynomials_homogeneous j⟩)

/-- Every section class is represented by an actual homogeneous quadratic. -/
theorem coverSectionPolynomialMap_ring (s : R) :
    (coverDegreeTwoRingMap s).comp (coverSectionPolynomialMap s) =
      coverSectionCoordinateMap s := by
  apply (coverSectionBasis s).ext
  intro j
  rw [LinearMap.comp_apply, coverSectionPolynomialMap, Module.Basis.constr_basis,
    coverSectionCoordinateMap_basis_polynomial]
  rfl

theorem coverQuadraticPolynomialBasis_ring (s : R) (j : Fin 10) :
    coverDegreeTwoRingMap s (coverQuadraticPolynomialBasis j) =
      Ideal.Quotient.mk (coverIdeal s) (coverQuadraticPolynomials j) := by
  change Ideal.Quotient.mk (coverIdeal s) (coverQuadraticPolynomialBasis j).1 = _
  rw [coverQuadraticPolynomialBasis_polynomial]

/-- Each of the ten monomials maps into the nine-generator section range.
The only nontrivial elimination is the actual relation XZ = Y² + s z². -/
theorem coverQuadratic_basis_in_section_range (s : R) (j : Fin 10) :
    coverDegreeTwoRingMap s (coverQuadraticPolynomialBasis j) ∈
      LinearMap.range (coverSectionCoordinateMap s) := by
  rw [coverQuadraticPolynomialBasis_ring]
  fin_cases j
  · exact ⟨coverSectionBasis s (Sum.inr 0), by
      simp [coverSectionCoordinateMap_basis_polynomial, coverSectionPolynomials,
        coverQuadraticPolynomials]⟩
  · exact ⟨coverSectionBasis s (Sum.inr 1), by
      simp [coverSectionCoordinateMap_basis_polynomial, coverSectionPolynomials,
        coverQuadraticPolynomials]⟩
  · exact ⟨coverSectionBasis s (Sum.inr 2), by
      simp [coverSectionCoordinateMap_basis_polynomial, coverSectionPolynomials,
        coverQuadraticPolynomials]⟩
  · exact ⟨coverSectionBasis s (Sum.inr 3), by
      simp [coverSectionCoordinateMap_basis_polynomial, coverSectionPolynomials,
        coverQuadraticPolynomials]⟩
  · exact ⟨coverSectionBasis s (Sum.inr 4), by
      simp [coverSectionCoordinateMap_basis_polynomial, coverSectionPolynomials,
        coverQuadraticPolynomials]⟩
  · exact ⟨coverSectionBasis s (Sum.inr 5), by
      simp [coverSectionCoordinateMap_basis_polynomial, coverSectionPolynomials,
        coverQuadraticPolynomials]⟩
  · exact ⟨coverSectionBasis s (Sum.inl 0), by
      simp [coverSectionCoordinateMap_basis_polynomial, coverSectionPolynomials,
        coverQuadraticPolynomials]⟩
  · exact ⟨coverSectionBasis s (Sum.inl 1), by
      simp [coverSectionCoordinateMap_basis_polynomial, coverSectionPolynomials,
        coverQuadraticPolynomials]⟩
  · exact ⟨coverSectionBasis s (Sum.inl 2), by
      simp [coverSectionCoordinateMap_basis_polynomial, coverSectionPolynomials,
        coverQuadraticPolynomials]⟩
  · refine ⟨coverSectionBasis s (Sum.inr 2) + s • coverSectionBasis s (Sum.inr 5), ?_⟩
    simp only [map_add, map_smul, coverSectionCoordinateMap_basis_polynomial,
      coverSectionPolynomials, Sum.elim_inr, Matrix.cons_val_two]
    have hc := cover_conic_relation s
    change coverVariable s 1 ^ 2 + s • coverVariable s 3 ^ 2 =
      coverVariable s 0 * coverVariable s 2
    rw [Algebra.smul_def]
    linear_combination -hc

/-- Exhaustiveness is derived from the ten ordinary quadratic monomials
and the quotient relation; the result is not a supplied dimension premise. -/
theorem coverDegreeTwo_range_eq (s : R) :
    LinearMap.range (coverSectionCoordinateMap s) =
      LinearMap.range (coverDegreeTwoRingMap s) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨p,rfl⟩ := hz
    refine ⟨coverSectionPolynomialMap s p, ?_⟩
    exact LinearMap.congr_fun (coverSectionPolynomialMap_ring s) p
  · intro z hz
    obtain ⟨p,rfl⟩ := hz
    rw [← (coverQuadraticPolynomialBasis (R := R)).sum_repr p, map_sum]
    apply (LinearMap.range (coverSectionCoordinateMap s)).sum_mem
    intro j hj
    rw [map_smul]
    exact (LinearMap.range (coverSectionCoordinateMap s)).smul_mem _
      (coverQuadratic_basis_in_section_range s j)

/-- The original nine-dimensional module is now identified with the full
coordinate-ring degree-two piece, rather than merely embedded into it. -/
def coverDegreeTwoEquiv (s : R) : CoverSectionPiece s ≃ₗ[R] CoverDegreeTwoPiece s :=
  (LinearEquiv.ofInjective (coverSectionCoordinateMap s)
    (coverSectionCoordinateMap_injective s)).trans
    (LinearEquiv.ofEq _ _ (coverDegreeTwo_range_eq s))

def coverDegreeTwoBasis (s : R) :
    Module.Basis (Fin 3 ⊕ Fin 6) R (CoverDegreeTwoPiece s) :=
  (coverSectionBasis s).map (coverDegreeTwoEquiv s)

theorem coverDegreeTwoBasis_polynomial (s : R) (j : Fin 3 ⊕ Fin 6) :
    (coverDegreeTwoBasis s j : CoverCoordinateRing s) =
      Ideal.Quotient.mk (coverIdeal s) (coverSectionPolynomials j) := by
  simp [coverDegreeTwoBasis, coverDegreeTwoEquiv,
    coverSectionCoordinateMap_basis_polynomial]

theorem coverDegreeTwo_module_free (s : R) : Module.Free R (CoverDegreeTwoPiece s) :=
  Module.Free.of_basis (coverDegreeTwoBasis s)

theorem coverDegreeTwo_module_finite (s : R) : Module.Finite R (CoverDegreeTwoPiece s) :=
  Module.Finite.of_basis (coverDegreeTwoBasis s)

theorem coverDegreeTwo_finrank [StrongRankCondition R] (s : R) :
    Module.finrank R (CoverDegreeTwoPiece s) = 9 := by
  rw [Module.finrank_eq_card_basis (coverDegreeTwoBasis s)]
  simp

end ArithCoh.Parshin.PrymCanonicalCover
