import RequestProject.Parshin.PrymDoubleConic.FiniteChart

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
Additional degree-one finite and degree-two infinity chart producers.
This scratch suffix is intended to follow FiniteChart.lean after its first
compiler pass. It uses actual homogeneous polynomial submodules and their
intersections with the displayed coordinate-ring ideals.
-/

namespace ArithCoh.Parshin.PrymDoubleConic

noncomputable section
open scoped BigOperators
open MvPolynomial

variable {R : Type*} [CommRing R]

/-- A homogeneous relation of higher degree, even with an arbitrary
polynomial multiplier, contributes nothing to a lower degree piece. -/
theorem lower_degree_product_projection {σ : Type*} (w : σ → ℕ)
    {φ : MvPolynomial σ R} {k n : ℕ} (hφ : IsWeightedHomogeneous w φ n)
    (hkn : k < n) (a : MvPolynomial σ R) :
    weightedHomogeneousComponent w k (a * φ) = 0 := by
  classical
  induction a using MvPolynomial.induction_on' with
  | monomial d a =>
    exact ((isWeightedHomogeneous_monomial w d a rfl).mul hφ).weightedHomogeneousComponent_ne
      k (by omega)
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, add_zero]

section EnumeratedWeightedMonomials
variable {σ ι : Type*} [Fintype ι]
variable (w : σ → ℕ) (n : ℕ) (ex : ι → (σ →₀ ℕ))
    (hweight : ∀ i, Finsupp.weight w (ex i) = n)

/-- Coordinate map for a proved enumeration of all monomials of one degree. -/
def enumeratedWeightedMonomialMap :
    (ι → R) →ₗ[R] weightedHomogeneousSubmodule R w n :=
  (Fintype.linearCombination R (fun i => monomial (ex i) (1 : R))).codRestrict _ (by
    intro v
    change (∑ i : ι, v i • monomial (ex i) (1 : R)) ∈ weightedHomogeneousSubmodule R w n
    apply (weightedHomogeneousSubmodule R w n).sum_mem
    intro i hi
    exact (weightedHomogeneousSubmodule R w n).smul_mem (v i)
      (isWeightedHomogeneous_monomial w (ex i) 1 (hweight i)))

theorem enumeratedWeightedMonomialMap_coeff (hinj : Function.Injective ex)
    (v : ι → R) (i : ι) :
    coeff (ex i) (enumeratedWeightedMonomialMap w n ex hweight v).1 = v i := by
  classical
  simp only [enumeratedWeightedMonomialMap, LinearMap.codRestrict_apply,
    Fintype.linearCombination_apply, coeff_sum, coeff_smul, coeff_monomial]
  have he : ∀ j : ι, ex j = ex i ↔ j = i := fun j => hinj.eq_iff
  simp [he, eq_comm]

/-- Only weight, injectivity, and exhaustive monomial enumeration are
assumed; freeness of the homogeneous polynomial piece is derived. -/
def enumeratedWeightedMonomialEquiv (hinj : Function.Injective ex)
    (hexhaust : ∀ d : σ →₀ ℕ, Finsupp.weight w d = n → ∃ i, d = ex i) :
    (ι → R) ≃ₗ[R] weightedHomogeneousSubmodule R w n :=
  LinearEquiv.ofBijective (enumeratedWeightedMonomialMap w n ex hweight) (by
    constructor
    · intro v u h
      ext i
      simpa only [enumeratedWeightedMonomialMap_coeff w n ex hweight hinj] using
        congrArg (fun z : weightedHomogeneousSubmodule R w n => coeff (ex i) z.1) h
    · classical
      intro z
      let v : ι → R := fun i => coeff (ex i) z.1
      refine ⟨v, ?_⟩
      apply Subtype.ext
      apply MvPolynomial.ext
      intro d
      by_cases hd : Finsupp.weight w d = n
      · obtain ⟨i,rfl⟩ := hexhaust d hd
        exact enumeratedWeightedMonomialMap_coeff w n ex hweight hinj v i
      · have hz := z.2.coeff_eq_zero d hd
        change coeff d (∑ i, v i • monomial (ex i) 1) = coeff d z.1
        rw [hz]
        simp only [coeff_sum, coeff_smul, coeff_monomial]
        apply Finset.sum_eq_zero
        intro i hi
        have he : ex i ≠ d := by
          intro h
          exact hd (h ▸ hweight i)
        simp [he])

end EnumeratedWeightedMonomials

def linearExponents : Fin 3 → (Fin 4 →₀ ℕ) :=
  ![Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 2 1]

theorem linearExponents_weight (i : Fin 3) :
    Finsupp.weight chartWeights (linearExponents i) = 1 := by
  fin_cases i <;> simp [linearExponents, chartWeights, Finsupp.weight_single]

theorem linearExponents_injective : Function.Injective linearExponents := by
  intro i j hij
  have h0 := congrArg (fun d => d 0) hij
  have h1 := congrArg (fun d => d 1) hij
  have h2 := congrArg (fun d => d 2) hij
  fin_cases i <;> fin_cases j <;>
    simp [linearExponents, Finsupp.single_apply] at h0 h1 h2 <;> simp_all

theorem linearExponents_exhaust (d : Fin 4 →₀ ℕ)
    (hd : Finsupp.weight chartWeights d = 1) : ∃ i : Fin 3, d = linearExponents i := by
  rw [chart_weight_formula] at hd
  have hc : (d 0=1 ∧ d 1=0 ∧ d 2=0 ∧ d 3=0) ∨
      (d 0=0 ∧ d 1=1 ∧ d 2=0 ∧ d 3=0) ∨
      (d 0=0 ∧ d 1=0 ∧ d 2=1 ∧ d 3=0) := by omega
  rcases hc with h | h | h
  · exact ⟨0, by ext i; fin_cases i <;> simp_all [linearExponents]⟩
  · exact ⟨1, by ext i; fin_cases i <;> simp_all [linearExponents]⟩
  · exact ⟨2, by ext i; fin_cases i <;> simp_all [linearExponents]⟩

def finiteLinearPolynomialEquiv :
    (Fin 3 → R) ≃ₗ[R] weightedHomogeneousSubmodule R chartWeights 1 :=
  enumeratedWeightedMonomialEquiv chartWeights 1 linearExponents
    linearExponents_weight linearExponents_injective linearExponents_exhaust

def weightedLinearRelations (s : R) :
    Submodule R (weightedHomogeneousSubmodule R chartWeights 1) :=
  ((weightedPencilIdeal s).restrictScalars R).comap
    (weightedHomogeneousSubmodule R chartWeights 1).subtype

/-- Both displayed equations have degree greater than one. No relation
among X,Y,Z is added by their entire polynomial ideal. -/
theorem weightedLinearRelations_eq_bot (s : R) : weightedLinearRelations s = ⊥ := by
  apply (Submodule.eq_bot_iff (weightedLinearRelations s)).mpr
  intro z hz
  apply Subtype.ext
  have hI : z.1 ∈ weightedPencilIdeal s := hz
  obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp hI
  calc
    z.1 = weightedHomogeneousComponent chartWeights 1 z.1 :=
      z.2.weightedHomogeneousComponent_same.symm
    _ = weightedHomogeneousComponent chartWeights 1
        (a * quadraticEquation s + b * quarticEquation (R := R)) := congrArg _ hab.symm
    _ = 0 := by
      rw [map_add,
        lower_degree_product_projection chartWeights (quadraticEquation_homogeneous s)
          (by decide) a,
        lower_degree_product_projection chartWeights quarticEquation_homogeneous
          (by decide) b, add_zero]

abbrev WeightedLinearPiece (s : R) :=
  (weightedHomogeneousSubmodule R chartWeights 1) ⧸ weightedLinearRelations s

def weightedLinearPieceEquiv (s : R) : WeightedLinearPiece s ≃ₗ[R] (Fin 3 → R) :=
  ((weightedLinearRelations s).quotEquivOfEqBot (weightedLinearRelations_eq_bot s)).trans
    (finiteLinearPolynomialEquiv (R := R)).symm

/-- The actual degree-one coordinate-ring piece is free on X,Y,Z. -/
def weightedLinearBasis (s : R) : Module.Basis (Fin 3) R (WeightedLinearPiece s) :=
  (Pi.basisFun R (Fin 3)).map (weightedLinearPieceEquiv s).symm

def weightedLinearRingMap (s : R) :
    weightedHomogeneousSubmodule R chartWeights 1 →ₗ[R] WeightedPencilRing s :=
  (Ideal.Quotient.mkₐ R (weightedPencilIdeal s)).toLinearMap.comp
    (weightedHomogeneousSubmodule R chartWeights 1).subtype

theorem weightedLinearRingMap_kernel (s : R) :
    LinearMap.ker (weightedLinearRingMap s) = weightedLinearRelations s := by
  ext z
  change Ideal.Quotient.mk (weightedPencilIdeal s) z.1 = 0 ↔ z.1 ∈ weightedPencilIdeal s
  exact Ideal.Quotient.eq_zero_iff_mem

def weightedLinearCoordinateRingMap (s : R) :
    WeightedLinearPiece s →ₗ[R] WeightedPencilRing s :=
  (weightedLinearRelations s).liftQ (weightedLinearRingMap s)
    (by rw [weightedLinearRingMap_kernel])

theorem weightedLinearCoordinateRingMap_injective (s : R) :
    Function.Injective (weightedLinearCoordinateRingMap s) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot' _ _ (weightedLinearRingMap_kernel s).symm

section InfinityChart

def infinityWeights : Fin 3 → ℕ := fun _ => 1

def infinityConic : MvPolynomial (Fin 3) R := X 0 * X 2 - X 1 ^ 2

def infinityQuartic : MvPolynomial (Fin 3) R :=
  X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 + X 0 ^ 3 * X 1 +
    C 2 * (X 0 * X 1 * X 2 ^ 2) + C 3 * (X 1 * X 2 ^ 3) + X 1 ^ 3 * X 2

def infinityEquation (r : R) : MvPolynomial (Fin 3) R :=
  infinityQuartic - C (r^2) * infinityConic^2

/-- The infinity equation uses the very same ternary quartic as the
finite weighted chart; the variable renaming is explicit. -/
theorem infinityQuartic_rename :
    MvPolynomial.rename Fin.castSucc (infinityQuartic (R := R)) = pencilQuartic := by
  simp [infinityQuartic, pencilQuartic]

theorem infinityConic_rename :
    MvPolynomial.rename Fin.castSucc (infinityConic (R := R)) = quadraticEquation (0 : R) := by
  simp [infinityConic, quadraticEquation]

def infinityPencilIdeal (r : R) : Ideal (MvPolynomial (Fin 3) R) :=
  Ideal.span {infinityEquation r}

abbrev InfinityPencilRing (r : R) := MvPolynomial (Fin 3) R ⧸ infinityPencilIdeal r

theorem infinityEquation_homogeneous (r : R) :
    IsWeightedHomogeneous infinityWeights (infinityEquation r) 4 := by
  have h0 : IsWeightedHomogeneous infinityWeights (X 0 : MvPolynomial (Fin 3) R) 1 := by
    simpa [infinityWeights] using isWeightedHomogeneous_X (R := R) infinityWeights (0 : Fin 3)
  have h1 : IsWeightedHomogeneous infinityWeights (X 1 : MvPolynomial (Fin 3) R) 1 := by
    simpa [infinityWeights] using isWeightedHomogeneous_X (R := R) infinityWeights (1 : Fin 3)
  have h2 : IsWeightedHomogeneous infinityWeights (X 2 : MvPolynomial (Fin 3) R) 1 := by
    simpa [infinityWeights] using isWeightedHomogeneous_X (R := R) infinityWeights (2 : Fin 3)
  have hq : IsWeightedHomogeneous infinityWeights (infinityConic (R := R)) 2 :=
    (weightedHomogeneousSubmodule R infinityWeights 2).sub_mem
      (by simpa using h0.mul h2) (by simpa using h1.pow 2)
  have hf : IsWeightedHomogeneous infinityWeights (infinityQuartic (R := R)) 4 := by
    have h04 : IsWeightedHomogeneous infinityWeights (X 0 ^ 4 : MvPolynomial (Fin 3) R) 4 := by
      simpa using h0.pow 4
    have h14 : IsWeightedHomogeneous infinityWeights (X 1 ^ 4 : MvPolynomial (Fin 3) R) 4 := by
      simpa using h1.pow 4
    have h24 : IsWeightedHomogeneous infinityWeights (X 2 ^ 4 : MvPolynomial (Fin 3) R) 4 := by
      simpa using h2.pow 4
    have h31 : IsWeightedHomogeneous infinityWeights (X 0 ^ 3 * X 1 : MvPolynomial (Fin 3) R) 4 := by
      simpa using (h0.pow 3).mul h1
    have h112 : IsWeightedHomogeneous infinityWeights
        (C 2 * (X 0 * X 1 * X 2 ^ 2) : MvPolynomial (Fin 3) R) 4 := by
      simpa using ((h0.mul h1).mul (h2.pow 2)).C_mul (2 : R)
    have h13 : IsWeightedHomogeneous infinityWeights
        (C 3 * (X 1 * X 2 ^ 3) : MvPolynomial (Fin 3) R) 4 := by
      simpa using (h1.mul (h2.pow 3)).C_mul (3 : R)
    have h3z : IsWeightedHomogeneous infinityWeights
        (X 1 ^ 3 * X 2 : MvPolynomial (Fin 3) R) 4 := by
      simpa using (h1.pow 3).mul h2
    unfold infinityQuartic
    exact (((((h04.add h14).add h24).add h31).add h112).add h13).add h3z
  exact (weightedHomogeneousSubmodule R infinityWeights 4).sub_mem hf
    (by
      have hc : IsWeightedHomogeneous infinityWeights
          (C r : MvPolynomial (Fin 3) R) 0 := isWeightedHomogeneous_C infinityWeights r
      simpa using (hc.pow 2).mul (hq.pow 2))

def infinityQuadraticExponents : Fin 6 → (Fin 3 →₀ ℕ) :=
  ![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1,
    Finsupp.single 1 2, Finsupp.single 1 1 + Finsupp.single 2 1,
    Finsupp.single 2 2, Finsupp.single 0 1 + Finsupp.single 2 1]

theorem infinityQuadraticExponents_weight (i : Fin 6) :
    Finsupp.weight infinityWeights (infinityQuadraticExponents i) = 2 := by
  fin_cases i <;> simp [infinityQuadraticExponents, infinityWeights, map_add,
    Finsupp.weight_single]

theorem infinityQuadraticExponents_injective : Function.Injective infinityQuadraticExponents := by
  intro i j hij
  have h0 := congrArg (fun d => d 0) hij
  have h1 := congrArg (fun d => d 1) hij
  have h2 := congrArg (fun d => d 2) hij
  fin_cases i <;> fin_cases j <;>
    simp [infinityQuadraticExponents, Finsupp.single_apply] at h0 h1 h2 <;> simp_all

theorem infinity_weight_formula (d : Fin 3 →₀ ℕ) :
    Finsupp.weight infinityWeights d = d 0 + d 1 + d 2 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, infinityWeights, Fin.sum_univ_succ] <;> omega

theorem infinityQuadraticExponents_exhaust (d : Fin 3 →₀ ℕ)
    (hd : Finsupp.weight infinityWeights d = 2) : ∃ i : Fin 6, d = infinityQuadraticExponents i := by
  rw [infinity_weight_formula] at hd
  have hc : (d 0=2 ∧ d 1=0 ∧ d 2=0) ∨
      (d 0=1 ∧ d 1=1 ∧ d 2=0) ∨
      (d 0=0 ∧ d 1=2 ∧ d 2=0) ∨
      (d 0=0 ∧ d 1=1 ∧ d 2=1) ∨
      (d 0=0 ∧ d 1=0 ∧ d 2=2) ∨
      (d 0=1 ∧ d 1=0 ∧ d 2=1) := by omega
  rcases hc with h | h | h | h | h | h
  · exact ⟨0, by ext i; fin_cases i <;> simp_all [infinityQuadraticExponents]⟩
  · exact ⟨1, by ext i; fin_cases i <;> simp_all [infinityQuadraticExponents]⟩
  · exact ⟨2, by ext i; fin_cases i <;> simp_all [infinityQuadraticExponents]⟩
  · exact ⟨3, by ext i; fin_cases i <;> simp_all [infinityQuadraticExponents]⟩
  · exact ⟨4, by ext i; fin_cases i <;> simp_all [infinityQuadraticExponents]⟩
  · exact ⟨5, by ext i; fin_cases i <;> simp_all [infinityQuadraticExponents]⟩

def infinityQuadraticPolynomialEquiv :
    (Fin 6 → R) ≃ₗ[R] weightedHomogeneousSubmodule R infinityWeights 2 :=
  enumeratedWeightedMonomialEquiv infinityWeights 2 infinityQuadraticExponents
    infinityQuadraticExponents_weight infinityQuadraticExponents_injective
    infinityQuadraticExponents_exhaust

def infinityQuadraticRelations (r : R) :
    Submodule R (weightedHomogeneousSubmodule R infinityWeights 2) :=
  ((infinityPencilIdeal r).restrictScalars R).comap
    (weightedHomogeneousSubmodule R infinityWeights 2).subtype

/-- The infinity quartic ideal adds no quadratic relation, including at
r=0 and over arbitrary commutative coefficient rings. -/
theorem infinityQuadraticRelations_eq_bot (r : R) : infinityQuadraticRelations r = ⊥ := by
  apply (Submodule.eq_bot_iff (infinityQuadraticRelations r)).mpr
  intro z hz
  apply Subtype.ext
  have hI : z.1 ∈ infinityPencilIdeal r := hz
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hI
  calc
    z.1 = weightedHomogeneousComponent infinityWeights 2 z.1 :=
      z.2.weightedHomogeneousComponent_same.symm
    _ = weightedHomogeneousComponent infinityWeights 2 (a * infinityEquation r) :=
      congrArg _ ha.symm
    _ = 0 := lower_degree_product_projection infinityWeights
      (infinityEquation_homogeneous r) (by decide) a

abbrev InfinityQuadraticPiece (r : R) :=
  (weightedHomogeneousSubmodule R infinityWeights 2) ⧸ infinityQuadraticRelations r

def infinityQuadraticPieceEquiv (r : R) : InfinityQuadraticPiece r ≃ₗ[R] (Fin 6 → R) :=
  ((infinityQuadraticRelations r).quotEquivOfEqBot
    (infinityQuadraticRelations_eq_bot r)).trans (infinityQuadraticPolynomialEquiv (R := R)).symm

def infinityQuadraticBasis (r : R) : Module.Basis (Fin 6) R (InfinityQuadraticPiece r) :=
  (Pi.basisFun R (Fin 6)).map (infinityQuadraticPieceEquiv r).symm

def infinityQuadraticRingMap (r : R) :
    weightedHomogeneousSubmodule R infinityWeights 2 →ₗ[R] InfinityPencilRing r :=
  (Ideal.Quotient.mkₐ R (infinityPencilIdeal r)).toLinearMap.comp
    (weightedHomogeneousSubmodule R infinityWeights 2).subtype

theorem infinityQuadraticRingMap_kernel (r : R) :
    LinearMap.ker (infinityQuadraticRingMap r) = infinityQuadraticRelations r := by
  ext z
  change Ideal.Quotient.mk (infinityPencilIdeal r) z.1 = 0 ↔ z.1 ∈ infinityPencilIdeal r
  exact Ideal.Quotient.eq_zero_iff_mem

def infinityQuadraticCoordinateRingMap (r : R) :
    InfinityQuadraticPiece r →ₗ[R] InfinityPencilRing r :=
  (infinityQuadraticRelations r).liftQ (infinityQuadraticRingMap r)
    (by rw [infinityQuadraticRingMap_kernel])

theorem infinityQuadraticCoordinateRingMap_injective (r : R) :
    Function.Injective (infinityQuadraticCoordinateRingMap r) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot' _ _ (infinityQuadraticRingMap_kernel r).symm

end InfinityChart

end

end ArithCoh.Parshin.PrymDoubleConic
