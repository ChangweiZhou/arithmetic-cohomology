import ActualSelectedFactorStructure

/-!
# Weighted native determinant lines and the exact common tensor power

III Remark3.9.5(vii)(Ob3-1-1),(Ob3-2) uses positive integer powers clearing
rational weights. We apply that operation to ACTUAL tensor-packet determinants
over one fixed selected local field. A packet is written with its actual chosen
0-factor separated as `none`; all other factors remain number-field completions.
This is a reindexing of a genuinely marked finite tensor packet, not a replacement
arithmetic object. The common tensor power M is DERIVED as sum(weight*rank).

Remark3.1.1(iv)'s denominator clearing uses weight_v=product_{w≠v}N_w and
D=product_v N_v. We verify N_v*weight_v=D. The exact N_v still must be supplied
from the prescribed field-extension degrees/branch sets when assembling IUT's
complete direct-summand packet; arbitrary N's are not declared those source data.
This file neither constructs that full summand assembly nor extracts tensor roots.
-/

noncomputable section
universe u w
namespace Iut.SourceFaithful.ActualWeightedNativeDeterminant

open NumberField Module Iut.LocalConstruct
open Iut.SourceFaithful.ActualSelectedFactorStructure
open scoped nonZeroDivisors

variable {K : Type u} [Field K] [NumberField K]
variable (p : Nat.Primes) (w0 : FinitePlace K)
variable [hw0 : Fact (residueChar w0 = p)]
variable {V : Type w} [Fintype V] [DecidableEq V]
variable (n : V → ℕ) (tailPlace : ∀ v, Fin (n v) → Place K)

/-- Separate the ACTUAL chosen 0-factor, keeping every other local field factor. -/
def blockPlaces (v : V) : Option (Fin (n v)) → Place K :=
  fun x => x.elim (Place.finite w0) (tailPlace v)

abbrev NativeField := completionAt K w0
abbrev Block (v : V) := Tensor K (.finite p) (blockPlaces w0 n tailPlace v)

local instance : Algebra ℚ_[p] (NativeField w0) := padicAlgebra hw0.out
local instance : Algebra ℤ_[p] (NativeField w0) :=
  ((algebraMap ℚ_[p] (NativeField w0)).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

local instance : IsScalarTower ℤ_[p] ℚ_[p] (NativeField w0) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

abbrev NativeIntegers := integralClosure ℤ_[p] (NativeField w0)

local instance nativeIntegerFractionRing :
    IsFractionRing (NativeIntegers p w0) (NativeField w0) := by
  haveI := finite_padicAlgebra hw0.out
  exact integralClosure.isFractionRing_of_finite_extension ℚ_[p] (NativeField w0)

local instance blockIsOver (v : V) :
    Fact (IsOver K p (blockPlaces w0 n tailPlace v none)) :=
  ⟨(isOver_finite_iff p w0).2 hw0.out⟩

local instance blockAlgebra (v : V) : Algebra (NativeField w0) (Block p w0 n tailPlace v) :=
  selectedAlgebra p (blockPlaces w0 n tailPlace v) none

/-- The true selected-field rank of each ACTUAL block. -/
def blockDimension (v : V) : ℕ :=
  Module.finrank (NativeField w0) (Block p w0 n tailPlace v)

/-- The true relative determinant coefficient, before taking any numerical degree. -/
def blockCoefficient (v : V) (a : (Block p w0 n tailPlace v)ˣ) : (NativeField w0)ˣ :=
  Units.map (Algebra.norm (NativeField w0)) a

/-- The normalized local determinant line from the proved source-relative normalization. -/
def blockLine (v : V) (a : (Block p w0 n tailPlace v)ˣ) :
    FractionalIdeal (NativeIntegers p w0)⁰ (NativeField w0) :=
  FractionalIdeal.spanSingleton _ (blockCoefficient p w0 n tailPlace v a : NativeField w0)

/-- This principal line is the proved determinant of the ACTUAL hull divided by
its ACTUAL structure-sheaf determinant, rather than a separately assigned label. -/
theorem blockLine_eq_normalized (v : V) {m : ℕ}
    (b : Basis (Fin m) (NativeField w0) (Block p w0 n tailPlace v))
    (a : (Block p w0 n tailPlace v)ˣ) :
    blockLine p w0 n tailPlace v a =
      normalizedDeterminantIdeal p (blockPlaces w0 n tailPlace v) none b a := by
  exact (normalizedDeterminantIdeal_eq p (blockPlaces w0 n tailPlace v) none b a).symm

/-- Actual multiplication by a scalar of the SAME selected holomorphic field. -/
def blockScalar (v : V) (t : (NativeField w0)ˣ) : (Block p w0 n tailPlace v)ˣ :=
  Units.map (selectedEmbedding p (blockPlaces w0 n tailPlace v) none).toMonoidHom t

/-- Determinants of actual scalar-multiplied blocks carry the actual rank exponent. -/
theorem blockCoefficient_scalar (v : V) (t : (NativeField w0)ˣ)
    (a : (Block p w0 n tailPlace v)ˣ) :
    blockCoefficient p w0 n tailPlace v (blockScalar p w0 n tailPlace v t * a) =
      t ^ blockDimension p w0 n tailPlace v * blockCoefficient p w0 n tailPlace v a := by
  apply Units.ext
  change Algebra.norm (NativeField w0)
      (algebraMap (NativeField w0) (Block p w0 n tailPlace v) (t : NativeField w0) * a.val) = _
  rw [map_mul, Algebra.norm_algebraMap]
  rfl

/-- The exact integer denominator-clearing exponents of III Remark3.1.1(iv). -/
def clearingWeight (N : V → ℕ) (v : V) : ℕ := ∏ w ∈ Finset.univ.erase v, N w

def commonDenominator (N : V → ℕ) : ℕ := ∏ v, N v

theorem clearingWeight_correct (N : V → ℕ) (v : V) :
    N v * clearingWeight N v = commonDenominator N :=
  Finset.mul_prod_erase Finset.univ N (Finset.mem_univ v)

theorem clearingWeight_pos (N : V → ℕ) (hN : ∀ v, 0 < N v) (v : V) :
    0 < clearingWeight N v :=
  Finset.prod_pos (fun w _ => hN w)

/-- Weighted tensor product of the ACTUAL normalized native determinant line ideals. -/
def weightedLine (weight : V → ℕ) (a : ∀ v, (Block p w0 n tailPlace v)ˣ) :
    FractionalIdeal (NativeIntegers p w0)⁰ (NativeField w0) :=
  ∏ v, blockLine p w0 n tailPlace v (a v) ^ weight v

/-- The uniquely determined common power on a simultaneously tensored arithmetic line. -/
def commonTensorPower (weight : V → ℕ) : ℕ :=
  ∑ v, weight v * blockDimension p w0 n tailPlace v

/-- Principal determinant lines as an actual multiplicative arithmetic map. -/
def principalLineHom : (NativeField w0)ˣ →*
    FractionalIdeal (NativeIntegers p w0)⁰ (NativeField w0) where
  toFun t := FractionalIdeal.spanSingleton _ (t : NativeField w0)
  map_one' := FractionalIdeal.spanSingleton_one
  map_mul' x y := (FractionalIdeal.spanSingleton_mul_spanSingleton _ _).symm

/-- The full weighted determinant coefficient is kept before degree or unit quotient. -/
def weightedCoefficient (weight : V → ℕ) (a : ∀ v, (Block p w0 n tailPlace v)ˣ) :
    (NativeField w0)ˣ := ∏ v, blockCoefficient p w0 n tailPlace v (a v) ^ weight v

theorem weightedLine_eq (weight : V → ℕ) (a : ∀ v, (Block p w0 n tailPlace v)ˣ) :
    weightedLine p w0 n tailPlace weight a =
      principalLineHom p w0 (weightedCoefficient p w0 n tailPlace weight a) := by
  simp only [weightedLine, weightedCoefficient, map_prod, map_pow]
  rfl

/-- Scalar covariance derives the exact common M for the actual tensor product. -/
theorem weightedCoefficient_scalar (weight : V → ℕ) (t : (NativeField w0)ˣ)
    (a : ∀ v, (Block p w0 n tailPlace v)ˣ) :
    weightedCoefficient p w0 n tailPlace weight
        (fun v => blockScalar p w0 n tailPlace v t * a v) =
      t ^ commonTensorPower p w0 n tailPlace weight *
        weightedCoefficient p w0 n tailPlace weight a := by
  unfold weightedCoefficient
  calc
    (∏ v, blockCoefficient p w0 n tailPlace v
        (blockScalar p w0 n tailPlace v t * a v) ^ weight v) =
        ∏ v, (t ^ blockDimension p w0 n tailPlace v *
          blockCoefficient p w0 n tailPlace v (a v)) ^ weight v := by
      apply Finset.prod_congr rfl
      intro v _
      exact congrArg (fun x => x ^ weight v) (blockCoefficient_scalar p w0 n tailPlace v t (a v))
    _ = _ := by
      simp only [mul_pow, Finset.prod_mul_distrib]
      congr 1
      calc
        (∏ v, (t ^ blockDimension p w0 n tailPlace v) ^ weight v) =
            ∏ v, t ^ (weight v * blockDimension p w0 n tailPlace v) := by
          apply Finset.prod_congr rfl
          intro v _
          rw [← pow_mul, Nat.mul_comm]
        _ = _ := Finset.prod_pow_eq_pow_sum _ _ _

/-- The arithmetic tensor-power number is derived, not silently identified with1 or D. -/
theorem weightedLine_scalar (weight : V → ℕ) (t : (NativeField w0)ˣ)
    (a : ∀ v, (Block p w0 n tailPlace v)ˣ) :
    weightedLine p w0 n tailPlace weight (fun v => blockScalar p w0 n tailPlace v t * a v) =
      FractionalIdeal.spanSingleton (NativeIntegers p w0)⁰
        ((t : NativeField w0) ^ commonTensorPower p w0 n tailPlace weight) *
      weightedLine p w0 n tailPlace weight a := by
  calc
    _ = principalLineHom p w0
        (t ^ commonTensorPower p w0 n tailPlace weight *
          weightedCoefficient p w0 n tailPlace weight a) := by
      rw [weightedLine_eq, weightedCoefficient_scalar]
    _ = principalLineHom p w0 (t ^ commonTensorPower p w0 n tailPlace weight) *
        principalLineHom p w0 (weightedCoefficient p w0 n tailPlace weight a) :=
      (principalLineHom p w0).map_mul _ _
    _ = _ := by rw [← weightedLine_eq]; rfl

end Iut.SourceFaithful.ActualWeightedNativeDeterminant
