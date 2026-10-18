import ActualInitialThetaWeightedGoodHull
import ActualInitialThetaWeightedIntegralNorm

/-!
# Cofinite-unit support of the ORIGINAL weighted Gaussian/Ind2 determinants

The support conclusion is derived from the original finite bad/ramified
locus, the proved native unramified shell theorem, and the actual least hull.
No finite-support field is added to the original family. The normalized
relative determinant is handled as a TRUE fractional ideal before its native
unit coefficient is embedded into the actual Galois Frobenioid.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedCofinite
open NumberField Module Iut.LocalConstruct Iut.Frobenioid
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualInitialThetaWeightedDeterminant
open ActualInitialThetaWeightedSupport ActualSelectedFactorStructure
open ActualLocalFieldRealization ActualInitialThetaWeightedIntegralNorm
open scoped Pointwise nonZeroDivisors

section Arithmetic
variable {K : Type u} [Field K] [NumberField K] {ι : Type} [Fintype ι]
variable (p : Nat.Primes) (c : ι → Place K) (j0 : ι)
variable [h0 : Fact (IsOver K p (c j0))]
local instance : Fact (residueChar (finPart K (c j0)) = p) := ⟨h0.out.residueChar_finPart⟩
local instance : Algebra ℚ_[p] (SelectedField c j0) := selectedPadicAlgebra p c j0
local instance : Algebra ℤ_[p] (SelectedField c j0) := selectedIntAlgebra p c j0
local instance : Algebra (SelectedField c j0) (ActualSelectedFactorStructure.Packet p c) :=
  selectedAlgebra p c j0
local instance : Module.Finite (SelectedField c j0) (ActualSelectedFactorStructure.Packet p c) :=
  selected_finite p c j0
local instance : IsFractionRing (SelectedIntegers p c j0) (SelectedField c j0) :=
  selectedIntegers_fractionRing p c j0
local instance : IsDedekindDomain (SelectedIntegers p c j0) :=
  selectedIntegers_dedekind p c j0

/-- Genuine stable maximal-order hulls have unit normalized determinant ideals. -/
theorem normalizedIdeal_one (a : (ActualSelectedFactorStructure.Packet p c)ˣ)
    (ha : (a : ActualSelectedFactorStructure.Packet p c) • integral p c = integral p c) :
    FractionalIdeal.spanSingleton (SelectedIntegers p c j0)⁰
      (relativeNorm p c j0 (a : ActualSelectedFactorStructure.Packet p c)) = 1 := by
  let b := Module.finBasis (SelectedField c j0) (ActualSelectedFactorStructure.Packet p c)
  have hL : nativeHullLattice p c j0 (a : ActualSelectedFactorStructure.Packet p c) =
      nativeIntegralLattice p c j0 := by
    apply SetLike.coe_injective
    rw [coe_nativeHullLattice, coe_nativeIntegralLattice]
    exact ha
  have hI : hullDeterminantIdeal p c j0 b (a : ActualSelectedFactorStructure.Packet p c) =
      structureDeterminantIdeal p c j0 b := by
    apply Subtype.ext
    change nativeDeterminantLattice p c j0 b (nativeHullLattice p c j0 _) =
      nativeDeterminantLattice p c j0 b (nativeIntegralLattice p c j0)
    rw [hL]
  rw [← normalizedDeterminantIdeal_eq p c j0 b,
    normalizedDeterminantIdeal, hI, div_self (structureDeterminantIdeal_ne_zero p c j0 b)]

/-- The native selected-field unit coefficient has ACTUAL closure norm1. -/
theorem coefficient_norm_one (a : (ActualSelectedFactorStructure.Packet p c)ˣ)
    (ha : (a : ActualSelectedFactorStructure.Packet p c) • integral p c = integral p c) :
    ‖(ActualHullFrobenioidObject.ambientCoefficient p c j0 a : PadicAlgCl p)‖ = 1 := by
  have hspan := normalizedIdeal_one p c j0 a ha
  rw [← FractionalIdeal.spanSingleton_one] at hspan
  obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hspan
  let un : (SelectedField c j0)ˣ :=
    Units.map (algebraMap (SelectedIntegers p c j0) (SelectedField c j0)).toMonoidHom u
  have hnu : ‖completionEmbedding p (finPart K (c j0)) (un : SelectedField c j0)‖ = 1 := by
    apply completion_unit_norm p (finPart K (c j0))
    · exact u.val.property
    · exact (u⁻¹).val.property
  have he : (un : SelectedField c j0) *
      relativeNorm p c j0 (a : ActualSelectedFactorStructure.Packet p c) = 1 := by
    exact hu
  have hn := congrArg (fun x : SelectedField c j0 =>
    ‖completionEmbedding p (finPart K (c j0)) x‖) he
  rw [map_mul, norm_mul, hnu, one_mul, map_one, norm_one] at hn
  exact hn
end Arithmetic

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes) (L : NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (QI : Iut.QPilotInputs D) (hp : (p : ℕ) ∉ exceptionalChars D QI)

local instance nativePrime (w : ModFiber D p) :
    Fact (residueChar (D.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w.val)).trans w.property⟩

include hp in
/-- Apply the integral determinant theorem to EVERY ORIGINAL source tuple. -/
theorem originalBlock_norm (w : ModFiber D p) (tail : Tail D p i) :
    ‖(ActualHullFrobenioidObject.ambientCoefficient p
      (places D p i (tuple D p i w tail)) (ActualInitialThetaGaussianHull.zeroLabel D i)
      (blockHull D p L htwo i w tail) : PadicAlgCl p)‖ = 1 :=
  coefficient_norm_one p _ _ _
    (ActualInitialThetaWeightedGoodHull.hull_eq_integral D p L htwo i QI hp _)

include hp in
/-- The SAME native weighted product, before mu, is a unit off the genuine exception set. -/
theorem originalWeighted_norm (w : ModFiber D p) :
    ‖(ambientCoefficient D p L htwo i w : PadicAlgCl p)‖ = 1 := by
  change ‖completionEmbedding p (D.V.sectFin w.val)
    (↑(∏ tail : Tail D p i, blockCoefficient D p L htwo i w tail ^ weight D p i w tail))‖ = 1
  simp only [Units.coe_prod, Units.val_pow_eq_pow_val, map_prod, map_pow, norm_prod, norm_pow]
  apply Finset.prod_eq_one
  intro tail _
  have h := originalBlock_norm D p L htwo i QI hp w tail
  change ‖completionEmbedding p (D.V.sectFin w.val)
    (blockCoefficient D p L htwo i w tail : NativeField D p w)‖ = 1 at h
  rw [h, one_pow]

include hp in
/-- Hence the actual local divisor vanishes, without changing the native coefficient. -/
theorem originalWeighted_divisor_zero (w : ModFiber D p) :
    divisor D p L htwo i w = 0 := by
  apply Subtype.ext
  change -(-Real.logb (p : ℝ) ‖(ambientCoefficient D p L htwo i w : PadicAlgCl p)‖) = 0
  rw [originalWeighted_norm D p L htwo i QI hp w, Real.logb_one, neg_zero, neg_zero]

variable (logs : ∀ p : Nat.Primes, NativeLogarithm p)

/-- The ORIGINAL all-prime local family has zero divisor off the proved finite set. -/
theorem allFinite_divisor_zero (w : FinitePlace (ModField D))
    (hw : residueChar w ∉ exceptionalChars D QI) :
    (allFiniteObject D logs htwo i w).α = 0 :=
  originalWeighted_divisor_zero D (ActualNonarchGlobalCollection.placePrime w)
    (logs (ActualNonarchGlobalCollection.placePrime w)) htwo i QI hw ⟨w, rfl⟩

include QI in
/-- Actual finite support, DERIVED for the original all-prime weighted family. -/
theorem allFinite_support :
    (Function.support (ActualNonarchGlobalCollection.divisorCoordinate D.V.sectFin
      (allFiniteObject D logs htwo i))).Finite := by
  apply (exceptionalPlaces_finite D QI).subset
  intro w hw
  by_contra hgood
  apply hw
  change ((allFiniteObject D logs htwo i w).α : ℝ) = 0
  rw [allFinite_divisor_zero D htwo i QI logs w hgood]
  rfl

end Iut.SourceFaithful.ActualInitialThetaWeightedCofinite
