import ActualInitialThetaWeightedPower
import ActualInitialThetaWeightedArchLines
import Mathlib.Data.Nat.Factorial.Basic

/-!
# A derived global common multiple for the original determinant weights

III Remark3.1.1(ii)-(iv), pp94-97, and Remark3.9.5(vii)(Ob3-2), p132.
The source permits multiplicative enlargement of the determinant operation.
Here all local indices/degrees are the original D.V completions and full
place tuples. A single explicit bound from the two actual number-field
absolute degrees yields a positive integer divisible by EVERY original
finite-prime commonPower. It is a common clearing multiple, not an assertion
that the existing per-prime weights were already uniform. Actual enlarged
native determinant coefficients and their scalar-power law are proved below.
No original q comparison, full Kummer/Ind3 family, root system or stack twist
is assumed or supplied by these integer identities.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualSourceCommonNormalization
open NumberField Module Iut.LocalConstruct
open ActualInitialThetaSourcePacket ActualInitialThetaGaussianPilot
open ActualTautologicalLogFrobenioid ActualInitialThetaWeightedPower

/-- The ACTUAL completion rank is bounded by the degree of its number field,
using the image of a genuine global basis, not an e*f identification. -/
theorem completionRank_le_global {F : Type u} [Field F] [NumberField F]
    (p : Nat.Primes) (w : FinitePlace F) (hw : residueChar w = p) :
    letI := padicAlgebra hw
    Module.finrank ℚ_[p] (completionAt F w) ≤ Module.finrank ℚ F := by
  letI := padicAlgebra hw
  let b := Module.finBasis ℚ F
  let φ : (Fin (Module.finrank ℚ F) → ℚ_[p]) →ₗ[ℚ_[p]] completionAt F w :=
    Fintype.linearCombination ℚ_[p] (fun a => ((b a : F) : completionAt F w))
  have hs : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact span_range_finBasis_eq_top hw
  simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
      LinearMap.finrank_le_finrank_of_surjective hs

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes) (i : GaussianLabel D)

/-- Bound uses ONLY actual global field degrees; in particular no p or q-bound. -/
def arithmeticBound : ℕ := max (Module.finrank ℚ D.Kt)
  (max (Module.finrank ℚ (ModField D)) 2)

theorem arithmeticBound_two : 2 ≤ arithmeticBound D :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem baseRank_le (w : ModFiber D p) : baseRank D p w ≤ arithmeticBound D :=
  (completionRank_le_global p w.val w.property).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem modFiber_card_le_global :
    Fintype.card (ModFiber D p) ≤ Module.finrank ℚ (ModField D) := by
  classical
  rw [← sum_localDeg (K := ModField D) p p.property]
  calc
    Fintype.card (ModFiber D p) = ∑ _w : ModFiber D p, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun w _ => localDeg_pos w.val)

theorem modFiber_card_le : Fintype.card (ModFiber D p) ≤ arithmeticBound D :=
  (modFiber_card_le_global D p).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem selectedDegree_le (w : ModFiber D p) :
    selectedDegree D p w ≤ arithmeticBound D := by
  have hpos := baseRank_pos D p w
  have ht := chosenRank_tower D p w
  have hle : chosenRank D p w ≤ Module.finrank ℚ D.Kt :=
    completionRank_le_global p (D.V.sectFin w.val)
      ((Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w.val)).trans w.property)
  apply le_trans _ ((le_max_left _ _).trans (le_refl (arithmeticBound D)))
  nlinarith

theorem baseDegreeSum_le : baseDegreeSum D p ≤ arithmeticBound D ^ 2 := by
  classical
  calc
    _ ≤ ∑ _w : ModFiber D p, arithmeticBound D :=
      Finset.sum_le_sum (fun w _ => baseRank_le D p w)
    _ = Fintype.card (ModFiber D p) * arithmeticBound D := by simp
    _ ≤ arithmeticBound D * arithmeticBound D :=
      Nat.mul_le_mul_right _ (modFiber_card_le D p)
    _ = _ := (pow_two _).symm

theorem tuple_card_le : Fintype.card (SourceTuple D p i) ≤
    arithmeticBound D ^ (i.val + 2) := by
  simp only [SourceTuple, ActualSourceDeterminantWeights.PacketIndex, Fintype.card_pi,
    Label, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  exact Nat.pow_le_pow_left (modFiber_card_le D p) _

theorem normalizationDegree_le (t : SourceTuple D p i) :
    normalizationDegree D p i t ≤ arithmeticBound D ^ (i.val + 2) := by
  calc
    _ ≤ ∏ _a : Label D i, arithmeticBound D :=
      Finset.prod_le_prod (fun a _ => Nat.zero_le _)
        (fun a _ => selectedDegree_le D p (t a))
    _ = _ := by simp [Label]

theorem sourceDenominator_le :
    ActualSourceDeterminantWeights.sourceDenominator p (chosen D p i) ≤
      (arithmeticBound D ^ (i.val + 2)) ^ (arithmeticBound D ^ (i.val + 2)) := by
  classical
  calc
    _ ≤ ∏ _t : SourceTuple D p i, arithmeticBound D ^ (i.val + 2) :=
      Finset.prod_le_prod (fun t _ => Nat.zero_le _) (fun t _ => normalizationDegree_le D p i t)
    _ = (arithmeticBound D ^ (i.val + 2)) ^ Fintype.card (SourceTuple D p i) := by simp
    _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ (by have := arithmeticBound_two D; omega))
      (tuple_card_le D p i)

/-- p-INDEPENDENT arithmetic bound on the actual per-prime common power. -/
def finitePowerBound : ℕ :=
  (arithmeticBound D ^ (i.val + 2)) ^ (arithmeticBound D ^ (i.val + 2)) *
    (arithmeticBound D ^ 2) ^ (i.val + 1)

theorem commonPower_le : commonPower D p i ≤ finitePowerBound D i :=
  Nat.mul_le_mul (sourceDenominator_le D p i)
    (Nat.pow_le_pow_left (baseDegreeSum_le D p) _)

theorem commonPower_pos : 0 < commonPower D p i := by
  have hcard : Nonempty (ModFiber D p) := by
    by_contra h
    haveI : IsEmpty (ModFiber D p) := not_nonempty_iff.mp h
    have hs := sum_localDeg (K := ModField D) p p.property
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hs
    exact (Module.finrank_pos (R := ℚ) (M := ModField D)).ne' hs.symm
  let w : ModFiber D p := Classical.choice hcard
  have hs : 0 < baseDegreeSum D p := lt_of_lt_of_le (baseRank_pos D p w)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))
  exact Nat.mul_pos (ActualSourceDeterminantWeights.sourceDenominator_pos p (chosen D p i))
    (pow_pos hs _)

/-- ONE derived sufficiently divisible integer across ALL rational primes.
Its source meaning is a permitted multiplicative enlargement; it does not
assert the old local exponents equal one another. -/
def uniformM : ℕ := (2 * D.ℓ) * (finitePowerBound D i).factorial

theorem uniformM_pos : 0 < uniformM D i :=
  Nat.mul_pos (Nat.mul_pos (by decide) D.prime.ℓ_prime.pos) (Nat.factorial_pos _)

theorem commonPower_dvd_uniformM : commonPower D p i ∣ uniformM D i :=
  (Nat.dvd_factorial (commonPower_pos D p i) (commonPower_le D p i)).trans
    (dvd_mul_left _ _)

/-- The original 2ell Tate-root denominator is also retained in this SAME M. -/
theorem rootDenominator_dvd_uniformM : 2 * D.ℓ ∣ uniformM D i := dvd_mul_right _ _

/-- Clear genuine original Tate-root ambiguity at EVERY actual finite place.
This does not transport it through nonmultiplicative Ind2 or log-links. -/
theorem rootFiber_uniformM (htwo : Iut.TwoTorsionRational D) (w : FinitePlace D.Kt)
    {z : (completionAt D.Kt w)ˣ} (hz : z ∈ rootFiber D htwo w) :
    z ^ uniformM D i = qrootUnit D htwo w ^ uniformM D i := by
  obtain ⟨k, hk⟩ := rootDenominator_dvd_uniformM D i
  calc
    z ^ uniformM D i = (z ^ (2 * D.ℓ)) ^ k := by rw [hk, pow_mul]
    _ = (qrootUnit D htwo w ^ (2 * D.ℓ)) ^ k := congrArg (fun x => x ^ k) hz
    _ = _ := by
      simpa only [hk] using (pow_mul (qrootUnit D htwo w) (2 * D.ℓ) k).symm

/-- Keep all original root choices; their TRUE tensor Gaussian units have
identical M-th powers BEFORE applying additive isometries or taking hulls. -/
theorem gaussianUnit_uniformM (htwo : Iut.TwoTorsionRational D)
    (c : Label D i → Place D.Kt) [hc : ∀ a, Fact (IsOver D.Kt p (c a))]
    {z : (completionAt D.Kt (finPart D.Kt (c (distinguished D i))))ˣ}
    (hz : z ∈ rootFiber D htwo _) :
    gaussianUnit D p i c z ^ uniformM D i =
      gaussianUnit D p i c (qrootUnit D htwo _) ^ uniformM D i := by
  have ht := gaussianUnit_root_twist_pow D htwo p i c hz
  obtain ⟨k, hk⟩ := rootDenominator_dvd_uniformM D i
  have h := congrArg (fun x => x ^ k) ht
  rw [← pow_mul, ← hk, one_pow, div_pow] at h
  exact div_eq_one.mp h

/-- The enlargement factor is derived from the actual common power. -/
def enlargement : ℕ := uniformM D i / commonPower D p i

theorem commonPower_enlargement :
    commonPower D p i * enlargement D p i = uniformM D i :=
  Nat.mul_div_cancel' (commonPower_dvd_uniformM D p i)

/-- Exact common scalar exponent after ACTUAL local tensor-power enlargement. -/
theorem nativePower_enlarged (w : ModFiber D p) :
    selectedDegree D p w *
      (ActualInitialThetaWeightedDeterminant.nativePower D p i w * enlargement D p i) =
        uniformM D i := by
  rw [← Nat.mul_assoc, nativePower_common, commonPower_enlargement]

/-- This is the SAME native weighted coefficient, genuinely tensor-powered. -/
def enlargedCoefficient (L : NativeLogarithm p) (htwo : Iut.TwoTorsionRational D)
    (w : ModFiber D p) : (ActualInitialThetaWeightedDeterminant.NativeField D p w)ˣ :=
  ActualInitialThetaWeightedDeterminant.coefficient D p L htwo i w ^ enlargement D p i

/-- The enlargement preserves the proved actual native scalar covariance. -/
theorem enlargedCoefficient_scalar (L : NativeLogarithm p) (htwo : Iut.TwoTorsionRational D)
    (w : ModFiber D p)
    (s : (ActualInitialThetaWeightedDeterminant.NativeField D p w)ˣ) :
    ActualInitialThetaWeightedDeterminant.scalarCoefficient D p L htwo i w s ^
        enlargement D p i =
      s ^ (ActualInitialThetaWeightedDeterminant.nativePower D p i w * enlargement D p i) *
        enlargedCoefficient D p i L htwo w := by
  rw [ActualInitialThetaWeightedDeterminant.coefficient_scalar, mul_pow, ← pow_mul]
  rfl

namespace Arch
open ActualInitialThetaWeightedArch

local instance (v : InfinitePlace D.Kt) : Algebra ℝ v.Completion := realAlgebra D v
local instance (t : ArchTuple D i) : Algebra ℂ (ActualInitialThetaWeightedArch.Packet D i t) :=
  complexAlgebra D i t
local instance (t : ArchTuple D i) :
    Module.Finite ℂ (ActualInitialThetaWeightedArch.Packet D i t) :=
  ActualInitialThetaWeightedArch.packet_finite D i t
local instance (t : ArchTuple D i) :
    IsScalarTower ℝ ℂ (ActualInitialThetaWeightedArch.Packet D i t) :=
  IsScalarTower.of_algebraMap_eq (R := ℝ) (S := ℂ)
    (A := ActualInitialThetaWeightedArch.Packet D i t)
    (fun r => ((selectedComplexMap D i t).commutes r).symm)

/-- Each selected source completion is genuinely complex; its source relative
extension degree multiplied by the base place's multiplicity is2. -/
theorem sourceDegree_mul_mult (w : InfinitePlace (ModField D)) :
    ActualInitialThetaWeightedArchLines.sourceDegree D w * w.mult = 2 := by
  classical
  rw [ActualInitialThetaWeightedArchLines.sourceDegree_eq,
    ActualArchGlobalLocalization.archDegree_eq, InfinitePlace.mult]
  split_ifs <;> simp [Complex.finrank_real_complex]

/-- The rank uses the ACTUAL tensor of selected complex completions over R,
with its original label0 complex structure; it is not an assigned dimension. -/
theorem packetRank_eq (t : ArchTuple D i) :
    Module.finrank ℂ (ActualInitialThetaWeightedArch.Packet D i t) = 2 ^ (i.val + 1) := by
  let b := Basis.piTensorProduct (fun a : Label D i =>
    Complex.basisOneI.map (chartReal D (D.V.sectInf (t a))).symm.toLinearEquiv)
  have hr : Module.finrank ℝ (ActualInitialThetaWeightedArch.Packet D i t) = 2 ^ (i.val + 2) := by
    rw [Module.finrank_eq_card_basis b]
    simp [Label, Fintype.card_pi]
  have ht := Module.finrank_mul_finrank ℝ ℂ (ActualInitialThetaWeightedArch.Packet D i t)
  rw [Complex.finrank_real_complex, hr] at ht
  have he : 2 ^ (i.val + 2) = 2 * 2 ^ (i.val + 1) := by
    rw [show i.val + 2 = (i.val + 1) + 1 by omega, pow_succ, Nat.mul_comm]
  rw [he] at ht
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ht

theorem tupleDegree_factor (t : ArchTuple D i) :
    ActualInitialThetaWeightedArchLines.sourceNv D i t * (∏ a : Label D i, (t a).mult) =
      2 ^ (i.val + 2) := by
  rw [ActualInitialThetaWeightedArchLines.sourceNv, ← Finset.prod_mul_distrib]
  simp only [sourceDegree_mul_mult, Finset.prod_const, Finset.card_univ]
  simp [Label]

/-- Exact scalar power of the original weighted arch determinant family. -/
def nativePower (w : InfinitePlace (ModField D)) : ℕ :=
  ∑ s : ActualInitialThetaWeightedArchLines.Tail D i,
    ActualInitialThetaWeightedArchLines.sourceWeight D i
      (ActualInitialThetaWeightedArchLines.tuple D i w s) *
        Module.finrank ℂ (ActualInitialThetaWeightedArch.Packet D i
          (ActualInitialThetaWeightedArchLines.tuple D i w s))

/-- The arch common power contains the SAME absolute base-field degree. -/
def commonPower : ℕ := ActualInitialThetaWeightedArchLines.sourceDenominator D i *
  (Module.finrank ℚ (ModField D)) ^ (i.val + 1)

theorem weightedRank_cancel (w : InfinitePlace (ModField D))
    (s : ActualInitialThetaWeightedArchLines.Tail D i) :
    ActualInitialThetaWeightedArchLines.sourceDegree D w *
      (ActualInitialThetaWeightedArchLines.sourceWeight D i
        (ActualInitialThetaWeightedArchLines.tuple D i w s) *
          Module.finrank ℂ (ActualInitialThetaWeightedArch.Packet D i
            (ActualInitialThetaWeightedArchLines.tuple D i w s))) =
      ActualInitialThetaWeightedArchLines.sourceDenominator D i *
        ∏ a : Fin (i.val + 1), (s a).mult := by
  have ht := tupleDegree_factor D i (ActualInitialThetaWeightedArchLines.tuple D i w s)
  rw [Fin.prod_univ_succ] at ht
  simp only [ActualInitialThetaWeightedArchLines.tuple, Fin.cases_zero, Fin.cases_succ] at ht
  have hr := packetRank_eq D i (ActualInitialThetaWeightedArchLines.tuple D i w s)
  have hw := ActualInitialThetaWeightedArchLines.normalization_clears D i
    (ActualInitialThetaWeightedArchLines.tuple D i w s)
  have hd := sourceDegree_mul_mult D w
  apply Nat.eq_of_mul_eq_mul_left (InfinitePlace.mult_pos (w := w))
  calc
    _ = ActualInitialThetaWeightedArchLines.sourceWeight D i
        (ActualInitialThetaWeightedArchLines.tuple D i w s) *
          (2 * Module.finrank ℂ (ActualInitialThetaWeightedArch.Packet D i
            (ActualInitialThetaWeightedArchLines.tuple D i w s))) := by rw [← hd]; ring
    _ = ActualInitialThetaWeightedArchLines.sourceWeight D i
        (ActualInitialThetaWeightedArchLines.tuple D i w s) *
          (ActualInitialThetaWeightedArchLines.sourceNv D i
            (ActualInitialThetaWeightedArchLines.tuple D i w s) *
              (w.mult * ∏ a : Fin (i.val + 1), (s a).mult)) := by
      rw [hr, ht, show i.val + 2 = (i.val + 1) + 1 by omega, pow_succ]
      ring
    _ = _ := by
      rw [← mul_assoc, Nat.mul_comm _
        (ActualInitialThetaWeightedArchLines.sourceNv D i _), hw]
      ring

theorem nativePower_common (w : InfinitePlace (ModField D)) :
    ActualInitialThetaWeightedArchLines.sourceDegree D w * nativePower D i w = commonPower D i := by
  classical
  unfold nativePower commonPower
  rw [Finset.mul_sum]
  calc
    _ = ∑ s : ActualInitialThetaWeightedArchLines.Tail D i,
        ActualInitialThetaWeightedArchLines.sourceDenominator D i *
          ∏ a : Fin (i.val + 1), (s a).mult := by
      apply Finset.sum_congr rfl
      intro s _
      exact weightedRank_cancel D i w s
    _ = ActualInitialThetaWeightedArchLines.sourceDenominator D i *
        (∑ s : ActualInitialThetaWeightedArchLines.Tail D i,
          ∏ a : Fin (i.val + 1), (s a).mult) := (Finset.mul_sum _ _ _).symm
    _ = _ := by
      have hs := (Fintype.prod_sum (fun (_a : Fin (i.val + 1))
        (v : InfinitePlace (ModField D)) => v.mult)).symm
      rw [hs]
      simp only [InfinitePlace.sum_mult_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- No rational arch tensor power is inferred by cancellation. -/
theorem sourceDegree_dvd_common (w : InfinitePlace (ModField D)) :
    ActualInitialThetaWeightedArchLines.sourceDegree D w ∣ commonPower D i := by
  rw [← nativePower_common D i w]
  exact dvd_mul_right _ _

theorem places_card_le_global : Fintype.card (InfinitePlace (ModField D)) ≤
    Module.finrank ℚ (ModField D) := by
  classical
  rw [← InfinitePlace.sum_mult_eq]
  calc
    Fintype.card (InfinitePlace (ModField D)) =
        ∑ _w : InfinitePlace (ModField D), (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun w _ => InfinitePlace.mult_pos (w := w))

theorem sourceDegree_le (w : InfinitePlace (ModField D)) :
    ActualInitialThetaWeightedArchLines.sourceDegree D w ≤ arithmeticBound D := by
  have hd := sourceDegree_mul_mult D w
  have hm := InfinitePlace.mult_pos (w := w)
  have hb := arithmeticBound_two D
  nlinarith

theorem tuple_card_le : Fintype.card (ArchTuple D i) ≤
    arithmeticBound D ^ (i.val + 2) := by
  simp only [ArchTuple, Fintype.card_pi, Label, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ]
  exact Nat.pow_le_pow_left ((places_card_le_global D).trans
    ((le_max_left _ _).trans (le_max_right _ _))) _

theorem sourceNv_le (t : ArchTuple D i) :
    ActualInitialThetaWeightedArchLines.sourceNv D i t ≤ arithmeticBound D ^ (i.val + 2) := by
  calc
    _ ≤ ∏ _a : Label D i, arithmeticBound D :=
      Finset.prod_le_prod (fun a _ => Nat.zero_le _) (fun a _ => sourceDegree_le D (t a))
    _ = _ := by simp [Label]

theorem sourceDenominator_le : ActualInitialThetaWeightedArchLines.sourceDenominator D i ≤
    (arithmeticBound D ^ (i.val + 2)) ^ (arithmeticBound D ^ (i.val + 2)) := by
  classical
  calc
    _ ≤ ∏ _t : ArchTuple D i, arithmeticBound D ^ (i.val + 2) :=
      Finset.prod_le_prod (fun t _ => Nat.zero_le _) (fun t _ => sourceNv_le D i t)
    _ = (arithmeticBound D ^ (i.val + 2)) ^ Fintype.card (ArchTuple D i) := by simp
    _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ (by have := arithmeticBound_two D; omega))
      (tuple_card_le D i)

theorem commonPower_le : commonPower D i ≤ finitePowerBound D i := by
  apply Nat.mul_le_mul (sourceDenominator_le D i)
  apply Nat.pow_le_pow_left
  have hb : Module.finrank ℚ (ModField D) ≤ arithmeticBound D :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hs := arithmeticBound_two D
  nlinarith

theorem commonPower_pos : 0 < commonPower D i :=
  Nat.mul_pos (Finset.prod_pos (fun t _ => ActualInitialThetaWeightedArchLines.sourceNv_pos D i t))
    (pow_pos Module.finrank_pos _)

/-- The VERY SAME derived uniform integer clears the arch weights as well. -/
theorem commonPower_dvd_uniformM : commonPower D i ∣ uniformM D i :=
  (Nat.dvd_factorial (commonPower_pos D i) (commonPower_le D i)).trans
    (dvd_mul_left _ _)

def enlargement : ℕ := uniformM D i / commonPower D i

theorem commonPower_enlargement : commonPower D i * enlargement D i = uniformM D i :=
  Nat.mul_div_cancel' (commonPower_dvd_uniformM D i)

theorem nativePower_enlarged (w : InfinitePlace (ModField D)) :
    ActualInitialThetaWeightedArchLines.sourceDegree D w *
      (nativePower D i w * enlargement D i) = uniformM D i := by
  rw [← Nat.mul_assoc, nativePower_common, commonPower_enlargement]

/-- Genuine tensor power of the original native complex determinant coefficient. -/
def enlargedCoefficient (w : InfinitePlace (ModField D)) : ℂˣ :=
  ActualInitialThetaWeightedArchLines.coefficient D i w ^ enlargement D i

end Arch

namespace Conditional
/-- The ordinary local completion degree formula, stated with the ACTUAL
Qp scalar action. This is an explicit standard upstream input in the next
identities, not a new axiom and not a claimed kernel proof of that formula. -/
def FiniteCompletionDegreeFormula : Prop := ∀ (p : Nat.Primes) (w : ModFiber D p),
  letI := padicAlgebra w.property
  Module.finrank ℚ_[p] (completionAt (ModField D) w.val) = localDeg (ModField D) w.val

variable (hdegree : FiniteCompletionDegreeFormula D)
include hdegree

/-- EXACT global-degree normalization, conditional only on the displayed
ordinary local completion degree theorem, not on IUT compatibility. -/
theorem baseDegreeSum_eq_global : baseDegreeSum D p = Module.finrank ℚ (ModField D) := by
  unfold baseDegreeSum
  calc
    _ = ∑ w : ModFiber D p, localDeg (ModField D) w.val := by
      apply Finset.sum_congr rfl
      intro w _
      exact hdegree p w
    _ = _ := sum_localDeg p p.property

theorem commonPower_eq_global : ActualInitialThetaWeightedPower.commonPower D p i =
    ActualSourceDeterminantWeights.sourceDenominator p (chosen D p i) *
      Module.finrank ℚ (ModField D) ^ (i.val + 1) := by
  rw [ActualInitialThetaWeightedPower.commonPower, baseDegreeSum_eq_global D p hdegree]

/-- The source finite/arch formulas share the same global-degree factor.
Their N_E products still differ; common M comes from the PROVED enlargement. -/
theorem finite_arch_common_degree_factor :
    ActualInitialThetaWeightedPower.commonPower D p i *
        ActualInitialThetaWeightedArchLines.sourceDenominator D i =
      Arch.commonPower D i *
        ActualSourceDeterminantWeights.sourceDenominator p (chosen D p i) := by
  rw [commonPower_eq_global D p i hdegree, Arch.commonPower]
  ring

end Conditional
end Iut.SourceFaithful.ActualSourceCommonNormalization
