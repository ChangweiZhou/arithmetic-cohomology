import ActualOriginalQDeterminantRoots

/-!
# Unchanged source rho, actual common-M roots, and the original q component degree

No new q-degree, rho, or q^(1/d) split generator is selected. The coordinate
is computed by applying inverse native rho to an ACTUAL finite-stage M-root
of the normalized determinant of original qO. The equality to the source
r_v is proved below conditional only on the ordinary completion-degree
formula, explicitly separated from all source-Kummer/pilot identification.
These are bad-place COMPONENT statements; no global archimedean data are set0.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalQDeterminantLocalization
open NumberField Iut.Frobenioid Iut.LocalConstruct
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualInitialThetaWeightedPower (selectedDegree)
open ActualInitialThetaWeightedDeterminant (NativeField localField)
open ActualOriginalQDeterminantStructure ActualOriginalQDeterminantNative
open ActualOriginalQDeterminantRoots ActualSourceCommonRootNormalization
open ActualNativeLocalization ActualCompletionTower
open Frobenioid.ArithLineBundle'

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)
variable (w : ModFiber D p) (z : rootFiber D htwo (D.V.sectFin w.val))

local instance basePrime : Fact (residueChar w.val = p) := ⟨w.property⟩
local instance nativePrime : Fact (residueChar (D.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w.val)).trans w.property⟩
local instance nativeLiesOver : Fact (FinitePlace.LiesOver (D.V.sectFin w.val) w.val) :=
  ⟨D.V.sectFin_liesOver w.val⟩

/-- DERIVED inverse-rho coordinate of an actual formal-root field's native divisor. -/
def globalCoordinate (Y : RootStages D p htwo i w z) : ℝ :=
  (ActualQFrobenioidMarking.rootDivisor Y : ℝ) /
    nativeScale w.val (D.V.sectFin w.val)

/-- Native source rho has not been changed in order to obtain the marked local value. -/
theorem rho_unchanged (Y : RootStages D p htwo i w z) :
    nativeScale w.val (D.V.sectFin w.val) * globalCoordinate D p htwo i w z Y =
      (ActualQFrobenioidMarking.rootDivisor Y : ℝ) := by
  unfold globalCoordinate
  rw [← mul_div_assoc,mul_div_cancel_left₀ _
    (nativeScale_pos p w.val (D.V.sectFin w.val)).ne']

/-- The common-M relation cancels the RELATIVE extension degree, on actual q roots. -/
theorem globalCoordinate_eq (Y : RootStages D p htwo i w z) :
    globalCoordinate D p htwo i w z Y =
      -(ramIdx (ModField D) w.val : ℝ) * (qDivisor D p htwo w z : ℝ) := by
  have hd : (selectedDegree D p w : ℝ) ≠ 0 := by
    exact_mod_cast (localDegree_pos p w.val (D.V.sectFin w.val)).ne'
  have he : (ramIdx (ModField D) w.val : ℝ) ≠ 0 := by
    exact_mod_cast (ramIdx_pos w.val).ne'
  have hm : (processionM D : ℝ) ≠ 0 := by exact_mod_cast (processionM_pos D).ne'
  have hpower : (selectedDegree D p w : ℝ) * (exponent D p i w : ℝ) = processionM D := by
    exact_mod_cast exponent_degree D p i w
  rw [globalCoordinate,rootDivisor_value,nativeScale]
  change (-(exponent D p i w : ℝ) * (qDivisor D p htwo w z : ℝ)) /
    (processionM D : ℝ) / (1 / ((selectedDegree D p w : ℝ) * ramIdx (ModField D) w.val)) = _
  have hk : (exponent D p i w : ℝ) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hpower
    exact hm hpower.symm
  rw [← hpower]
  field_simp [hd,he,hk]
  <;> ring

/-- Neither actual finite root field nor an M-root choice changes the result. -/
theorem globalCoordinate_root_independent (Y Z : RootStages D p htwo i w z) :
    globalCoordinate D p htwo i w z Y = globalCoordinate D p htwo i w z Z := by
  rw [globalCoordinate_eq,globalCoordinate_eq]

/-- The actual original q mark is recovered as a RELATION, not replaced by a divided root. -/
theorem native_root_relation (Y : RootStages D p htwo i w z) :
    (selectedDegree D p w : ℝ) * (ActualQFrobenioidMarking.rootDivisor Y : ℝ) =
      -(qDivisor D p htwo w z : ℝ) := by
  have hd : (selectedDegree D p w : ℝ) ≠ 0 := by
    exact_mod_cast (localDegree_pos p w.val (D.V.sectFin w.val)).ne'
  have hm : (processionM D : ℝ) ≠ 0 := by exact_mod_cast (processionM_pos D).ne'
  have hpower : (selectedDegree D p w : ℝ) * (exponent D p i w : ℝ) = processionM D := by
    exact_mod_cast exponent_degree D p i w
  have hk : (exponent D p i w : ℝ) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hpower
    exact hm hpower.symm
  rw [rootDivisor_value,← hpower]
  field_simp [hd,hk]
  <;> ring

/-- This actual finite-place component uses the ordinary Fmod arithmetic-degree weight. -/
def arithmeticComponent (Y : RootStages D p htwo i w z) : ℝ :=
  globalCoordinate D p htwo i w z Y * Real.log (primeNorm w.val)

/-- Source III2.4.2(ii) bad-place r_v, on the original marked q-root divisor. -/
def sourceR : ℝ :=
  (ActualInitialThetaWeightedPower.baseRank D p w : ℝ) *
    (qDivisor D p htwo w z : ℝ) * Real.log (p : ℕ)

/-- The ordinary residue-degree/ramification arithmetic conversion is proved outright. -/
theorem ramification_logNorm :
    (ramIdx (ModField D) w.val : ℝ) * Real.log (primeNorm w.val) =
      (localDeg (ModField D) w.val : ℝ) * Real.log (p : ℕ) := by
  unfold primeNorm
  rw [Iut.absNorm_eq_pow_residueChar, Nat.cast_pow,Real.log_pow,w.property]
  unfold localDeg
  push_cast
  ring

/-- Exact signed degree, before invoking the separate standard completion-degree theorem. -/
theorem arithmeticComponent_ef (Y : RootStages D p htwo i w z) :
    arithmeticComponent D p htwo i w z Y =
      -(localDeg (ModField D) w.val : ℝ) *
        (qDivisor D p htwo w z : ℝ) * Real.log (p : ℕ) := by
  rw [arithmeticComponent,globalCoordinate_eq]
  calc
    _ = -((ramIdx (ModField D) w.val : ℝ) * Real.log (primeNorm w.val)) *
      (qDivisor D p htwo w z : ℝ) := by ring
    _ = _ := by rw [ramification_logNorm]; ring

/-- Conditional ONLY on the exact ordinary [Fmod_w:Qp]=e_w f_w theorem;
this is not a q/Theta comparison, source marking, or support assumption. -/
theorem arithmeticComponent_sourceR
    (hdegree : ActualSourceCommonNormalization.Conditional.FiniteCompletionDegreeFormula D)
    (Y : RootStages D p htwo i w z) :
    arithmeticComponent D p htwo i w z Y = -sourceR D p htwo w z := by
  rw [arithmeticComponent_ef]
  have hd := hdegree p w
  change ActualInitialThetaWeightedPower.baseRank D p w = localDeg (ModField D) w.val at hd
  rw [sourceR,hd]
  ring

end Iut.SourceFaithful.ActualOriginalQDeterminantLocalization
