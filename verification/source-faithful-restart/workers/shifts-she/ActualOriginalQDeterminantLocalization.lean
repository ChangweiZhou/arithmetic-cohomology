import ActualOriginalQDeterminantRoots
import ActualOriginalQDeterminantTensorTwist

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
set_option backward.isDefEq.respectTransparency false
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
open Iut.Arakelov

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

/-- This actual finite-place component uses the ordinary Fmod arithmetic-degree weight. -/
def arithmeticComponent (Y : RootStages D p htwo i w z) : ℝ :=
  globalCoordinate D p htwo i w z Y * Real.log (primeNorm w.val)

/-- Source III2.4.2(ii) bad-place r_v, on the original marked q-root divisor. -/
def sourceR (_hw : Iut.IsBadK D (D.V.sectFin w.val)) : ℝ :=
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
    (hw : Iut.IsBadK D (D.V.sectFin w.val))
    (Y : RootStages D p htwo i w z) :
    arithmeticComponent D p htwo i w z Y = -sourceR D p htwo w z hw := by
  rw [arithmeticComponent_ef]
  have hd := hdegree p w
  change ActualInitialThetaWeightedPower.baseRank D p w = localDeg (ModField D) w.val at hd
  rw [sourceR,hd]
  ring

/-- ALL original procession capsules produce the same actual q exponent:
the common M and genuine selected0 local degree determine it uniquely. -/
theorem exponent_labels (j : GaussianLabel D) :
    exponent D p i w = exponent D p j w := by
  apply Nat.eq_of_mul_eq_mul_left (localDegree_pos p w.val (D.V.sectFin w.val))
  exact (exponent_degree D p i w).trans (exponent_degree D p j w).symm

/-- This is equality of computed native field coefficients, not just their degrees. -/
theorem coefficient_labels (j : GaussianLabel D) :
    coefficient D p htwo i w z = coefficient D p htwo j w z := by
  rw [coefficient_eq,coefficient_eq,exponent_labels D p i w j]

/-- The actual M-root/rho result likewise agrees over the WHOLE procession. -/
theorem globalCoordinate_labels (j : GaussianLabel D)
    (Y : RootStages D p htwo i w z) (Z : RootStages D p htwo j w z) :
    globalCoordinate D p htwo i w z Y = globalCoordinate D p htwo j w z Z := by
  rw [globalCoordinate_eq,globalCoordinate_eq]

local instance packetIntegerModule (t : ActualInitialThetaWeightedDeterminant.Tail D p i) :
    Module (NativeIntegers D p w) (ActualInitialThetaWeightedDeterminant.Block D p i w t) :=
  (ActualSelectedFactorStructure.selectedIntegerAlgebra p
    (places D p i (ActualInitialThetaWeightedDeterminant.tuple D p i w t))
    (ActualInitialThetaGaussianHull.zeroLabel D i)).toModule

local instance structureIntegerModule (t : ActualInitialThetaWeightedDeterminant.Tail D p i) :
    Module (NativeIntegers D p w) (structureLattice D p i w t) :=
  Submodule.module (structureLattice D p i w t)
local instance qLineIntegerModule :
    Module (NativeIntegers D p w) (ActualOriginalQDeterminantTensorTwist.qLine D p htwo w z) :=
  Submodule.module (ActualOriginalQDeterminantTensorTwist.qLine D p htwo w z)

/-- Formal M-root twists and original2ell-root twists are removed ONLY after
embedding the genuine finite-stage roots into their actual field-unit mu quotient. -/
theorem originalRoot_mu_compatible
    (z' : rootFiber D htwo (D.V.sectFin w.val))
    (Y : RootStages D p htwo i w z) (Z : RootStages D p htwo i w z') :
    ActualNativeQMonoid.ambientMuMap p
      (ActualQMarkingDiagram.stageAmbientUnits Y.extension Y.root) =
      ActualNativeQMonoid.ambientMuMap p
        (ActualQMarkingDiagram.stageAmbientUnits Z.extension Z.root) := by
  have ht := congrArg
    (Units.map (ActualLocalFieldRealization.completionImageEquiv p
      (D.V.sectFin w.val)).toMonoidHom)
    (coefficient_root_twist D p htwo i w z z')
  simp only [map_pow,map_div,map_one] at ht
  change (determinantField D p htwo i w z / determinantField D p htwo i w z') ^
    (2 * D.ℓ) = 1 at ht
  have hpow : determinantField D p htwo i w z ^ (2 * D.ℓ) =
      determinantField D p htwo i w z' ^ (2 * D.ℓ) := by
    rw [div_pow] at ht
    exact div_eq_one.mp ht
  have hfield : ((determinantField D p htwo i w z : localField D p w)⁻¹) ^ (2 * D.ℓ) =
      ((determinantField D p htwo i w z' : localField D p w)⁻¹) ^ (2 * D.ℓ) := by
    have h := congrArg (fun x : (localField D p w)ˣ => (x : localField D p w)) hpow
    simpa only [Units.val_pow_eq_pow_val,inv_pow] using congrArg Inv.inv h
  apply ActualNativeQMonoid.normalized_root_mu_eq p (processionM D * (2 * D.ℓ))
    (Nat.mul_pos (processionM_pos D) (Nat.mul_pos (by decide) D.prime.ℓ_prime.pos))
  rw [pow_mul _ (processionM D) (2 * D.ℓ),
    pow_mul _ (processionM D) (2 * D.ℓ),
    ActualQMarkingDiagram.ambient_root_equation Y.extension
    (processionM D) _ Y.root Y.root_pow,
    ActualQMarkingDiagram.ambient_root_equation Z.extension (processionM D) _ Z.root Z.root_pow,
    ← map_pow,← map_pow]
  simpa only [Units.val_inv_eq_inv_val] using
    congrArg (algebraMap (localField D p w) (PadicAlgCl p)) hfield

set_option synthInstance.maxHeartbeats 100000 in
-- The literal tensor diagram retains the native selected0 integer/module structures.
/-- The same original q-ideal tensor application, native root mark, unchanged
rho and signed source component. This does not assert the theta/U comparison. -/
theorem original_q_endpoint
    (hdegree : ActualSourceCommonNormalization.Conditional.FiniteCompletionDegreeFormula D)
    (hw : Iut.IsBadK D (D.V.sectFin w.val))
    (Y : RootStages D p htwo i w z) :
    (∀ t : ActualInitialThetaWeightedDeterminant.Tail D p i,
      LinearMap.range (ActualOriginalQDeterminantTensorTwist.twistMap D p htwo i w t z) =
        qTensorLattice D p htwo i w t z) ∧
    (processionM D • ActualQFrobenioidMarking.rootFunction Y =
      -(exponent D p i w • qSection D p htwo w z (ActualQFrobenioidMarking.rootOrbit Y))) ∧
    (nativeScale w.val (D.V.sectFin w.val) * globalCoordinate D p htwo i w z Y =
      (ActualQFrobenioidMarking.rootDivisor Y : ℝ)) ∧
    arithmeticComponent D p htwo i w z Y = -sourceR D p htwo w z hw :=
  ⟨(fun t => ActualOriginalQDeterminantTensorTwist.twistMap_range D p htwo i w t z),
    original_q_equation D p htwo i w z Y,rho_unchanged D p htwo i w z Y,
    arithmeticComponent_sourceR D p htwo i w z hdegree hw Y⟩

end Iut.SourceFaithful.ActualOriginalQDeterminantLocalization
