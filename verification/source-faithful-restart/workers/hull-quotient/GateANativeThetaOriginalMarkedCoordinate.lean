import ActualOriginalThetaQEvaluationAnalytic
import ActualNativeTateBase

/-!
Source-only draft. A literal fixed-ell lift of the ORIGINAL marked Tate
representative, with no new root system. This is NOT an all-N Kummer choice.
Its square is the original evaluationUnit and its ell-th power is the original
doubleUnit. A formal/source-model point and marked tempered fibre comparison
must still be constructed; neither is inferred from the scalar identities.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate
open NumberField Iut.LocalConstruct
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints ActualOriginalThetaQEvaluationAnalytic
universe u
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)

/-- The fixed ORIGINAL ell-cover coordinate, not a freely chosen all-level root. -/
def fixedEllCoordinate (j : ℕ) : (K h27 D w)ˣ := tau ^ D.ℓ * z.val ^ j

include htau in
/-- It lies over the original marked Tate representative under squaring. -/
theorem fixedEllCoordinate_square (j : ℕ) :
    fixedEllCoordinate h27 D htwo w z tau j ^ 2 =
      evaluationUnit h27 D htwo w z j := by
  have hs : (tau ^ D.ℓ) ^ 2 = -1 := by
    rw [← pow_mul, Nat.mul_comm D.ℓ 2, pow_mul, htau]
    exact (ell_odd h27 D).neg_one_pow
  rw [fixedEllCoordinate, mul_pow, hs, evaluationUnit]
  rw [← pow_mul, Nat.mul_comm j 2]
  simp only [neg_mul, one_mul]

include htau in
/-- Its fixed ell-th power is exactly the original doubleUnit, including tau. -/
theorem fixedEllCoordinate_ell (j : ℕ) :
    fixedEllCoordinate h27 D htwo w z tau j ^ D.ℓ =
      doubleUnit h27 D htwo w z tau j := by
  have ht4 : tau ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, htau]
    simp
  obtain ⟨k, hk⟩ := ell_odd h27 D
  have he : D.ℓ * D.ℓ = 4 * (k * k + k) + 1 := by rw [hk]; ring
  have heq : (tau ^ D.ℓ) ^ D.ℓ = tau := by
    rw [← pow_mul, he, pow_add, pow_mul, ht4, one_pow, pow_one, one_mul]
  rw [fixedEllCoordinate, mul_pow, heq, doubleUnit, ← pow_mul, Nat.mul_comm j D.ℓ]

variable (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))

include hw hb in
/-- Root marks may differ by a root of unity; their original norms still agree. -/
theorem markedRoot_norm : ‖(z.val : K h27 D w)‖ = ‖Iut.qrootOf D (D.V.sectFin w)‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _)
    (Nat.mul_ne_zero (by decide : 2 ≠ 0) D.prime.ℓ_prime.ne_zero)).mp
  rw [← norm_pow, ← norm_pow]
  exact congrArg norm ((rootFiber_tate D htwo hb z.property).trans
    (Iut.qrootOf_spec D hb).symm)

/-- Literal chart -j for the fixed original source2ell parameter. -/
def fixedChartX (j : ℕ) : K h27 D w :=
  (fixedEllCoordinate h27 D htwo w z tau j : K h27 D w) /
    Iut.qrootOf D (D.V.sectFin w) ^ j

include htau hw hb in
/-- The integer bound is derived on the ORIGINAL local field, not an isometry. -/
theorem fixedChartX_norm (j : ℕ) :
    ‖fixedChartX h27 D htwo w z tau j‖ = 1 := by
  have ht : ‖(tau : K h27 D w)‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp
    rw [← norm_pow]
    have hh := congrArg (fun a : (K h27 D w)ˣ => (a : K h27 D w)) htau
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hh
    rw [hh, norm_neg, norm_one]
  have hr := markedRoot_norm h27 D htwo w z hw hb
  have hp : 0 < ‖Iut.qrootOf D (D.V.sectFin w)‖ := by
    rw [← hr]
    exact norm_pos_iff.mpr z.val.ne_zero
  rw [fixedChartX, fixedEllCoordinate, norm_div, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, norm_mul, norm_pow, norm_pow,
    ht, one_pow, one_mul, hr, norm_pow]
  exact div_self (pow_ne_zero j hp.ne')

/-- The second coordinate is forced by the actual ORIGINAL node relation. -/
def fixedChartY (j : ℕ) : K h27 D w :=
  Iut.qrootOf D (D.V.sectFin w) / fixedChartX h27 D htwo w z tau j

include htau hw hb in
theorem fixedChartY_norm (j : ℕ) :
    ‖fixedChartY h27 D htwo w z tau j‖ = ‖Iut.qrootOf D (D.V.sectFin w)‖ := by
  rw [fixedChartY, norm_div, fixedChartX_norm h27 D htwo w z tau htau hw hb, div_one]

include htau hw hb in
theorem fixedChartXY (j : ℕ) :
    fixedChartX h27 D htwo w z tau j * fixedChartY h27 D htwo w z tau j =
      Iut.qrootOf D (D.V.sectFin w) := by
  have hn : fixedChartX h27 D htwo w z tau j ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [fixedChartX_norm h27 D htwo w z tau htau hw hb]
    exact one_ne_zero
  exact mul_div_cancel₀ _ hn

/-- Actual source integer coordinate; the bound is a proved original norm bound. -/
def fixedChartIntegerX (j : ℕ) : ActualNativeTateBase.Integers D (D.V.sectFin w) :=
  ⟨fixedChartX h27 D htwo w z tau j,
    (ActualNativeTateBase.mem_integers_iff D (D.V.sectFin w) _).mpr
      (fixedChartX_norm h27 D htwo w z tau htau hw hb j).le⟩

def fixedChartIntegerY (j : ℕ) : ActualNativeTateBase.Integers D (D.V.sectFin w) :=
  ⟨fixedChartY h27 D htwo w z tau j,
    (ActualNativeTateBase.mem_integers_iff D (D.V.sectFin w) _).mpr (by
      rw [fixedChartY_norm h27 D htwo w z tau htau hw hb]
      exact (ActualNativeTateBase.qroot_norm_lt_one D (D.V.sectFin w) htwo hb).le)⟩

/-- This is an honest ORIGINAL node point over its original integer ring. -/
theorem fixedChartIntegerXY (j : ℕ) :
    fixedChartIntegerX h27 D htwo w z tau htau hw hb j *
      fixedChartIntegerY h27 D htwo w z tau htau hw hb j =
        ActualNativeTateBase.parameter D (D.V.sectFin w) htwo hb := by
  apply Subtype.ext
  exact fixedChartXY h27 D htwo w z tau htau hw hb j

end Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate.fixedEllCoordinate
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate.fixedEllCoordinate_square
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate.fixedEllCoordinate_ell
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate.markedRoot_norm
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate.fixedChartX
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate.fixedChartX_norm
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate.fixedChartY
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate.fixedChartY_norm
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate.fixedChartXY
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate.fixedChartIntegerX
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate.fixedChartIntegerY
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalMarkedCoordinate.fixedChartIntegerXY
