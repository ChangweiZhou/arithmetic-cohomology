import GateANativeThetaLaurentIntegralBounds
import GateAFiniteThetaDivisionSourceLift
import GateAFiniteThetaSourceProduct
import TateCurvesTheta.Theta.PuncturedProduct

/-! SOURCE ONLY. Literal pinned global pole-cleared families on the SAME
retained division parameter. Scalar series cover all original labels including
commonzero; no assertion places every label in coarse chart0 integrally.
No formal model/deck/marked-fibre comparison is supplied by this specialization. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalLaurentFamilies
open TateCurvesTheta NumberField Iut.LocalConstruct Filter Topology
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot ActualOriginalThetaQEvaluationPoints
open GateAFiniteThetaDivisionSourceLift GateANativeThetaOriginalMarkedCoordinate
open GateANativeThetaLaurentIntegralBounds GateAFiniteThetaSourceProduct
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w∈D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w)) (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

/-- Exact parameter of the completed COARSE node, not just its square relation. -/
theorem divisionParameter_q_coe :
    ((divisionSourceParameter h27 D htwo w hb).q : K h27 D w) =
      (Iut.qrootOf D (D.V.sectFin w))^D.ℓ := by
  change ((qrootUnit D htwo (D.V.sectFin w))^D.ℓ : K h27 D w) = _
  rw [Units.val_pow_eq_pow_val]
  rfl

def originalXcoeff : ℤ→K h27 D w :=
  (divisionSourceParameter h27 D htwo w hb).XThetaSqCoeff

def originalYcoeff : ℤ→K h27 D w :=
  (divisionSourceParameter h27 D htwo w hb).YThetaCubeCoeff

/-- Both endpoints are available even though1 and Q themselves lie on the cusp orbit. -/
theorem originalX_endpoints :
    Summable (originalXcoeff h27 D htwo w hb) ∧ Summable (fun n : ℤ =>
      originalXcoeff h27 D htwo w hb n *
        ((divisionSourceParameter h27 D htwo w hb).q : K h27 D w)^n) := by
  constructor
  · simpa only [Units.val_one,one_zpow,mul_one] using
      (divisionSourceParameter h27 D htwo w hb).summable_XThetaSqCoeff_mul_zpow (1 : (K h27 D w)ˣ)
  · exact (divisionSourceParameter h27 D htwo w hb).summable_XThetaSqCoeff_mul_zpow
      (divisionSourceParameter h27 D htwo w hb).q

theorem originalY_endpoints :
    Summable (originalYcoeff h27 D htwo w hb) ∧ Summable (fun n : ℤ =>
      originalYcoeff h27 D htwo w hb n *
        ((divisionSourceParameter h27 D htwo w hb).q : K h27 D w)^n) := by
  constructor
  · simpa only [Units.val_one,one_zpow,mul_one] using
      (divisionSourceParameter h27 D htwo w hb).summable_YThetaCubeCoeff_mul_zpow (1 : (K h27 D w)ˣ)
  · exact (divisionSourceParameter h27 D htwo w hb).summable_YThetaCubeCoeff_mul_zpow
      (divisionSourceParameter h27 D htwo w hb).q

/-- ONE derived original r-power makes BOTH original coordinate families integral. -/
theorem exists_original_commonScale :
    ∃ m : ℕ,∀ n : ℤ,
      ‖(Iut.qrootOf D (D.V.sectFin w))^m*originalXcoeff h27 D htwo w hb n‖≤1 ∧
      ‖(Iut.qrootOf D (D.V.sectFin w))^m*(originalXcoeff h27 D htwo w hb n*
        ((divisionSourceParameter h27 D htwo w hb).q : K h27 D w)^n)‖≤1 ∧
      ‖(Iut.qrootOf D (D.V.sectFin w))^m*originalYcoeff h27 D htwo w hb n‖≤1 ∧
      ‖(Iut.qrootOf D (D.V.sectFin w))^m*(originalYcoeff h27 D htwo w hb n*
        ((divisionSourceParameter h27 D htwo w hb).q : K h27 D w)^n)‖≤1 := by
  obtain ⟨BX,hBX,hX⟩ := twoEndpoint_bound (originalXcoeff h27 D htwo w hb)
    ((divisionSourceParameter h27 D htwo w hb).q : K h27 D w)
    (originalX_endpoints h27 D htwo w hb).1 (originalX_endpoints h27 D htwo w hb).2
  obtain ⟨BY,hBY,hY⟩ := twoEndpoint_bound (originalYcoeff h27 D htwo w hb)
    ((divisionSourceParameter h27 D htwo w hb).q : K h27 D w)
    (originalY_endpoints h27 D htwo w hb).1 (originalY_endpoints h27 D htwo w hb).2
  let B := max BX BY
  have hB : 0<B := hBX.trans_le (le_max_left _ _)
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hB)
    (Iut.SourceFaithful.ActualNativeTateBase.qroot_norm_lt_one D (D.V.sectFin w) htwo hb)
  have hscale : ‖Iut.qrootOf D (D.V.sectFin w)‖^m*B≤1 := (le_div_iff₀ hB).mp hm.le
  have hmul (a : K h27 D w) (ha : ‖a‖≤B) :
      ‖(Iut.qrootOf D (D.V.sectFin w))^m*a‖≤1 := by
    rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left ha (pow_nonneg (norm_nonneg _) _)).trans hscale
  exact ⟨m,fun n => ⟨hmul _ ((hX n).1.trans (le_max_left _ _)),
    hmul _ ((hX n).2.trans (le_max_left _ _)),hmul _ ((hY n).1.trans (le_max_right _ _)),
    hmul _ ((hY n).2.trans (le_max_right _ _))⟩⟩

/-- All original labels, INCLUDING norm1 commonzero, use the exact pinned family. -/
theorem originalX_hasSum (j : ℕ) :
    HasSum (fun n : ℤ => originalXcoeff h27 D htwo w hb n *
      (fixedEllCoordinate h27 D htwo w z tau j : K h27 D w)^n)
      ((divisionSourceParameter h27 D htwo w hb).X (fixedEllCoordinate h27 D htwo w z tau j) *
        (divisionSourceParameter h27 D htwo w hb).theta (-(fixedEllCoordinate h27 D htwo w z tau j))^2) :=
  (divisionSourceParameter h27 D htwo w hb).hasSum_XThetaSqCoeff
    (divisionWitness h27 D htwo w hw hb z tau htau j).property

theorem originalY_hasSum (j : ℕ) :
    HasSum (fun n : ℤ => originalYcoeff h27 D htwo w hb n *
      (fixedEllCoordinate h27 D htwo w z tau j : K h27 D w)^n)
      ((divisionSourceParameter h27 D htwo w hb).Y (fixedEllCoordinate h27 D htwo w z tau j) *
        (divisionSourceParameter h27 D htwo w hb).theta (-(fixedEllCoordinate h27 D htwo w z tau j))^3) :=
  (divisionSourceParameter h27 D htwo w hb).hasSum_YThetaCubeCoeff
    (divisionWitness h27 D htwo w hw hb z tau htau j).property

/-- Exact Euler/monomial convention of the corresponding original identity divisor. -/
theorem original_cuspEuler (j : ℕ) :
    (divisionSourceParameter h27 D htwo w hb).thetaProdFactor
      (-((divisionSourceParameter h27 D htwo w hb).q : K h27 D w)) *
      analyticCusp (divisionSourceParameter h27 D htwo w hb) (fixedEllCoordinate h27 D htwo w z tau j) =
      -(fixedEllCoordinate h27 D htwo w z tau j : K h27 D w) *
        (divisionSourceParameter h27 D htwo w hb).theta (-(fixedEllCoordinate h27 D htwo w z tau j)) :=
  analytic_cusp_product _ _

end Iut.SourceFaithful.GateANativeThetaOriginalLaurentFamilies
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentFamilies.divisionParameter_q_coe
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentFamilies.originalXcoeff
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentFamilies.originalYcoeff
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentFamilies.originalX_endpoints
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentFamilies.originalY_endpoints
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentFamilies.exists_original_commonScale
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentFamilies.originalX_hasSum
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentFamilies.originalY_hasSum
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentFamilies.original_cuspEuler
