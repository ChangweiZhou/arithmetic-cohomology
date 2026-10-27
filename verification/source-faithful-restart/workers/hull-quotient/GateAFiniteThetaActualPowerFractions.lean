import GateAFiniteThetaPowerCoordinates
import GateAFiniteThetaPuncturedEvaluation
import Iut.SourceFaithful.Algebra.TateFractionMorphism

/-! SOURCE ONLY. Same actual source-coordinate A,D,B; no desired cubic,
faithfulness or model comparison is passed as a substitute input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaActualPowerFractions
open TateCurvesTheta
open GateAFiniteThetaPowerCoordinates GateAFiniteThetaMonomialFamilies
open GateAFiniteThetaCoordinateSpan GateAFiniteThetaCoordinateEvaluation
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

lemma yThetaFour_hasSum (T : TateParameter K) (v : Kˣ)
    (hv : ∀ k : ℤ, (T.q : K)^k * (v : K) ≠ 1) :
    HasSum (fun j : ℤ => yThetaFour T j * (v : K)^j)
      (T.Y v * T.theta (-v)^4) := by
  have h := T.isWeightFamily_YThetaCube.conv_hasSum
    (T.isWeightFamily_thetaBlock (-1)) v
  rw [(T.hasSum_YThetaCubeCoeff hv).tsum_eq,T.tsum_thetaBlock,neg_one_mul] at h
  convert h using 1 <;> (try dsimp [yThetaFour,conv]) <;> ring

/-- All three numerator/denominator polynomials come from the original TARGET
coordinate families and the original source root parameter. -/
theorem exists_actual_power_fractions (T C : TateParameter K) (N : ℕ)
    (hN : 0 < N) (hroot : C.q^(2*N) = T.q) (h12 : (12 : K) ≠ 0) :
    ∃ A B D : WeierstrassCurve.Affine.CoordinateRing (Curve C),
      (∀ u : OffOrbit C, evaluationAlg C h12 D u =
        T.theta (-(u.1^(2*N)))^2 / C.theta (-u.1)^((2*N)*2)) ∧
      ∀ u : OffOrbit C,
        (∀ k : ℤ, (T.q : K)^k * ((u.1^(2*N) : Kˣ) : K) ≠ 1) →
        evaluationAlg C h12 D u ≠ 0 ∧
        evaluationAlg C h12 A u = T.X (u.1^(2*N)) * evaluationAlg C h12 D u ∧
        evaluationAlg C h12 B u = T.Y (u.1^(2*N)) * evaluationAlg C h12 D u^2 := by
  obtain ⟨A,hA⟩ := normalized_section_polynomial C h12 (by omega : 0 < (2*N)*2)
    (xSection T C N hN hroot)
  obtain ⟨D,hD⟩ := normalized_section_polynomial C h12 (by omega : 0 < (2*N)*2)
    (denominatorSection T C N hN hroot)
  obtain ⟨B,hB⟩ := normalized_section_polynomial C h12 (by omega : 0 < (2*N)*4)
    (ySection T C N hN hroot)
  have hd (u : OffOrbit C) : evaluationAlg C h12 D u =
      T.theta (-(u.1^(2*N)))^2 / C.theta (-u.1)^((2*N)*2) := by
    have h := congrFun hD u
    have hs := (powerPullback_hasSum T.thetaSqFam (2*N) (by omega) u.1
      (T.hasSum_thetaSqFam (u.1^(2*N)))).tsum_eq
    change (∑' j : ℤ, powerPullback T.thetaSqFam (2*N) j * (u.1 : K)^j) /
      C.theta (-u.1)^((2*N)*2) = evaluationAlg C h12 D u at h
    rw [hs] at h
    exact h.symm
  refine ⟨A,B,D,hd,fun u hu => ?_⟩
  have hAx := congrFun hA u
  have hBx := congrFun hB u
  have hx := (powerPullback_hasSum T.XThetaSqCoeff (2*N) (by omega) u.1
    (T.hasSum_XThetaSqCoeff hu)).tsum_eq
  have hy := (powerPullback_hasSum (yThetaFour T) (2*N) (by omega) u.1
    (yThetaFour_hasSum T (u.1^(2*N)) hu)).tsum_eq
  change (∑' j : ℤ, powerPullback T.XThetaSqCoeff (2*N) j * (u.1 : K)^j) /
    C.theta (-u.1)^((2*N)*2) = evaluationAlg C h12 A u at hAx
  change (∑' j : ℤ, powerPullback (yThetaFour T) (2*N) j * (u.1 : K)^j) /
    C.theta (-u.1)^((2*N)*4) = evaluationAlg C h12 B u at hBx
  rw [hx] at hAx
  rw [hy] at hBx
  refine ⟨?_,?_,?_⟩
  · rw [hd]
    exact div_ne_zero (pow_ne_zero _ (T.theta_neg_ne_zero hu))
      (pow_ne_zero _ (C.theta_neg_ne_zero u.2))
  · rw [← hAx,hd]
    ring
  · rw [← hBx,hd,div_pow]
    simp only [← pow_mul,Nat.mul_assoc]
    ring

end Iut.SourceFaithful.GateAFiniteThetaActualPowerFractions
#print axioms Iut.SourceFaithful.GateAFiniteThetaActualPowerFractions.yThetaFour_hasSum
#print axioms Iut.SourceFaithful.GateAFiniteThetaActualPowerFractions.exists_actual_power_fractions

namespace Iut.SourceFaithful.GateAFiniteThetaActualPowerFractions
open TateCurvesTheta GateAFiniteThetaCoordinateEvaluation
open GateAFiniteThetaPuncturedEvaluation
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

lemma offOrbit_of_theta_neg_ne_zero (T : TateParameter K) (v : Kˣ)
    (hv : T.theta (-v) ≠ 0) :
    ∀ k : ℤ, (T.q : K)^k * (v : K) ≠ 1 := by
  intro k hk
  have he := congrArg (fun x : K => (T.q : K)^(-k) * x) hk
  have heq : (v : K) = (T.q : K)^(-k) := by
    simpa only [← mul_assoc,← zpow_add₀ (Units.ne_zero T.q),neg_add_cancel,
      zpow_zero,one_mul,mul_one] using he
  apply hv
  apply (T.theta_eq_zero_iff (-v)).mpr
  exact ⟨-k,by simpa only [Units.val_neg,neg_inj] using heq⟩

/-- The actual SOURCE coefficients satisfy the cleared TARGET cubic. The
single cusp-free scalar witness proves D nonzero; no density or desired cubic
is an input, and restricted evaluation faithfulness is derived. -/
theorem exists_actual_cleared_relation (T C : TateParameter K) (N : ℕ)
    (hN : 0 < N) (hroot : C.q^(2*N) = T.q) (h12 : (12 : K) ≠ 0)
    (u0 : OffOrbit C)
    (hu0 : ∀ k : ℤ, (T.q : K)^k * ((u0.1^(2*N) : Kˣ) : K) ≠ 1) :
    ∃ A B D : WeierstrassCurve.Affine.CoordinateRing (Curve C),
      D ≠ 0 ∧ GateAKernels.TateFraction.clearedRel T.tateCurve A B D = 0 := by
  obtain ⟨A,B,D,hd,hvals⟩ := exists_actual_power_fractions T C N hN hroot h12
  have hD : D ≠ 0 := by
    intro hz
    have hn := (hvals u0 hu0).1
    apply hn
    simp [hz]
  let ev := restrictedEvaluation C h12 D
  let X : ({u : OffOrbit C // evaluationAlg C h12 D u ≠ 0} → K) :=
    fun u => T.X (u.1.1^(2*N))
  let Y : ({u : OffOrbit C // evaluationAlg C h12 D u ≠ 0} → K) :=
    fun u => T.Y (u.1.1^(2*N))
  have hu (u : {u : OffOrbit C // evaluationAlg C h12 D u ≠ 0}) :
      ∀ k : ℤ, (T.q : K)^k * ((u.1.1^(2*N) : Kˣ) : K) ≠ 1 := by
    apply offOrbit_of_theta_neg_ne_zero T
    intro hz
    apply u.2
    rw [hd,hz,zero_pow (by decide : 2 ≠ 0),zero_div]
  have hc : GateAKernels.TateFraction.cubicAt T.tateCurve X Y = 0 := by
    funext u
    have he := (T.tateCurve_equation_iff _ _).mp (T.tatePoint_mem' h12 (hu u))
    change GateAKernels.TateFraction.cubicAt T.tateCurve (X u) (Y u) = 0
    simp only [GateAKernels.TateFraction.cubicAt,Algebra.algebraMap_self_apply,
      TateParameter.tateCurve_a₁,TateParameter.tateCurve_a₂,TateParameter.tateCurve_a₃,
      TateParameter.tateCurve_a₄,TateParameter.tateCurve_a₆,one_mul,zero_mul,add_zero]
    dsimp [X,Y]
    linear_combination he
  have hA : ev A = X * ev D := by
    funext u
    exact (hvals u.1 (hu u)).2.1
  have hB : ev B = Y * ev D^2 := by
    funext u
    exact (hvals u.1 (hu u)).2.2
  refine ⟨A,B,D,hD,?_⟩
  exact GateAKernels.TateFraction.clearedRel_eq_zero_of_eval T.tateCurve C.tateCurve A B D
    ev (restrictedEvaluation_injective C h12 D hD) X Y hc hA hB

end Iut.SourceFaithful.GateAFiniteThetaActualPowerFractions
#print axioms Iut.SourceFaithful.GateAFiniteThetaActualPowerFractions.exists_actual_cleared_relation

namespace Iut.SourceFaithful.GateAFiniteThetaActualPowerFractions
open TateCurvesTheta GateAFiniteThetaCoordinateEvaluation
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- Actual affine power-map coordinate algebra, constructed rather than
assumed. Its original native-orbifold/model comparison is still separate. -/
theorem exists_actualPowerAlgebraMap (T C : TateParameter K) (N : ℕ)
    (hN : 0 < N) (hroot : C.q^(2*N) = T.q) (h12 : (12 : K) ≠ 0)
    (u0 : OffOrbit C)
    (hu0 : ∀ k : ℤ, (T.q : K)^k * ((u0.1^(2*N) : Kˣ) : K) ≠ 1) :
    ∃ A B D : WeierstrassCurve.Affine.CoordinateRing (Curve C), D ≠ 0 ∧
      ∃ g : WeierstrassCurve.Affine.CoordinateRing (Curve T) →ₐ[K] Localization.Away D,
        g (GateAKernels.TateFraction.xGen T.tateCurve) =
          GateAKernels.TateFraction.xFrac C.tateCurve A D ∧
        g (GateAKernels.TateFraction.yGen T.tateCurve) =
          GateAKernels.TateFraction.yFrac C.tateCurve B D := by
  obtain ⟨A,B,D,hD,hrel⟩ := exists_actual_cleared_relation T C N hN hroot h12 u0 hu0
  refine ⟨A,B,D,hD,GateAKernels.TateFraction.fractionMap T.tateCurve C.tateCurve A B D hrel hD,?_,?_⟩
  · exact GateAKernels.TateFraction.fractionMap_xGen T.tateCurve C.tateCurve A B D hrel hD
  · exact GateAKernels.TateFraction.fractionMap_yGen T.tateCurve C.tateCurve A B D hrel hD

end Iut.SourceFaithful.GateAFiniteThetaActualPowerFractions
#print axioms Iut.SourceFaithful.GateAFiniteThetaActualPowerFractions.exists_actualPowerAlgebraMap
