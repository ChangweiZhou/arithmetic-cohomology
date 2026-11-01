module
public import RequestProject.Jorgenson.Degeneration.SpinFermiMassSubstitution
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusTests
public import RequestProject.Jorgenson.Degeneration.SpinRadialClosedFactor

/-! Actual compact logarithmic plumbing profiles give genuine smooth compact
radial tests in the ORIGINAL closed cylinder factor domain. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Plumbing

theorem orientedCoordinate_contDiff (a : ℝ) : ContDiff ℝ ∞ (orientedCoordinate a) := by
  unfold orientedCoordinate Cylinder.collarCoordinate
  exact (contDiff_const.mul (Real.contDiff_arctan.comp
    (Real.contDiff_exp.comp contDiff_id.neg))).div_const a

theorem plumbingRadialPullback_hasCompactSupport (τ : Parameter)
    (v : 𝓓(annulusLogStrip τ,ℂ)) :
    HasCompactSupport (complexRadialPullback (Real.pi / τ.logLength) v) := by
  have ha : 0 < Real.pi / τ.logLength := div_pos Real.pi_pos τ.logLength_pos
  have hlen : -Real.pi / (Real.pi / τ.logLength) = -τ.logLength := by field_simp
  have hstrip {s : ℝ} (hs : s ∈ tsupport v) : s ∈ Ioo (-Real.pi / (Real.pi / τ.logLength)) 0 := by
    rw [hlen]
    exact v.tsupport_subset hs
  by_cases hv : (tsupport v).Nonempty
  · obtain ⟨b,hb⟩ := v.hasCompactSupport.exists_isLeast hv
    obtain ⟨c,hc⟩ := v.hasCompactSupport.exists_isGreatest hv
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc : IsCompact (Icc (inverseOrientedCoordinate (Real.pi / τ.logLength) b)
        (inverseOrientedCoordinate (Real.pi / τ.logLength) c)))
    intro r hr
    have hp : orientedCoordinate (Real.pi / τ.logLength) r ∈ tsupport v := by
      apply subset_tsupport
      exact hr
    constructor
    · apply (orientedCoordinate_strictMono ha).le_iff_le.mp
      rw [orientedCoordinate_inverse ha (hstrip hb.1)]
      exact hb.2 hp
    · apply (orientedCoordinate_strictMono ha).le_iff_le.mp
      rw [orientedCoordinate_inverse ha (hstrip hc.1)]
      exact hc.2 hp
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_singleton : IsCompact ({0} : Set ℝ))
    intro r hr
    exact (hv ⟨orientedCoordinate (Real.pi / τ.logLength) r,subset_tsupport v hr⟩).elim

def plumbingRadialTest (τ : Parameter) (v : 𝓓(annulusLogStrip τ,ℂ)) : RadialTest where
  toFun := complexRadialPullback (Real.pi / τ.logLength) v
  contDiff' := v.contDiff.comp (orientedCoordinate_contDiff _)
  hasCompactSupport' := plumbingRadialPullback_hasCompactSupport τ v
  tsupport_subset' := subset_univ _

theorem plumbingRadialTest_mem_closedFactor (τ : Parameter) (v : 𝓓(annulusLogStrip τ,ℂ))
    (n : ℤ) :
    testL2 (plumbingRadialTest τ v) ∈
      (closedFactor (2*Real.pi*(Real.pi / τ.logLength)) (Cylinder.frequency n (1/2))
        (ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos)
          (div_pos Real.pi_pos τ.logLength_pos)))).domain :=
  testL2_mem_closedFactorDomain _ _ _ _

theorem plumbingRadialTest_closedFactor_action (τ : Parameter) (v : 𝓓(annulusLogStrip τ,ℂ))
    (n : ℤ) :
    closedFactor (2*Real.pi*(Real.pi / τ.logLength)) (Cylinder.frequency n (1/2))
      (ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (div_pos Real.pi_pos τ.logLength_pos)))
      ⟨testL2 (plumbingRadialTest τ v),plumbingRadialTest_mem_closedFactor τ v n⟩ =
      testL2 (testFactor (2*Real.pi*(Real.pi / τ.logLength)) (Cylinder.frequency n (1/2))
        (ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos)
          (div_pos Real.pi_pos τ.logLength_pos))) (plumbingRadialTest τ v)) :=
  closedFactor_onTest _ _ _ _

end ArithCoh.Jorgenson.Degeneration.Spin
