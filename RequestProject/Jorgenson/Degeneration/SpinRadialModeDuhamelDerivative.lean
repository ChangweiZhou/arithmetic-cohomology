module
public import RequestProject.Jorgenson.Degeneration.SpinRadialModeHeatInvariance
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianResolvent
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianPerturbation

/-! # Actual original-spin variation-of-constants derivative -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

/-- The backward free Gaussian times the SAME original radial spin heat solution
has exactly the bounded-potential forcing derivative. Both unbounded domains are
produced and the free generator is commuted on its actual full domain. -/
theorem radialModeHeat_duhamel_hasDerivAt (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    (t s : ℝ) (hs : 0 < s) (hst : s < t) (u : RadialL2) :
    HasDerivAt (fun r => radialGaussianEvolution (t - r) (radialModeHeat ℓ hℓ n r u))
      (-(radialGaussianEvolution (t - s)
        (radialPotentialMultiplier ℓ (frequency n (1 / 2)) hℓ (radialModeHeat ℓ hℓ n s u)))) s := by
  have hq : 0 < t - s := sub_pos.mpr hst
  let v := radialModeHeat ℓ hℓ n s u
  let vs : (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).domain :=
    ⟨v, radialModeHeat_mem_originalDomain ℓ hℓ n hs u⟩
  let vf : (closedRadialLaplacian ℓ 0 hℓ).domain :=
    ⟨v, (spinLaplacian_domain_iff_free ℓ (frequency n (1 / 2)) hℓ v).mp vs.property⟩
  have hcomm := radialGaussianEvolution_laplacian_commutes ℓ hℓ hq vf
  rw [radialGaussianEvolution_original_action ℓ hℓ hq v] at hcomm
  have hspin := spinLaplacian_action_free ℓ (frequency n (1 / 2)) hℓ vs
  have hG := (radialGaussianEvolution_operator_hasDerivAt hq).scomp s
    ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  let J := ContinuousLinearMap.restrictScalarsL ℂ RadialL2 RadialL2 ℝ ℝ
  have hGR := J.hasFDerivAt.comp_hasDerivAt s hG
  have hh := hGR.clm_apply (radialModeHeat_original_heatEquation ℓ hℓ n hs u)
  convert hh using 1
  simp only [Function.comp_apply, zero_sub, neg_one_smul]
  change -(radialGaussianEvolution (t - s)
    (radialPotentialMultiplier ℓ (frequency n (1 / 2)) hℓ v)) =
      -radialGaussianSecondOperator (t - s) hq v +
        radialGaussianEvolution (t - s) (-(closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ vs))
  rw [hspin, map_neg, map_add]
  have he : radialGaussianSecondOperator (t - s) hq v =
      -(radialGaussianEvolution (t - s) (closedRadialLaplacian ℓ 0 hℓ vf)) := by
    change -radialGaussianSecondOperator (t - s) hq v =
      radialGaussianEvolution (t - s) (closedRadialLaplacian ℓ 0 hℓ vf) at hcomm
    exact neg_eq_iff_eq_neg.mp hcomm
  rw [he]
  abel

end ArithCoh.Jorgenson.Degeneration.Spin
