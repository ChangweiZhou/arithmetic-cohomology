module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCutoffDerivativeEnergy
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatCutoffCommutator

/-! Actual full-cylinder localized derivative energy, uniform over all modes. -/
@[expose] public noncomputable section
open scoped ENNReal InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem cylinderCoefficientL2_norm_square_hasSum (v : CylinderL2) :
    HasSum (fun n : ℤ => ‖cylinderCoefficientL2 n v‖ ^ 2) (‖v‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,cylinderSeparationUnitary_symm_apply,
    LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (cylinderSeparationUnitary.symm v)

theorem cylinderHeat_cutoff_derivative_energy (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (u : CylinderL2) :
    ‖cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
      (cylinderRadialHeatDerivative ℓ hℓ ht u)‖ ^ 2 ≤
    2 * ‖closedCylinderLaplacian ℓ hℓ
      ⟨cylinderHeatPositiveTime ℓ hℓ t u,cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩‖ *
      ‖cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
        (cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
          (cylinderHeatPositiveTime ℓ hℓ t u))‖ +
      ‖cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
        (cylinderHeatPositiveTime ℓ hℓ t u)‖ ^ 2 +
      4 * ‖cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
        (cylinderHeatPositiveTime ℓ hℓ t u)‖ ^ 2 := by
  let H := cylinderHeatPositiveTime ℓ hℓ t u
  let LH := closedCylinderLaplacian ℓ hℓ ⟨H,cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩
  let DH := cylinderRadialHeatDerivative ℓ hℓ ht u
  let Φ := cylinderRadialBoundedMultiplier (radialTestBoundedContinuous φ)
  let Ψ := cylinderRadialBoundedMultiplier (radialTestBoundedContinuous (testDeriv φ))
  have hc := lp.tsum_mul_le_mul_norm (p := 2) (q := 2)
    (by simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two)
    (cylinderSeparationUnitary.symm LH) (cylinderSeparationUnitary.symm (Φ (Φ H)))
  simp only [cylinderSeparationUnitary_symm_apply,LinearIsometryEquiv.norm_map] at hc
  have hn (n : ℤ) : ‖cylinderCoefficientL2 n (Φ DH)‖ ^ 2 ≤
      2 * (‖cylinderCoefficientL2 n LH‖ * ‖cylinderCoefficientL2 n (Φ (Φ H))‖) +
        ‖cylinderCoefficientL2 n (Φ H)‖ ^ 2 + 4 * ‖cylinderCoefficientL2 n (Ψ H)‖ ^ 2 := by
    have hg := closedCylinderLaplacian_mode_graph ℓ hℓ
      ⟨H,cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩ n
    let un : (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).domain :=
      ⟨cylinderCoefficientL2 n H,LinearPMap.mem_domain_of_mem_graph hg⟩
    have heL : closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ un =
        cylinderCoefficientL2 n LH :=
      (closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).mem_graph_snd_inj
        ((closedRadialLaplacian ℓ (frequency n (1 / 2)) hℓ).mem_graph un) hg rfl
    obtain ⟨hu,he⟩ := closedSpinLaplacian_cutoff_derivative_energy ℓ (frequency n (1 / 2)) hℓ φ hφ un
    have heD : closedFactor ℓ 0 hℓ ⟨cylinderCoefficientL2 n H,hu⟩ = cylinderCoefficientL2 n DH :=
      (closedFactor ℓ 0 hℓ).mem_graph_snd_inj ((closedFactor ℓ 0 hℓ).mem_graph _)
        (cylinderRadialHeatDerivative_original_graph ℓ hℓ ht u n) rfl
    rw [heL] at he
    dsimp only [un] at he
    rw [heD] at he
    dsimp only [Φ,Ψ]
    simp only [cylinderRadialBoundedMultiplier_coefficient]
    simpa only [mul_assoc] using he
  have hs := ((hc.1.hasSum.mul_left 2).add (cylinderCoefficientL2_norm_square_hasSum (Φ H))).add
    ((cylinderCoefficientL2_norm_square_hasSum (Ψ H)).mul_left 4)
  have hb := (cylinderCoefficientL2_norm_square_hasSum (Φ DH)).summable.tsum_le_tsum hn hs.summable
  rw [(cylinderCoefficientL2_norm_square_hasSum (Φ DH)).tsum_eq,hs.tsum_eq] at hb
  change ‖Φ DH‖ ^ 2 ≤ 2 * ‖LH‖ * ‖Φ (Φ H)‖ + ‖Φ H‖ ^ 2 + 4 * ‖Ψ H‖ ^ 2
  nlinarith [hc.2]

end ArithCoh.Jorgenson.Degeneration.Spin
