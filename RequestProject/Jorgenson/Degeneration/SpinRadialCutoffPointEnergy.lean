module
public import RequestProject.Jorgenson.Degeneration.SpinRadialAngularFormLocalization
public import RequestProject.Jorgenson.Degeneration.SpinRadialHeatBoundedRepresentative

/-! # Actual original heat point evaluation through the cutoff form energy -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem closedFactor_free_energy_le (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    (u : (closedFactor ℓ k hℓ).domain) :
    ‖closedFactor ℓ 0 hℓ ⟨(u : RadialL2),(closedFactor_domain_iff_free ℓ k hℓ _).mp u.property⟩‖ ^ 2 ≤
      ‖closedFactor ℓ k hℓ u‖ ^ 2 + (1 / 2 : ℝ) * ‖(u : RadialL2)‖ ^ 2 := by
  let uf : (closedFactor ℓ 0 hℓ).domain :=
    ⟨(u : RadialL2),(closedFactor_domain_iff_free ℓ k hℓ _).mp u.property⟩
  have hp := congrArg Complex.re (radialPotential_form_onDomain ℓ k hℓ uf uf)
  simp only [Complex.add_re] at hp
  have hs : (⟪closedFactor ℓ k hℓ u,closedFactor ℓ k hℓ u⟫_ℂ).re =
      ‖closedFactor ℓ k hℓ u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hf : (⟪closedFactor ℓ 0 hℓ uf,closedFactor ℓ 0 hℓ uf⟫_ℂ).re =
      ‖closedFactor ℓ 0 hℓ uf‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  change (⟪closedFactor ℓ k hℓ u,closedFactor ℓ k hℓ u⟫_ℂ).re =
    (⟪closedFactor ℓ 0 hℓ uf,closedFactor ℓ 0 hℓ uf⟫_ℂ).re +
      (⟪radialPotentialMultiplier ℓ k hℓ (u : RadialL2),(u : RadialL2)⟫_ℂ).re at hp
  rw [hs,hf] at hp
  have hb := radialPotentialMultiplier_uniform_lower ℓ k hℓ (u : RadialL2)
  change ‖closedFactor ℓ 0 hℓ uf‖ ^ 2 ≤ _
  linarith

/-- Actual point evaluation at a cutoff equal to one, with its SAME original
form domain produced and its continuous representative identified in L2. -/
theorem radialModeHeat_cutoff_point_form (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (φ : RadialTest)
    (hφ : star (radialTestBoundedContinuous φ) = radialTestBoundedContinuous φ)
    (u : RadialL2) (x : ℝ) (hx : φ x = 1) :
    ∃ hd : radialBoundedMultiplier (radialTestBoundedContinuous φ) (radialModeHeat ℓ hℓ n t u) ∈
        (closedFactor ℓ (frequency n (1 / 2)) hℓ).domain,
      ‖radialModeHeatBounded ℓ hℓ n ht u x‖ ^ 2 ≤
        4 * ((3 / 2 : ℝ) *
          ‖radialBoundedMultiplier (radialTestBoundedContinuous φ) (radialModeHeat ℓ hℓ n t u)‖ ^ 2 +
          ‖closedFactor ℓ (frequency n (1 / 2)) hℓ
            ⟨radialBoundedMultiplier (radialTestBoundedContinuous φ) (radialModeHeat ℓ hℓ n t u),hd⟩‖ ^ 2) := by
  let k := frequency n (1 / 2)
  let g := radialModeHeat ℓ hℓ n t u
  let gu : (closedRadialLaplacian ℓ k hℓ).domain :=
    ⟨g,radialModeHeat_mem_originalDomain ℓ hℓ n ht u⟩
  obtain ⟨hd,he⟩ := closedRadialLaplacian_cutoff_energy ℓ k hℓ φ hφ gu
  let v := radialBoundedMultiplier (radialTestBoundedContinuous φ) g
  let va : (closedFactor ℓ k hℓ).domain := ⟨v,hd⟩
  let vf : (closedFactor ℓ 0 hℓ).domain :=
    ⟨v,(closedFactor_domain_iff_free ℓ k hℓ _).mp hd⟩
  let p : factorClosedGraph ℓ 0 hℓ := ⟨(v,closedFactor ℓ 0 hℓ vf),by
    rw [← closedFactor_graph]
    exact (closedFactor ℓ 0 hℓ).mem_graph vf⟩
  let b := radialFreeGraphRepresentative ℓ hℓ p
  have hbc : b = radialTestBoundedContinuous φ * radialModeHeatBounded ℓ hℓ n ht u := by
    apply DFunLike.ext'
    apply (b.continuous.ae_eq_iff_eq volume
      (radialTestBoundedContinuous φ * radialModeHeatBounded ℓ hℓ n ht u).continuous).mp
    filter_upwards [radialFreeGraphRepresentative_ae ℓ hℓ p,
      radialBoundedMultiplier_ae (radialTestBoundedContinuous φ) g,
      radialModeHeatBounded_ae ℓ hℓ n ht u] with r h1 h2 h3
    change b r = radialTestBoundedContinuous φ r * radialModeHeatBounded ℓ hℓ n ht u r
    rw [h1,h2,h3]
  have hb := (b.norm_coe_le_norm x).trans (radialFreeGraphRepresentative_norm ℓ hℓ p)
  have hp : ‖p‖ ^ 2 ≤ ‖v‖ ^ 2 + ‖closedFactor ℓ 0 hℓ vf‖ ^ 2 := by
    change max ‖v‖ ‖closedFactor ℓ 0 hℓ vf‖ ^ 2 ≤ _
    rcases le_total ‖v‖ ‖closedFactor ℓ 0 hℓ vf‖ with h | h
    · rw [max_eq_right h]; linarith [sq_nonneg ‖v‖]
    · rw [max_eq_left h]; linarith [sq_nonneg ‖closedFactor ℓ 0 hℓ vf‖]
  have hf := closedFactor_free_energy_le ℓ k hℓ va
  have hx' : b x = radialModeHeatBounded ℓ hℓ n ht u x := by
    rw [hbc]
    change φ x * radialModeHeatBounded ℓ hℓ n ht u x = _
    rw [hx,one_mul]
  have hs := mul_self_le_mul_self (norm_nonneg _) hb
  rw [hx'] at hs
  refine ⟨hd,?_⟩
  change ‖radialModeHeatBounded ℓ hℓ n ht u x‖ ^ 2 ≤
    4 * ((3 / 2 : ℝ) * ‖v‖ ^ 2 + ‖closedFactor ℓ k hℓ va‖ ^ 2)
  nlinarith

end ArithCoh.Jorgenson.Degeneration.Spin
