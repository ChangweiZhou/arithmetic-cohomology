module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGraphRepresentativeL2
public import RequestProject.Jorgenson.Degeneration.SpinRadialUniformHeatEnergy

/-! # Actual original spin heat as bounded continuous radial functions

The produced norm estimate is independent of length and angular mode. It is a
coarse one-dimensional smoothing estimate, not a sharp geometric Gaussian bound.
-/
@[expose] public noncomputable section
open MeasureTheory Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {t : ℝ} (ht : 0 < t)

def radialModeHeatFreeGraph (u : RadialL2) : factorClosedGraph ℓ 0 hℓ :=
  let hd := (radialModeHeat_free_derivative_energy ℓ hℓ n ht u).choose
  ⟨(radialModeHeat ℓ hℓ n t u,
      closedFactor ℓ 0 hℓ ⟨radialModeHeat ℓ hℓ n t u,hd⟩),by
    rw [← closedFactor_graph]
    exact (closedFactor ℓ 0 hℓ).mem_graph ⟨radialModeHeat ℓ hℓ n t u,hd⟩⟩

def radialModeHeatBounded (u : RadialL2) : BoundedContinuousFunction ℝ ℂ :=
  radialFreeGraphRepresentative ℓ hℓ (radialModeHeatFreeGraph ℓ hℓ n ht u)

theorem radialModeHeatBounded_ae (u : RadialL2) :
    (radialModeHeatBounded ℓ hℓ n ht u : ℝ → ℂ) =ᵐ[volume]
      (radialModeHeat ℓ hℓ n t u : ℝ → ℂ) :=
  radialFreeGraphRepresentative_ae ℓ hℓ _

theorem radialModeHeatFreeGraph_norm_sq (u : RadialL2) :
    ‖radialModeHeatFreeGraph ℓ hℓ n ht u‖ ^ 2 ≤
      ((3 / 2 : ℝ) + Real.exp (-1) / t) * ‖u‖ ^ 2 := by
  have hd := (radialModeHeat_free_derivative_energy ℓ hℓ n ht u).choose_spec
  have hu := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (radialModeHeat_contracts ℓ hℓ n ht u)
  let g := radialModeHeat ℓ hℓ n t u
  let Dg := closedFactor ℓ 0 hℓ
    ⟨g,(radialModeHeat_free_derivative_energy ℓ hℓ n ht u).choose⟩
  have hp : ‖radialModeHeatFreeGraph ℓ hℓ n ht u‖ ^ 2 ≤ ‖g‖ ^ 2 + ‖Dg‖ ^ 2 := by
    change (max ‖g‖ ‖Dg‖) ^ 2 ≤ _
    rcases le_total ‖g‖ ‖Dg‖ with h | h
    · rw [max_eq_right h]
      linarith [sq_nonneg ‖g‖]
    · rw [max_eq_left h]
      linarith [sq_nonneg ‖Dg‖]
  change ‖Dg‖ ^ 2 ≤ _ at hd
  nlinarith

/-- A concrete original heat representative, uniformly bounded in BOTH ℓ and n. -/
theorem radialModeHeatBounded_norm_sq (u : RadialL2) :
    ‖radialModeHeatBounded ℓ hℓ n ht u‖ ^ 2 ≤
      (6 + 4 * (Real.exp (-1) / t)) * ‖u‖ ^ 2 := by
  have hr := radialFreeGraphRepresentative_norm ℓ hℓ (radialModeHeatFreeGraph ℓ hℓ n ht u)
  have hs := mul_self_le_mul_self (norm_nonneg _) hr
  have hg := radialModeHeatFreeGraph_norm_sq ℓ hℓ n ht u
  change ‖radialModeHeatBounded ℓ hℓ n ht u‖ * ‖radialModeHeatBounded ℓ hℓ n ht u‖ ≤ _ at hs
  nlinarith

theorem radialModeHeatBounded_point_sq (u : RadialL2) (x : ℝ) :
    ‖radialModeHeatBounded ℓ hℓ n ht u x‖ ^ 2 ≤
      (6 + 4 * (Real.exp (-1) / t)) * ‖u‖ ^ 2 := by
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    ((radialModeHeatBounded ℓ hℓ n ht u).norm_coe_le_norm x)).trans
      (radialModeHeatBounded_norm_sq ℓ hℓ n ht u)

private theorem boundedContinuous_eq_of_ae {f g : BoundedContinuousFunction ℝ ℂ}
    (h : (f : ℝ → ℂ) =ᵐ[volume] g) : f = g :=
  DFunLike.ext' ((f.continuous.ae_eq_iff_eq volume g.continuous).mp h)

def radialModeHeatBoundedLinear : RadialL2 →ₗ[ℂ] BoundedContinuousFunction ℝ ℂ where
  toFun := radialModeHeatBounded ℓ hℓ n ht
  map_add' u v := by
    apply boundedContinuous_eq_of_ae
    filter_upwards [radialModeHeatBounded_ae ℓ hℓ n ht (u + v),
      radialModeHeatBounded_ae ℓ hℓ n ht u,radialModeHeatBounded_ae ℓ hℓ n ht v,
      Lp.coeFn_add (radialModeHeat ℓ hℓ n t u) (radialModeHeat ℓ hℓ n t v)] with x h1 h2 h3 h4
    change radialModeHeatBounded ℓ hℓ n ht (u + v) x = _ + _
    rw [h1,map_add,h4,Pi.add_apply,h2,h3]
  map_smul' c u := by
    apply boundedContinuous_eq_of_ae
    filter_upwards [radialModeHeatBounded_ae ℓ hℓ n ht (c • u),
      radialModeHeatBounded_ae ℓ hℓ n ht u,Lp.coeFn_smul c (radialModeHeat ℓ hℓ n t u)] with x h1 h2 h3
    simp only [RingHom.id_apply]
    change radialModeHeatBounded ℓ hℓ n ht (c • u) x = c • _
    rw [h1,map_smul,h3,Pi.smul_apply]
    change c • (radialModeHeat ℓ hℓ n t u : ℝ → ℂ) x = c • radialModeHeatBounded ℓ hℓ n ht u x
    rw [h2]

/-- Genuine L2-to-bounded-continuous smoothing for the original spin heat. -/
def radialModeHeatToBounded : RadialL2 →L[ℂ] BoundedContinuousFunction ℝ ℂ :=
  (radialModeHeatBoundedLinear ℓ hℓ n ht).mkContinuous
    (Real.sqrt (6 + 4 * (Real.exp (-1) / t))) (by
      intro u
      have hQ : 0 ≤ 6 + 4 * (Real.exp (-1) / t) := by positivity
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt hQ]
      exact radialModeHeatBounded_norm_sq ℓ hℓ n ht u)

end ArithCoh.Jorgenson.Degeneration.Spin
