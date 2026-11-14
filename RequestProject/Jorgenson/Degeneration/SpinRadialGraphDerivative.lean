module
public import RequestProject.Jorgenson.Degeneration.OriginalGraphProjections
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianIdentification
@[expose] public noncomputable section
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin
variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
local notation "L" => closedRadialLaplacian ℓ k hℓ
local notation "D" => closedFactor ℓ k hℓ

def radialGraphInput_mem_factor (g : (L).graph) : (originalGraphInput L g) ∈ (D).domain :=
  (closedRadialLaplacian_factorization ℓ k hℓ
    ⟨originalGraphInput L g,originalGraphInput_mem_domain L g⟩).choose

def radialGraphDerivativeLinear : (L).graph →ₗ[ℂ] RadialL2 :=
  (D).toFun.comp ((originalGraphInput L).toLinearMap.codRestrict (D).domain
    (radialGraphInput_mem_factor ℓ k hℓ))

theorem radialGraphDerivative_norm_le (g : (L).graph) :
    ‖radialGraphDerivativeLinear ℓ k hℓ g‖ ≤ ‖g‖ := by
  obtain ⟨hu,he⟩ := closedRadialLaplacian_energy ℓ k hℓ
    ⟨originalGraphInput L g,originalGraphInput_mem_domain L g⟩
  have he' : ‖radialGraphDerivativeLinear ℓ k hℓ g‖^2 =
      (⟪g.val.2,g.val.1⟫_ℂ).re := by
    rw [originalGraph_action] at he
    exact he.symm
  have hb := re_inner_le_norm (𝕜 := ℂ) g.val.2 g.val.1
  have h1 : ‖g.val.1‖ ≤ ‖g‖ := norm_fst_le g.val
  have h2 : ‖g.val.2‖ ≤ ‖g‖ := norm_snd_le g.val
  have hm := mul_le_mul h2 h1 (norm_nonneg _) (norm_nonneg _)
  change (⟪g.val.2,g.val.1⟫_ℂ).re ≤ ‖g.val.2‖ * ‖g.val.1‖ at hb
  rw [← he'] at hb
  nlinarith [norm_nonneg (radialGraphDerivativeLinear ℓ k hℓ g),norm_nonneg g]

def radialGraphDerivative : (L).graph →L[ℂ] RadialL2 :=
  (radialGraphDerivativeLinear ℓ k hℓ).mkContinuous 1 (by
    intro g
    simpa only [one_mul] using radialGraphDerivative_norm_le ℓ k hℓ g)
end ArithCoh.Jorgenson.Degeneration.Spin
