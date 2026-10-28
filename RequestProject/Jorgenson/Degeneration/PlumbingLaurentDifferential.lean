module

public import RequestProject.Jorgenson.Degeneration.PlumbingNeckMetric
public import Mathlib.Analysis.Complex.HasPrimitives

/-! # Holomorphic Laurent differentials in the actual plumbing neck

For regular holomorphic branch coefficients f₁ and f₂, the coefficient
r/z + f₁(z) - τ f₂(τ/z)/z² defines an actual holomorphic differential on
the neck. Its exact covector transformation exchanges the two regular
branches and reverses the residue. These are local sewing ingredients;
existence of global normalized differentials is a separate obligation.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- Local sewn coefficient of a holomorphic one-form, read in z. -/
def sewnDifferential (τ : Parameter) (r : ℂ) (f₁ f₂ : ℂ → ℂ) (z : ℂ) : ℂ :=
  r / z + f₁ z - (τ.value / z ^ 2) * f₂ (neckSwap τ z)

/-- The exact covector law for the actual plumbing coordinate change. -/
theorem sewnDifferential_transform (τ : Parameter) (r : ℂ) (f₁ f₂ : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    sewnDifferential τ (-r) f₂ f₁ (neckSwap τ z) * deriv (neckSwap τ) z =
      sewnDifferential τ r f₁ f₂ z := by
  rw [(neckSwap_hasDerivAt τ hz).deriv]
  simp only [sewnDifferential, neckSwap_involutive τ hz]
  unfold neckSwap
  field_simp [τ.nonzero, hz]
  ring

/-- Holomorphicity is proved from the fixed regular disk coefficients; no
holomorphicity of a varying differential is supplied as an assumption. -/
theorem sewnDifferential_holomorphic (τ : Parameter) (r : ℂ) (f₁ f₂ : ℂ → ℂ)
    (h₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (h₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) :
    DifferentiableOn ℂ (sewnDifferential τ r f₁ f₂) τ.neck := by
  have hn (z : ℂ) (hz : z ∈ τ.neck) : z ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hz.1)
  have hreg : DifferentiableOn ℂ f₁ τ.neck := h₁.mono (fun z hz => by
    simpa [Metric.mem_ball, dist_zero_right] using hz.2)
  have hs : DifferentiableOn ℂ (neckSwap τ) τ.neck :=
    (differentiableOn_const τ.value).div differentiableOn_id hn
  have href : DifferentiableOn ℂ (fun z => f₂ (neckSwap τ z)) τ.neck := h₂.comp hs (fun z hz => by
    simpa [Metric.mem_ball, dist_zero_right] using (neckSwap_mem τ hz).2)
  exact (((differentiableOn_const r).div differentiableOn_id hn).add hreg).sub
    (((differentiableOn_const τ.value).div (differentiableOn_id.pow 2) (fun z hz => pow_ne_zero 2 (hn z hz))).mul href)

end ArithCoh.Jorgenson.Degeneration.Plumbing
