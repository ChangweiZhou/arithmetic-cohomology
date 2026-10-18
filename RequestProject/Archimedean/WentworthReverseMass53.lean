module

public import RequestProject.Archimedean.WentworthReverseCanonical53
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

/-!
# W08 equation (5.3): from differential limits to integrated masses

Pointwise (4.24) alone is NOT sufficient to integrate over changing
punctured components. We use the genuine Mathlib filter DCT with a
fixed reference measure, the moving-domain indicator, an integrable
envelope (supplied geometrically by Lemma 4.9 and compactness), and
eventual inclusion of almost every non-nodal point.

The geometry of the Arakelov forms, their normalization and the
plumbing family remain independent source obligations.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthReverse

open Filter MeasureTheory

/-- The analytic bridge from pointwise density to the mass integral
on a moving punctured component.  S(t).indicator ρ_t extends the
density by zero to the fixed limiting component. -/
theorem moving_component_mass_tendsto
    {τ X : Type*} [MeasurableSpace X]
    (F : Filter τ) [F.IsCountablyGenerated]
    (μ : Measure X) (S : τ → Set X)
    (ρ : τ → X → ℝ) (ρ0 : X → ℝ) (κ : ℝ)
    (bound : X → ℝ)
    (hSMeas : ∀ t, MeasurableSet (S t))
    (hMeas : ∀ᶠ t in F, AEStronglyMeasurable ((S t).indicator (ρ t)) μ)
    (hBound : ∀ᶠ t in F, ∀ᵐ x ∂μ, ‖(S t).indicator (ρ t) x‖ ≤ bound x)
    (hBoundIntegrable : Integrable bound μ)
    (hInterior : ∀ᵐ x ∂μ, ∀ᶠ t in F, x ∈ S t)
    (hDensity : ∀ᵐ x ∂μ,
      Tendsto (fun t => ρ t x) F (nhds (κ * ρ0 x)))
    (hNorm : (∫ x, ρ0 x ∂μ) = 1) :
    Tendsto (fun t => ∫ x in S t, ρ t x ∂μ) F (nhds κ) := by
  have hPoint : ∀ᵐ x ∂μ,
      Tendsto (fun t => (S t).indicator (ρ t) x) F
        (nhds (κ * ρ0 x)) := by
    filter_upwards [hInterior, hDensity] with x hInside hConverge
    have hIndicatorEq :
        (fun t => (S t).indicator (ρ t) x) =ᶠ[F] (fun t => ρ t x) := by
      filter_upwards [hInside] with t ht
      simp only [Set.indicator_of_mem ht]
    exact hConverge.congr' hIndicatorEq.symm
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (l := F) (μ := μ) (F := fun t x => (S t).indicator (ρ t) x)
    (f := fun x => κ * ρ0 x)
    bound hMeas hBound hBoundIntegrable hPoint
  have hIntegralEq :
      (fun t : τ => ∫ x, (S t).indicator (ρ t) x ∂μ) =
      (fun t : τ => ∫ x in S t, ρ t x ∂μ) := by
    funext t
    exact integral_indicator (hSMeas t)
  have hTarget : (∫ x, κ * ρ0 x ∂μ) = κ := by
    rw [integral_const_mul, hNorm, mul_one]
  rw [hIntegralEq, hTarget] at hDCT
  exact hDCT

/-- Direct integrated (5.3) from the finite block formula (4.1),
pointwise normalized abelian-form limits (4.24), and controlled neck.
Applying with exchanged component genera handles the minus side. -/
theorem canonical_component_mass_from_424
    {τ X : Type*} [MeasurableSpace X]
    (F : Filter τ) [F.IsCountablyGenerated]
    (μ : Measure X) (S : τ → Set X)
    (gp gm : ℕ) (hgp : 0 < gp) (hgm : 0 < gm)
    (Hpp : τ → Fin gp → Fin gp → ℝ)
    (Hpm : τ → Fin gp → Fin gm → ℝ)
    (Hmp : τ → Fin gm → Fin gp → ℝ)
    (Hmm : τ → Fin gm → Fin gm → ℝ)
    (u : τ → X → Fin gp → ℂ)
    (v : τ → X → Fin gm → ℂ)
    (H0 : Fin gp → Fin gp → ℝ)
    (Hminus0 : Fin gm → Fin gm → ℝ)
    (u0 : X → Fin gp → ℂ)
    (bound : X → ℝ)
    (hSMeas : ∀ t, MeasurableSet (S t))
    (hMeas : ∀ᶠ t in F,
      AEStronglyMeasurable
        ((S t).indicator (fun x => fourBlockCanonicalDensity gp gm
          (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x))) μ)
    (hBound : ∀ᶠ t in F, ∀ᵐ x ∂μ,
      ‖(S t).indicator (fun x => fourBlockCanonicalDensity gp gm
        (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x)) x‖ ≤ bound x)
    (hBoundIntegrable : Integrable bound μ)
    (hInterior : ∀ᵐ x ∂μ, ∀ᶠ t in F, x ∈ S t)
    (hHpp : ∀ i j, Tendsto (fun t => Hpp t i j) F (nhds (H0 i j)))
    (hHpm : ∀ i j, Tendsto (fun t => Hpm t i j) F (nhds 0))
    (hHmp : ∀ i j, Tendsto (fun t => Hmp t i j) F (nhds 0))
    (hHmm : ∀ i j, Tendsto (fun t => Hmm t i j) F (nhds (Hminus0 i j)))
    (hu : ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun t => u t x i) F (nhds (u0 x i)))
    (hv : ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun t => v t x i) F (nhds 0))
    (hNorm : (∫ x,
      realHermitianBlock H0 (u0 x) (u0 x) / (gp : ℝ) ∂μ) = 1) :
    Tendsto (fun t => ∫ x in S t,
      fourBlockCanonicalDensity gp gm
        (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x) ∂μ) F
      (nhds ((gp : ℝ) / genusDenom gp gm)) := by
  have hPoint : ∀ᵐ x ∂μ,
      Tendsto (fun t => fourBlockCanonicalDensity gp gm
        (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x)) F
      (nhds (((gp : ℝ) / genusDenom gp gm) *
        (realHermitianBlock H0 (u0 x) (u0 x) / (gp : ℝ)))) := by
    filter_upwards [hu, hv] with x hU hV
    exact canonical_component_density_plus_tendsto F gp gm hgp hgm
      Hpp Hpm Hmp Hmm (fun t => u t x) (fun t => v t x)
      H0 Hminus0 (u0 x) hHpp hHpm hHmp hHmm hU hV
  exact moving_component_mass_tendsto F μ S
    (fun t x => fourBlockCanonicalDensity gp gm
      (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x))
    (fun x => realHermitianBlock H0 (u0 x) (u0 x) / (gp : ℝ))
    ((gp : ℝ) / genusDenom gp gm) bound
    hSMeas hMeas hBound hBoundIntegrable hInterior hPoint hNorm

end ArithCoh.Archimedean.WentworthReverse
end
