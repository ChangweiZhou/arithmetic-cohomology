module

public import RequestProject.Archimedean.WentworthReverseEnvelope53

set_option autoImplicit false

/-!
# W08 (5.3) moving-domain mass with NO separately postulated DCT envelope

The source data are exactly: the (4.24) period-block and differential
coefficient limits, the pointwise finite uniform inverse-period and
collar coefficient bounds, the reference canonical mass normalization,
and the fact that the limiting compact surface carries a finite smooth
measure. A constant integrable envelope is built in this proof.

All period/abelian data still require identification with the original
plumbing geometry; no such identification is hidden in this source.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthReverse

open Filter MeasureTheory

theorem canonical_component_mass_from_424_uniform
    {τ X : Type*} [MeasurableSpace X]
    (F : Filter τ) [F.IsCountablyGenerated]
    (μ : Measure X) [IsFiniteMeasure μ]
    (S : τ → Set X)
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
    (K U : ℝ) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hSMeas : ∀ t, MeasurableSet (S t))
    (hMeas : ∀ᶠ t in F,
      AEStronglyMeasurable
        ((S t).indicator (fun x => fourBlockCanonicalDensity gp gm
          (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x))) μ)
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
      realHermitianBlock H0 (u0 x) (u0 x) / (gp : ℝ) ∂μ) = 1)
    (hHppBound : ∀ᶠ t in F, ∀ i j, |Hpp t i j| ≤ K)
    (hHpmBound : ∀ᶠ t in F, ∀ i j, |Hpm t i j| ≤ K)
    (hHmpBound : ∀ᶠ t in F, ∀ i j, |Hmp t i j| ≤ K)
    (hHmmBound : ∀ᶠ t in F, ∀ i j, |Hmm t i j| ≤ K)
    (huBound : ∀ᶠ t in F, ∀ x, x ∈ S t → ∀ i, ‖u t x i‖ ≤ U)
    (hvBound : ∀ᶠ t in F, ∀ x, x ∈ S t → ∀ i, ‖v t x i‖ ≤ U) :
    Tendsto (fun t => ∫ x in S t,
      fourBlockCanonicalDensity gp gm
        (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x) ∂μ) F
      (nhds ((gp : ℝ) / genusDenom gp gm)) := by
  let bound : X → ℝ := fun _ =>
    2 * genusDenom gp gm * K * U ^ 2
  have hBound : ∀ᶠ t in F, ∀ᵐ x ∂μ,
      ‖(S t).indicator (fun x => fourBlockCanonicalDensity gp gm
        (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x)) x‖ ≤
          bound x := by
    filter_upwards [hHppBound, hHpmBound, hHmpBound, hHmmBound,
      huBound, hvBound] with t hpp hpm hmp hmm huB hvB
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ S t
    · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs]
      exact fourBlockCanonicalDensity_uniform_bound gp gm hgp hgm
        (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x)
        K U hK hU hpp hpm hmp hmm (huB x hx) (hvB x hx)
    · simp only [Set.indicator_of_notMem hx, norm_zero]
      have hDen : 0 < genusDenom gp gm := genusDenom_pos gp gm hgp hgm
      dsimp [bound]
      positivity
  have hIntegrable : Integrable bound μ :=
    canonical_fourBlock_majorant_integrable μ gp gm K U
  exact canonical_component_mass_from_424 F μ S gp gm hgp hgm
    Hpp Hpm Hmp Hmm u v H0 Hminus0 u0 bound
    hSMeas hMeas hBound hIntegrable hInterior
    hHpp hHpm hHmp hHmm hu hv hNorm

end ArithCoh.Archimedean.WentworthReverse
end
