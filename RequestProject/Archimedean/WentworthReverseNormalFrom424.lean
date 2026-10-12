module

public import RequestProject.Archimedean.WentworthReverseMass53

set_option autoImplicit false

/-!
# Wentworth W08 (4.24) -> (5.3) -> (5.8)

The earlier (5.8) normal anomaly producer no longer needs an
assumed canonical-measure mass limit. Instead this theorem invokes
the normalized holomorphic coefficient/period-block limits, the
changing-domain DCT and source normalization (4.1).

Only the actual geometric Stokes and curvature identities, original
abelian forms and the uniform neck bound remain as explicit leaves.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthReverse

open Filter MeasureTheory

theorem normal_58_from_424_and_stokes
    {τ X : Type*} [MeasurableSpace X]
    (F : Filter τ) [F.IsCountablyGenerated]
    (μ : Measure X) (S : τ → Set X)
    (gHere gOther : ℕ) (hHere : 0 < gHere) (hOther : 0 < gOther)
    (Hpp : τ → Fin gHere → Fin gHere → ℝ)
    (Hpm : τ → Fin gHere → Fin gOther → ℝ)
    (Hmp : τ → Fin gOther → Fin gHere → ℝ)
    (Hmm : τ → Fin gOther → Fin gOther → ℝ)
    (u : τ → X → Fin gHere → ℂ)
    (v : τ → X → Fin gOther → ℂ)
    (H0 : Fin gHere → Fin gHere → ℝ)
    (HOther0 : Fin gOther → Fin gOther → ℝ)
    (u0 : X → Fin gHere → ℂ)
    (bound : X → ℝ)
    (muHere bulkDelta outwardFlux : τ → ℝ)
    (hSMeas : ∀ t, MeasurableSet (S t))
    (hMeas : ∀ᶠ t in F,
      AEStronglyMeasurable
        ((S t).indicator (fun x => fourBlockCanonicalDensity gHere gOther
          (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x))) μ)
    (hBound : ∀ᶠ t in F, ∀ᵐ x ∂μ,
      ‖(S t).indicator (fun x => fourBlockCanonicalDensity gHere gOther
        (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x)) x‖ ≤ bound x)
    (hBoundIntegrable : Integrable bound μ)
    (hInterior : ∀ᵐ x ∂μ, ∀ᶠ t in F, x ∈ S t)
    (hHpp : ∀ i j, Tendsto (fun t => Hpp t i j) F (nhds (H0 i j)))
    (hHpm : ∀ i j, Tendsto (fun t => Hpm t i j) F (nhds 0))
    (hHmp : ∀ i j, Tendsto (fun t => Hmp t i j) F (nhds 0))
    (hHmm : ∀ i j, Tendsto (fun t => Hmm t i j) F (nhds (HOther0 i j)))
    (hu : ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun t => u t x i) F (nhds (u0 x i)))
    (hv : ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun t => v t x i) F (nhds 0))
    (hNorm : (∫ x,
      realHermitianBlock H0 (u0 x) (u0 x) / (gHere : ℝ) ∂μ) = 1)
    (hStokes : ∀ t, outwardFlux t = bulkDelta t)
    (hCurvature : ∀ t,
      bulkDelta t = (4 * Real.pi) *
        ((((gHere + gOther : ℕ) : ℝ) - 1) *
          (∫ x in S t, fourBlockCanonicalDensity gHere gOther
            (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x) ∂μ) -
          ((gHere : ℝ) - 1) * muHere t))
    (hMuHere : Tendsto muHere F (nhds 1)) :
    Tendsto (fun t => -(1 / (4 * Real.pi) : ℝ) * outwardFlux t) F
      (nhds (-(gOther : ℝ) / genusDenom gHere gOther)) := by
  let muT : τ → ℝ := fun t => ∫ x in S t,
    fourBlockCanonicalDensity gHere gOther
      (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x) ∂μ
  have hMuT : Tendsto muT F
      (nhds ((gHere : ℝ) / genusDenom gHere gOther)) :=
    canonical_component_mass_from_424 F μ S gHere gOther hHere hOther
      Hpp Hpm Hmp Hmm u v H0 HOther0 u0 bound
      hSMeas hMeas hBound hBoundIntegrable hInterior
      hHpp hHpm hHmp hHmm hu hv hNorm
  exact normal_58_from_stokes_curvature_masses F
    gHere gOther hHere hOther muT muHere bulkDelta outwardFlux
    hStokes hCurvature hMuT hMuHere

end ArithCoh.Archimedean.WentworthReverse
end
