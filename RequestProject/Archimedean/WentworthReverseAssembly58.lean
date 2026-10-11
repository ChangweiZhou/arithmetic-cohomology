module

public import RequestProject.Archimedean.WentworthReverseAssembly
public import RequestProject.Archimedean.WentworthReverseNormal58
public import RequestProject.Archimedean.WentworthReversePositiveGenus

set_option autoImplicit false

/-!
# W08 reverse critical path: (4.5) + (5.3) + Stokes -> (5.8) -> Lemma 5.2

This eliminates the previous *assumed* normal-derivative limit at
(5.8). The remaining leaf hypotheses are the genuine geometric
Stokes and curvature identities, the source mass limits, BFK, the
Dirichlet disk factor and jump asymptotic, and (5.4)/(5.6)/(5.7).

The finite-dimensional algebra is shared with the older reverse
modules; it is not duplicated here.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open ArithCoh.Archimedean.Wentworth
open Filter

/-- The separating recurrence with equation (5.8) derived from the two
Arakelov mass limits and the two exact Stokes/curvature identities.
All other source leaves remain named and explicit. -/
theorem separating_recurrence_from_mass_and_curvature
    {α : Type*} (F : Filter α) [NeBot F]
    (ζd : ℝ) (actualC : ℕ → ℝ) (gp gm : ℕ)
    (hgp : 0 < gp) (hgm : 0 < gm)
    (deltaPlus deltaMinus logQPlus logQMinus : ℝ)
    (deltaT logQT L diskLogSq jumpLogRatio anomaly gluingDefect : α → ℝ)
    (curvature gradient geodesic normal : α → ℝ)
    (muTPlus muPlus bulkPlus fluxPlus : α → ℝ)
    (muTMinus muMinus bulkMinus fluxMinus : α → ℝ)
    (hPlus : GenusConstantRelation actualC gp deltaPlus logQPlus)
    (hMinus : GenusConstantRelation actualC gm deltaMinus logQMinus)
    (hFamily : ∀ t, GenusConstantRelation actualC (gp + gm)
      (deltaT t) (logQT t))
    (hDelta : Tendsto
      (fun t => deltaT t + deltaPlumbingCoefficient gp gm * L t) F
      (nhds (deltaPlus + deltaMinus)))
    (hGluing : ∀ t,
      logQT t = logQPlus + logQMinus -
        diskLogSq t - jumpLogRatio t + anomaly t + gluingDefect t)
    (hGluingDefect : Tendsto gluingDefect F (nhds 0))
    (hDisk : Tendsto
      (fun t => diskLogSq t + (1 / 3 : ℝ) * L t) F
      (nhds (diskLogConstant ζd)))
    (hJump : Tendsto jumpLogRatio F (nhds (-Real.log 2)))
    (hAnomalySplit : ∀ t,
      anomaly t = curvature t + gradient t + geodesic t + normal t)
    (h54 : Tendsto
      (fun t => curvature t - anomalyCurvatureCoefficient gp gm * L t) F
      (nhds 0))
    (h56 : Tendsto
      (fun t => gradient t - anomalyGradientCoefficient gp gm * L t) F
      (nhds 0))
    (h57 : Tendsto
      (fun t => geodesic t - anomalyGeodesicCoefficient gp gm * L t) F
      (nhds 0))
    (hNormalSplit : ∀ t, normal t =
      -(1 / (4 * Real.pi) : ℝ) * fluxPlus t +
      -(1 / (4 * Real.pi) : ℝ) * fluxMinus t)
    (hStokesPlus : ∀ t, fluxPlus t = bulkPlus t)
    (hCurvaturePlus : ∀ t,
      bulkPlus t = (4 * Real.pi) *
        ((((gp + gm : ℕ) : ℝ) - 1) * muTPlus t -
          ((gp : ℝ) - 1) * muPlus t))
    (hMuTPlus : Tendsto muTPlus F
      (nhds ((gp : ℝ) / genusDenom gp gm)))
    (hMuPlus : Tendsto muPlus F (nhds 1))
    (hStokesMinus : ∀ t, fluxMinus t = bulkMinus t)
    (hCurvatureMinus : ∀ t,
      bulkMinus t = (4 * Real.pi) *
        ((((gm + gp : ℕ) : ℝ) - 1) * muTMinus t -
          ((gm : ℝ) - 1) * muMinus t))
    (hMuTMinus : Tendsto muTMinus F
      (nhds ((gm : ℝ) / genusDenom gm gp)))
    (hMuMinus : Tendsto muMinus F (nhds 1)) :
    actualC (gp + gm) = actualC gp + actualC gm - wC0 ζd := by
  have h58 := normal_58_total_from_stokes_curvature_masses
    F gp gm hgp hgm
    muTPlus muPlus bulkPlus fluxPlus
    muTMinus muMinus bulkMinus fluxMinus normal
    hNormalSplit hStokesPlus hCurvaturePlus hMuTPlus hMuPlus
    hStokesMinus hCurvatureMinus hMuTMinus hMuMinus
  exact separating_recurrence_from_primary_gates F ζd actualC gp gm hgp hgm
    deltaPlus deltaMinus logQPlus logQMinus
    deltaT logQT L diskLogSq jumpLogRatio anomaly gluingDefect
    curvature gradient geodesic normal
    hPlus hMinus hFamily hDelta hGluing hGluingDefect hDisk hJump
    hAnomalySplit h54 h56 h57 h58

end ArithCoh.Archimedean.WentworthReverse
