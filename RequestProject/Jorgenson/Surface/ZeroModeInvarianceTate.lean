module

public import RequestProject.Jorgenson.Surface.ZeroModeInvariance
public import RequestProject.Jorgenson.Degeneration.TateGenusOneVanishing

/-!
# Applications of zero-mode invariance

* `surfacePaperJ_metric_independent''`: metric independence of J on a connected surface with
  spin structure, needing `h⁰(S) = 0` at **one** metric only (`zeroModeCard_metric_indep`
  transports it to the other).
* `tate_plumbingPaperJ_eq_zero_uncond`: C1′ without hypotheses — `h⁰(S) = 0` at the grafted
  metric follows from `tateFlat_spin_zeroModes` (flat metric).
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.ZeroModeInvariance
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  (S : FiniteHolAtlas M) (Q : SpinAtlas S) (A : AtlasMetric S.chart)
  (W : ComplexFibreSmoothWeight (surfaceScalarAtlas S))

/-- **Metric independence of J, `h⁰` at one metric only.** -/
theorem surfacePaperJ_metric_independent'' (hconn : ConnectedSpace M)
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q A) (spinAnalyticMetric Q A))) = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℂ) (α β : ι → ℝ) :
    surfacePaperJ S Q (conformalAtlasMetric S A W) Ω α β = surfacePaperJ S Q A Ω α β :=
  surfacePaperJ_metric_independent' S Q A W hconn h0 (zeroModeCard_eq_zero_of _ _ _ _ _ _ h0)
    Ω α β

/-- The same with `h⁰ = 0` assumed for an arbitrary `(P', A', H')` on the spin line. -/
theorem surfacePaperJ_metric_independent_of_zeroModes (hconn : ConnectedSpace M)
    (P' : ComplexFibreFiniteFramePartition (spinLineAtlas Q))
    (A' : ComplexFibreSmoothAreaDensity (spinLineAtlas Q))
    (H' : ComplexFibreSmoothLineCoefficientMetric (spinLineAtlas Q))
    (h0 : Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q) P' A' H')) = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℂ) (α β : ι → ℝ) :
    surfacePaperJ S Q (conformalAtlasMetric S A W) Ω α β = surfacePaperJ S Q A Ω α β :=
  surfacePaperJ_metric_independent'' S Q A W hconn (zeroModeCard_eq_zero_of _ _ _ _ _ _ h0) Ω α β

end ArithCoh.Archimedean.AtlasPort.PaperJ

namespace ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.ZeroModeInvariance
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

/-- `h⁰(S) = 0` for Codex's plumbed spin line at the grafted metric. -/
theorem tate_grafted_spin_zeroModes (τ : Parameter)
    (A : AtlasMetric (baseMetricChart (X := ProjLine))) :
    Nat.card (HeatZetaBridge.ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
      (plumbingSpinLineAtlas tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁ tateP1_he₂
        tateP1_hcharts)
      (plumbingSpinAnalyticPartition tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁
        tateP1_he₂ tateP1_hcharts)
      (plumbingSpinAnalyticArea tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁
        tateP1_he₂ tateP1_hcharts A)
      (plumbingSpinAnalyticMetric tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁
        tateP1_he₂ tateP1_hcharts A))) = 0 :=
  zeroModeCard_eq_zero_of _ _ _ _ _ _ (tateFlat_spin_zeroModes τ)

/-- **C1′ unconditionally**: J of every Tate plumbing fibre with the grafted metric vanishes. -/
theorem tate_plumbingPaperJ_eq_zero_uncond (τ : Parameter)
    (A : AtlasMetric (baseMetricChart (X := ProjLine))) :
    plumbingPaperJ tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁ tateP1_he₂
      tateP1_hcharts A (tateOmega τ) (tateCharA τ) (tateCharB τ) = 0 :=
  tate_plumbingPaperJ_eq_zero τ A (tate_grafted_spin_zeroModes τ A)

/-- The same with the period written as `τ′ = tatePeriod τ`. -/
theorem tate_plumbingPaperJ_eq_zero_uncond' (τ : Parameter)
    (A : AtlasMetric (baseMetricChart (X := ProjLine))) :
    plumbingPaperJ tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁ tateP1_he₂
      tateP1_hcharts A !![tatePeriod τ]
      (fun _ => (genusOneSpinCharacteristic (tateSpinKind τ)).1)
      (fun _ => (genusOneSpinCharacteristic (tateSpinKind τ)).2) = 0 :=
  tate_plumbingPaperJ_eq_zero' τ A (tate_grafted_spin_zeroModes τ A)

end ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
