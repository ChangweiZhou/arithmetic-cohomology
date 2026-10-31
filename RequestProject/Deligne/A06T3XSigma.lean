import RequestProject.Deligne.ChartXSigma
import RequestProject.ProjectiveFiniteness.AffineQuasicoherent
import RequestProject.ClosedImmersion.LocalFrameQuasicoherent

/-!
# A06 T3d: `h⁰(X_σ, 𝒪) = h¹(X_σ, ω)` (the other degree of rank Serre duality on `X_σ`)

M13 proved `h¹(X_σ, 𝒪) = h⁰(X_σ, ω)` (FRR's `ArakelovAlgebraicSerreDualityRank`). Target 3 needs
the rank of `H¹(X, ω)`, i.e. `h¹(X_σ, ω)` after FRR's `arithmeticPointH1`. This module proves the
degree-swapped equality on the same chart.
* `omega_affine_H1`: `H¹(W, omegaAdj|_{X_σ}) = 0` on affine `W` (quasicoherent, from local frames).
* `finrank_h0_unit_eq_h1_omega_of_dualChart`: from any `ComplexFibreDualChart`; `𝒪` side by
  `hr0Equiv` + `sD_cech_iso`, `ω` side by `hr1Equiv`, then `SerreData.finrank_h1_dual_eq_h0`.
* **`finrank_h0_unit_eq_h1_omega_proof C σ hSmooth e`**: the same inputs as M13's
  `arakelovAlgebraicSerreDualityRank_proof` (`hSmooth`, FRR's `e = omegaAdjKaehlerIso C σ hSmooth`).
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.RelativeCanonical ArithCoh.Archimedean
  ArithCoh.Deligne.RR.P1C

namespace ArithCoh.Deligne.A06.T3

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

theorem omega_affine_H1 {W : (complexFibre C₀ σ).Opens} (hW : IsAffineOpen W) :
    Subsingleton ((modAb (complexLine C₀ σ (omegaAdj C))).H' 1 W) := by
  haveI := ArithCoh.ClosedImmersion.isQuasicoherent_of_localRankOneFrames _
    (complexLine_locallyRankOne C₀ σ _ (omegaAdj_locallyRankOne C))
  exact ArithCoh.ProjectiveFiniteness.affine_Hq_subsingleton_of_isQuasicoherent _ hW 1 one_pos

variable {C σ}

theorem finrank_h0_unit_eq_h1_omega_of_dualChart
    {Ch : SchemeP1Chart (baseHom (complexFibreMap C₀ σ))}
    [Module.Finite ℂ[X] Ch.A0] [Module.IsTorsionFree ℂ[X] Ch.A0]
    [Module.Finite ℂ[X] Ch.A1] [Module.IsTorsionFree ℂ[X] Ch.A1]
    (W : ComplexFibreDualChart C σ Ch) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 0) =
      Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 1) :=
  ((hr0Equiv Ch.sup Ch.unitSections).trans (sD_cech_iso Ch.cover 1).cohH0Equiv.symm).finrank_eq.trans
    ((sD Ch.cover 1).finrank_h1_dual_eq_h0.symm.trans
      (hr1Equiv Ch.sup (omega_affine_H1 C σ Ch.affU) (omega_affine_H1 C σ Ch.affV)
        W.Sω).finrank_eq.symm)

variable (C σ)

/-- **`h⁰(X_σ, 𝒪) = h¹(X_σ, omegaAdj)`**, from `hSmooth` and FRR's
`e = omegaAdjKaehlerIso C σ hSmooth` (the inputs of `arakelovAlgebraicSerreDualityRank_proof`). -/
theorem finrank_h0_unit_eq_h1_omega_proof
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (e : complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C) ≅
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ).kaehler) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 0) =
      Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 1) := by
  haveI := complexFibreMap_isProper C₀ σ
  haveI := complexFibreMap_smoothOfRelativeDimensionOne C₀ σ hSmooth
  let Ch := XC.chart C₀ σ hSmooth
  haveI := SchemeP1Chart.finite0 (complexFibreMap C₀ σ) Ch
  haveI := SchemeP1Chart.finite1 (complexFibreMap C₀ σ) Ch
  haveI := SchemeP1Chart.torsionFree0 (complexFibreMap C₀ σ) Ch
  haveI := SchemeP1Chart.torsionFree1 (complexFibreMap C₀ σ) Ch
  exact finrank_h0_unit_eq_h1_omega_of_dualChart
    ((kaehlerTraceChart C σ hSmooth Ch).toTraceDualChart e).toDualChart

end ArithCoh.Deligne.A06.T3
