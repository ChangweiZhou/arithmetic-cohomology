module

public import RequestProject.Archimedean.AnalyticSurfaceData
public import RequestProject.Archimedean.HeatConstructedZetaExpansionIndependence
public import RequestProject.Archimedean.HeatTwoTermZetaDerivative
public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionHeatTraceCoefficients

/-!
# `AnalyticJConstant`: cited input C1 over `ℂ`, for any compact connected Riemann surface

`AnalyticJConstant g` is `XSigmaAnalyticJConstant g` with `X_σ` replaced by an arbitrary compact
Hausdorff carrier `M` with a finite holomorphic atlas (`AnalyticSurfaceData`). **Stated, not proved,
here.** Both determinants, `vol` and the θ-term go through the shared / vendored AtlasPort
`LineAtlas` layer; no `complexFibre*` (scheme-side) object is used.

* `S`: the eigenvalues of `D*D` on `D.lineAtlas` (spin metric `(|h|²/A)^{1/2}`).
* `O`: the eigenvalues of `D*D` on `D.lineAtlasO` (trivial cocycle, unit metric).
* `ζ`, `log det′`: `HeatZetaBridge.constructedZetaContinuation` of a `SpectralControl` and a
  `TwoTermExpansion` of those eigenvalues (the construction behind
  `complexFibreIntegratedZetaDeterminant`). The Dirichlet series runs over `PositiveIndex`
  (eigenvalue `≠ 0`) and `ζ(0) = constantTerm − #ZeroIndex`, so zero modes are excluded on both
  sides (`det*` on `O`, whose kernel is the constants; `det′` on `S`). `J` depends on none of the
  spectral data (`J_indep`).
* `vol = Re Σₖ ∫ ρₖ Aₖ` is AtlasPort's `complexFibrePartitionHeatAreaIntegral`
  (`vol_eq_sum_integral`).

Vendored for this file, byte-identically from `jorgenson/branch` (blob hashes in
`verification/analytic-j-constant-2026-11-14/RECEIPT.txt`): `Surface/AtlasScalar` and its closure
`Degeneration/{PlumbingHolomorphic,GluingAtlas,PlumbingCharts,PlumbingGluing,PlumbingCompactness,
PlumbingFamily}`, and `Surface/AtlasPort/PartitionHeatTraceCoefficients`, on top of the 46 AtlasPort
files vendored for `XSigmaAnalyticJConstant`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace ArithCoh.Archimedean

/-- `‖θ[ε]‖²(0, Ω) = (det Im Ω)^{1/2} |θ[ε/2, ε'/2](0, Ω)|²`: the body of `xSigmaThetaCharNormSq`
(equal to it by `rfl`), with no `X_σ` import. -/
def analyticThetaCharNormSq {κ : Type} [Fintype κ] [DecidableEq κ] (Ω : Matrix κ κ ℂ)
    (ε : ArithCoh.Theta.HalfChar κ) : ℝ :=
  Real.sqrt (Ω.map Complex.im).det * ‖ε.theta Ω 0‖ ^ 2

section PaperLogDet

open HeatZetaBridge

variable {ι : Type*} {e : ι → ℝ} (sc : SpectralControl e) (te : TwoTermExpansion e)

/-- `log det(c • Δ)` with zero modes omitted, for `c = 4`: `log det′ Δ + log 4 · ζ(0)`, where
`log det′ Δ = log exp(−Re ζ′(0))` and `ζ = (constructedZetaContinuation sc te).zeta`; term for term
`xSigmaPaperLogDet`. -/
def analyticPaperLogDet : ℝ :=
  Real.log (Real.exp (-(deriv (constructedZetaContinuation sc te).zeta 0).re)) +
    Real.log 4 * ((constructedZetaContinuation sc te).zeta 0).re

theorem analyticPaperLogDet_eq :
    analyticPaperLogDet sc te = -twoTermZetaDerivativeValue e te te.time +
    Real.log 4 * (te.constantTerm - (Nat.card (ZeroIndex e) : ℝ)) := by
  unfold analyticPaperLogDet
  rw [Real.log_exp, constructedZetaContinuation_deriv_zero sc te,
    (constructedZetaContinuation sc te).zero_value, Complex.ofReal_re]
  simp

/-- `analyticPaperLogDet` does not depend on the spectral data. -/
theorem analyticPaperLogDet_indep (sc₁ sc₂ : SpectralControl e) (te₁ te₂ : TwoTermExpansion e) :
    analyticPaperLogDet sc₁ te₁ = analyticPaperLogDet sc₂ te₂ := by
  have h : (constructedZetaContinuation sc₁ te₁).zeta =ᶠ[𝓝 (0 : ℂ)]
      (constructedZetaContinuation sc₁ te₂).zeta :=
    constructedZetaContinuation_eventuallyEq_zero_of_expansion sc₁ te₁ te₂
  change analyticPaperLogDet sc₁ te₁ = analyticPaperLogDet sc₁ te₂
  unfold analyticPaperLogDet
  rw [h.deriv_eq, h.eq_of_nhds]

end PaperLogDet

namespace AnalyticSurfaceData

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {κ : Type} [Fintype κ] [DecidableEq κ] (D : AnalyticSurfaceData M κ)
  (scS : HeatZetaBridge.SpectralControl D.eigenvalueS)
  (teS : HeatZetaBridge.TwoTermExpansion D.eigenvalueS)
  (scO : HeatZetaBridge.SpectralControl D.eigenvalueO)
  (teO : HeatZetaBridge.TwoTermExpansion D.eigenvalueO)

/-- `log det′(4 D*D)` on `S`. -/
def paperLogDetS : ℝ := analyticPaperLogDet scS teS

/-- `log det*(4 D*D)` on `O` (canonical unit metric). -/
def paperLogDetO : ℝ := analyticPaperLogDet scO teO

/-- `vol`, the unnormalized total area of `A` (AtlasPort's heat area coefficient). -/
def vol : ℝ := (AtlasPort.complexFibrePartitionHeatAreaIntegral D.lineAtlasO D.partition D.A).re

/-- `‖θ[ε]‖²(0, Ω)` at `Ω = D.period`, `ε = D.char`. -/
def thetaTerm : ℝ := analyticThetaCharNormSq D.period D.char

/-- **Jorgenson's `J`** of the analytic surface datum. -/
def J : ℝ :=
  4 * (D.paperLogDetS scS teS + (D.paperLogDetO scO teO - Real.log D.vol) / 2 -
    Real.log D.thetaTerm)

/-- **`J` does not depend on the spectral data** of `S` or of `O`. -/
theorem J_indep (scS₁ scS₂ : HeatZetaBridge.SpectralControl D.eigenvalueS)
    (teS₁ teS₂ : HeatZetaBridge.TwoTermExpansion D.eigenvalueS)
    (scO₁ scO₂ : HeatZetaBridge.SpectralControl D.eigenvalueO)
    (teO₁ teO₂ : HeatZetaBridge.TwoTermExpansion D.eigenvalueO) :
    D.J scS₁ teS₁ scO₁ teO₁ = D.J scS₂ teS₂ scO₂ teO₂ := by
  unfold J paperLogDetS paperLogDetO
  rw [analyticPaperLogDet_indep scS₁ scS₂ teS₁ teS₂,
    analyticPaperLogDet_indep scO₁ scO₂ teO₁ teO₂]

theorem J_eq_expanded : D.J scS teS scO teO =
    4 * (-HeatZetaBridge.twoTermZetaDerivativeValue D.eigenvalueS teS teS.time +
      Real.log 4 * (teS.constantTerm - (Nat.card (HeatZetaBridge.ZeroIndex D.eigenvalueS) : ℝ)) +
      (-HeatZetaBridge.twoTermZetaDerivativeValue D.eigenvalueO teO teO.time +
        Real.log 4 * (teO.constantTerm - (Nat.card (HeatZetaBridge.ZeroIndex D.eigenvalueO) : ℝ)) -
        Real.log D.vol) / 2 - Real.log D.thetaTerm) := by
  unfold J paperLogDetS paperLogDetO
  rw [analyticPaperLogDet_eq, analyticPaperLogDet_eq]

/-- **`vol = Σₖ ∫ ρₖ Aₖ`**, `ρₖ` the chart-read partition weight (as `XSigmaSurfaceData`'s). -/
theorem vol_eq_sum_integral : D.vol = ∑ k : D.partition.frames,
    ∫ z : ℂ, AtlasPort.complexFibrePartitionChartWeight D.lineAtlasO D.partition k z *
      D.A.weight k.val z := by
  unfold vol AtlasPort.complexFibrePartitionHeatAreaIntegral
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (fun z : ℂ => AtlasPort.complexFibrePartitionComplexWeightTest D.lineAtlasO
      D.partition k z * (D.A.weight k.val z : ℂ)) = fun z =>
      ((AtlasPort.complexFibrePartitionChartWeight D.lineAtlasO D.partition k z *
        D.A.weight k.val z : ℝ) : ℂ) := by
    funext z; push_cast; rfl
  rw [h, integral_complex_ofReal, Complex.ofReal_re]

end AnalyticSurfaceData

/-- **`AnalyticJConstant g` (cited input C1 over `ℂ`; NOT proved here).**

There is a constant `a` such that for every compact Hausdorff `M` and every analytic surface datum
`D` on it (`AnalyticSurfaceData`: a finite holomorphic atlas, a spin cocycle with its spin
isomorphism, a frame partition, an area density `A` and a symplectic marking) with `M` connected,
`h⁰(S) = 0` and genus `g ≥ 3`, `D.J scS teS scO teO = a` for all spectral data of `D*D` on `S`
and on `O`. That is, `J` is independent of the Riemann surface, the even non-vanishing spin
structure, the metric and the marking.

Sources: Deligne, *Le déterminant de la cohomologie*, 11.3 / 11.4; Jorgenson, Theorem 1.2 /
(1.14); Moret-Bailly and Faltings (1.7)–(1.10). This is the shared cited input C1 for
`jorgenson/branch` (`CitedDeligneC1`), directly over `ℂ`. It **supersedes the number-field
restriction** (Jorgenson decision, 2026-11-14); `XSigmaJConstant` and `XSigmaAnalyticJConstant` are
kept for compatibility. `XSigmaAnalyticJConstant` is the special case `M = ComplexRationalPoint C σ`
*modulo* identifying its scheme-side `O`-determinant and `vol` (`complexFibre*` stack) with the
AtlasPort ones used here. That identification (a unitary equivalence intertwining the resolvents)
is **open**, so `AnalyticJConstant g → XSigmaAnalyticJConstant g` is not proved.

**Nothing in `J` is free.** `ε = D.char` is *the* `IsSpinCharacteristic` (`char_spec`,
`char_unique`); `Ω = periodMatrix D.m`; the `S`-metric is `(|h|²/A)^{1/2}` (`metricS`); the
`O`-metric is the unit metric (`metricO_weight`); the same `A` and partition serve `O` and `S`;
`J` does not depend on `(scS, teS, scO, teO)` (`J_indep`).

**Normalization** (term for term Jorgenson's `surfacePaperJ` / `paperJ`):
`paperLogDet = logDet + log 4 · ζ(0)` on each side (`log det(4 • D*D)`, Jorgenson's `Δ`); `vol`
unnormalized; θ-term `analyticThetaCharNormSq Ω ε = xSigmaThetaCharNormSq Ω ε`;
`J = 4 (paperLogDet_S + (paperLogDet_O − log vol)/2 − log ‖θ[ε]‖²)`.

**Non-vacuity.** Partitions and area densities exist on any atlas (`analytic_partition_nonempty`,
`analytic_area_nonempty`). Not proved here: existence of a spin datum with `h⁰ = 0` and of a
marking on a given atlas, and existence of spectral data `(sc, te)` (on `jorgenson/branch` from its
unvendored heat-trace stack); where none exist the statement is empty for that `D`. -/
def AnalyticJConstant (g : ℕ) : Prop :=
  ∃ a : ℝ, ∀ (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M]
    (D : AnalyticSurfaceData M (Fin g))
    (scS : HeatZetaBridge.SpectralControl D.eigenvalueS)
    (teS : HeatZetaBridge.TwoTermExpansion D.eigenvalueS)
    (scO : HeatZetaBridge.SpectralControl D.eigenvalueO)
    (teO : HeatZetaBridge.TwoTermExpansion D.eigenvalueO),
    D.Admissible g → 3 ≤ g → D.J scS teS scO teO = a

section NonVacuity

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  (S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas M)

/-- Frame partitions exist on any finite holomorphic atlas (the `partition` field). -/
theorem analytic_partition_nonempty : Nonempty (AtlasPort.ComplexFibreFiniteFramePartition
    (AtlasPort.scalarLineAtlas S.chart S.cover S.holo)) :=
  AtlasPort.exists_scalarFramePartition S.chart S.cover S.holo

/-- Smooth area densities exist on any finite holomorphic atlas (the `A` field). -/
theorem analytic_area_nonempty : Nonempty (AtlasPort.ComplexFibreSmoothAreaDensity
    (AtlasPort.scalarLineAtlas S.chart S.cover S.holo)) :=
  (analytic_partition_nonempty S).map (AtlasPort.complexFibreSmoothAreaDensityOfPartition _)

end NonVacuity

end ArithCoh.Archimedean
