module

public import RequestProject.Archimedean.XSigmaAnalyticSurfaceData
public import RequestProject.Archimedean.HeatConstructedZetaExpansionIndependence

/-!
# `XSigmaAnalyticJConstant`: cited input C1, analytic-spin variant, for number-field curves

The analytic-spin variant of `XSigmaJConstant`: the spin structure is an analytic
`LineCocycle` + spin isomorphism on a holomorphic atlas of `X_σ` (`XSigmaAnalyticSurfaceData`),
with no algebraic line. **Stated, not proved, here.**

The `S`-determinant uses the eigenvalues of `D*D` on the spin `LineAtlas`, from the AtlasPort
stack of `jorgenson/branch`, vendored byte-identically (46 files, 8607 lines, all under
`RequestProject/Jorgenson/Surface/AtlasPort/`; blob hashes in
`verification/xsigma-analytic-j-constant-2026-11-14/RECEIPT.txt`):
ChartJacobian, FiniteCoefficientReconstruction, FiniteFormReconstruction,
FiniteFramePartition, FiniteGlobalDbar, FiniteL2Coordinates, FiniteLocalizedGraph,
FiniteOverlapTransport, FrameCoordinateDerivatives, GlobalLineDbar, GradedLineDolbeault,
IntegratedDbarOperator, IntegratedFiniteEquivalence, IntegratedFiniteFormEquivalence,
IntegratedFiniteFormNorms, IntegratedFiniteNorms, IntegratedFormCompletion,
IntegratedGlobalClosedRange, IntegratedGlobalGraph, IntegratedLaplacianEigenvectors,
IntegratedLineEnergy, IntegratedLinePairing, IntegratedResolventHilbertBasis,
IntegratedResolventSpectrum, IntegratedWeakAdjoint, IntegratedWeakResolvent,
LineEnergyChangeVariables, LineEnergyDefinite, LineL2Completion, LineL2Pairing,
LineMetricLocalBounds, LineMetricPairing, LineOneL2Hilbert, LineOneL2Pairing, OpenLineDbar,
OpenLineDescent, OriginalPatchEnergy, PartitionChartSupport, PartitionCoefficientTest,
PartitionDbar, PartitionEnergy, PartitionErrorBound, PartitionFormTest, SmoothAreaDensity,
SmoothLineDescent, SmoothLineMetric.

Its zeta function and determinant come from the scheme-free `HeatZetaBridge` on this
branch (`constructedZetaContinuation`, `twoTermZetaDerivativeValue`). That is the same construction
`complexFibreIntegratedZetaDeterminant` uses. It is applied to a `SpectralControl` and a `TwoTermExpansion`
of those eigenvalues. **`J` depends on neither** (`J_indep`, proved).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

namespace XSigmaAnalyticSurfaceData

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {κ : Type} [Fintype κ] [DecidableEq κ] (D : XSigmaAnalyticSurfaceData C σ hSmooth κ)
  (sc : HeatZetaBridge.SpectralControl D.eigenvalueS)
  (te : HeatZetaBridge.TwoTermExpansion D.eigenvalueS)

/-- The continued spectral zeta function of `D*D` on `S`. -/
def zetaS : ℂ → ℂ := (HeatZetaBridge.constructedZetaContinuation sc te).zeta

/-- `det′(D*D)` on `S` (zero modes omitted): `exp(−ζ_S′(0))`. -/
def detS : ℝ := Real.exp (-(deriv (D.zetaS sc te) 0).re)

/-- `log det′(D*D)` on `S`. -/
def logDetS : ℝ := Real.log (D.detS sc te)

/-- `ζ_S(0)`. -/
def zetaZeroS : ℝ := (D.zetaS sc te 0).re

/-- `log det′(4 D*D) = log det′(D*D) + log 4 · ζ_S(0)`. -/
def paperLogDetS : ℝ := D.logDetS sc te + Real.log 4 * D.zetaZeroS sc te

/-- `log det*(4 D*D)` on `O`, exactly as in `XSigmaSurfaceDataJ` (canonical unit metric). -/
def paperLogDetO : ℝ :=
  xSigmaPaperLogDet C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) D.PO D.A
    (complexFibreCanonicalUnitMetric C σ hSmooth)

/-- `vol`, the unnormalized total area of `A`, exactly as in `XSigmaSurfaceDataJ`. -/
def vol : ℝ :=
  (complexFibrePartitionHeatAreaIntegral C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
    D.PO D.A).re

/-- `‖θ[ε]‖²(0, Ω) = (det Im Ω)^{1/2} |θ[ε/2, ε'/2](0, Ω)|²`. -/
def thetaTerm : ℝ := xSigmaThetaCharNormSq D.period D.char

/-- **Jorgenson's `J`** of the analytic spin datum. -/
def J : ℝ :=
  4 * (D.paperLogDetS sc te + (D.paperLogDetO - Real.log D.vol) / 2 - Real.log D.thetaTerm)

/-! ### Unfolding -/

theorem logDetS_eq :
    D.logDetS sc te = -HeatZetaBridge.twoTermZetaDerivativeValue D.eigenvalueS te te.time := by
  unfold logDetS detS zetaS
  rw [Real.log_exp, HeatZetaBridge.constructedZetaContinuation_deriv_zero sc te,
    Complex.ofReal_re]

theorem zetaZeroS_eq :
    D.zetaZeroS sc te =
      te.constantTerm - (Nat.card (HeatZetaBridge.ZeroIndex D.eigenvalueS) : ℝ) := by
  unfold zetaZeroS zetaS
  rw [(HeatZetaBridge.constructedZetaContinuation sc te).zero_value]
  simp

theorem J_eq_expanded : D.J sc te = 4 * (D.logDetS sc te + Real.log 4 * D.zetaZeroS sc te +
    (D.paperLogDetO - Real.log D.vol) / 2 - Real.log D.thetaTerm) := rfl

/-! ### Independence of the spectral data -/

/-- The zeta function does not depend on the `SpectralControl` (definitionally). -/
theorem zetaS_control_indep (sc₁ sc₂ : HeatZetaBridge.SpectralControl D.eigenvalueS) :
    D.zetaS sc₁ te = D.zetaS sc₂ te := rfl

/-- **`J` does not depend on `(sc, te)`.** Via
`constructedZetaContinuation_eventuallyEq_zero_of_expansion` (which rests on
`SpectralControl.twoTermMellinZetaPoleRemoved_expansion_independent` and the cutoff-independence
lemmas): the two zeta functions agree near `0`, so do their values and derivatives at `0`. -/
theorem J_indep (sc₁ sc₂ : HeatZetaBridge.SpectralControl D.eigenvalueS)
    (te₁ te₂ : HeatZetaBridge.TwoTermExpansion D.eigenvalueS) :
    D.J sc₁ te₁ = D.J sc₂ te₂ := by
  have h : D.zetaS sc₁ te₁ =ᶠ[𝓝 (0 : ℂ)] D.zetaS sc₁ te₂ :=
    HeatZetaBridge.constructedZetaContinuation_eventuallyEq_zero_of_expansion sc₁ te₁ te₂
  change D.J sc₁ te₁ = D.J sc₁ te₂
  unfold J paperLogDetS logDetS detS zetaZeroS
  rw [h.deriv_eq, h.eq_of_nhds]

end XSigmaAnalyticSurfaceData

/-- **`XSigmaAnalyticJConstant g` (cited input C1, analytic-spin variant, restricted to
number-field curves; NOT proved here).**

There is a constant `a` such that for every number field `K`, every projective flat relative
curve `C` over `𝓞_K` with smooth generic fibre, every embedding `σ` with `X_σ` connected, and every
analytic spin datum `D` on `X_σ` (`XSigmaAnalyticSurfaceData`) that has `h⁰(S) = 0` and genus `g` on
the frame atlas of `D.PO`, the following holds. For every smooth area density `D.A` and every
symplectic marking `D.m`, `D.J sc te = a` for all spectral data `(sc, te)` of `D*D` on `S`, provided `g ≥ 3`.

Sources: Deligne, *Le déterminant de la cohomologie*, 11.3 (constancy for `g ≥ 3`); Jorgenson,
Theorem 1.2 / (1.14); Moret-Bailly and Faltings (1.7)–(1.10). This is the shared cited input C1
for `jorgenson/branch` (`CitedDeligneC1`), in its analytic-spin variant, for number-field curves.
It sits beside the algebraic-line variant `XSigmaJConstant`.

**Nothing in `J` is free.**
* `ε = D.char` is *the* characteristic with `IsSpinCharacteristic` (`char_spec`, `char_unique`).
* `Ω = periodMatrix D.m`.
* The `S`-metric is `(|h|²/A)^{1/2}` (`metricS`).
* The `S`-partition and area are `D.PO` and `D.A` read on the spin `LineAtlas`.
* The `O`-metric is the canonical unit metric, and the same `A` serves `O` and `S`.
* `J` does not depend on `(sc, te)` (`J_indep`).

**Normalization** (term for term Jorgenson's `surfacePaperJ`).
* `paperLogDet = logDet + log 4 · ζ(0)` on each side. This is `log det(4 • D*D)`, Jorgenson's `Δ`.
* `vol` is unnormalized: the total area of `A`.
* The θ-term is `xSigmaThetaCharNormSq Ω ε = (det Im Ω)^{1/2} |θ[ε/2, ε'/2](0,Ω)|²`.
* `J = 4 (paperLogDet_S + (paperLogDet_O − log vol)/2 − log ‖θ‖²)`. The `O`-part is literally that of
  `XSigmaSurfaceDataJ`.

**Non-vacuity.** Area densities and frame partitions of `O` exist (`xSigmaAnalytic_area_nonempty`,
`xSigmaAnalytic_partition_nonempty`). The following are **not** proved here:
* existence of an analytic spin datum on `X_σ`;
* existence of `sc` and `te` for the spin operator. On `jorgenson/branch` these come from the
  heat-trace stack that was not vendored; where none exist, the statement is empty for that `D`. -/
def XSigmaAnalyticJConstant (g : ℕ) : Prop :=
  ∃ a : ℝ, ∀ (K : Type) [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
    (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (D : XSigmaAnalyticSurfaceData C σ hSmooth (Fin g))
    (sc : HeatZetaBridge.SpectralControl D.eigenvalueS)
    (te : HeatZetaBridge.TwoTermExpansion D.eigenvalueS),
    D.Admissible g → 3 ≤ g → D.J sc te = a

section NonVacuity

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

/-- Smooth area densities of `X_σ` exist (the `A` field). -/
theorem xSigmaAnalytic_area_nonempty :
    Nonempty (ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)) :=
  xSigmaJ_areaDensity_nonempty C σ hSmooth

/-- Frame partitions of `O` exist (the `PO` field, hence the atlas). -/
theorem xSigmaAnalytic_partition_nonempty :
    Nonempty (ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) :=
  xSigmaJ_unitPartition_nonempty C σ hSmooth

end NonVacuity

end ArithCoh.Archimedean
