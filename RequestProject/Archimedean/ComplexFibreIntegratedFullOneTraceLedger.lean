module

public import RequestProject.Archimedean.ComplexFibreIntegratedFullOneSpectrum
public import RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneSpectralSums
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatZeroModes

/-!
# Exact numerical spectral trace ledger for the original degree-one eigenbasis

The new full degree-one Hilbert basis is built from the normalized actual
unbounded TT* eigenvectors plus the genuinely finite weak harmonic H¹ space.
The original degree-zero heat series and two-term expansion are already
constructed in the accepted heat-to-zeta stream.

This file defines the degree-one *spectral eigenvalue sum*, separating its
finite zero modes from the positive part. It proves the exact shift from
the accepted degree-zero spectral trace:

  θ₁,series(t) + dim(H⁰) = θ₀(t) + dim(H¹).

Here the degree-zero zero-mode count is the actual Nat.card ZeroIndex of
the published spectral control. We do NOT identify this new numerical
sum with Tr(exp(-t TT*)) as a heat-semigroup operator; that is a separate
functional-calculus/uniqueness theorem. This file also does not assert GAGA,
Bott--Chern, Mumford normalization, or geometric Quillen isometry.

DRAFT: dependent on preceding new uncompiled sources, requires the focused
Lean kernel and logical-dependency audit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance fullOneTraceLedgerPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "Q" => LinearMap.range
  (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H).toLinearMap
local notation "S" => complexFibreIntegratedHeatSpectralControl C σ hSmooth L P A H

/-- Exactly the finite number of *actual weak harmonic H¹* directions,
obtained from the accepted adjoint graph compactness theorem. -/
def complexFibreIntegratedOneHarmonicMultiplicity : ℕ :=
  Module.finrank ℂ (Qᗮ)

/-- Numerical trace defined by the positive eigenvalues of the actual
degree-one basis and the finite zero-mode multiplicity. This is not yet
an operator trace identity for a constructed degree-one heat semigroup. -/
def complexFibreIntegratedFullOneSpectralTrace (t : ℝ) : ℝ :=
  (complexFibreIntegratedOneHarmonicMultiplicity C σ hSmooth L P A H : ℝ) +
    ∑' i : {i : I // i.1 ≠ 1}, Real.exp (-t * ev i.val)

/-- Positive degree-one heat eigenvalue sum equals exactly the accepted
positive degree-zero sum, with no reindexing multiplicity loss. -/
theorem complexFibreIntegratedFullOneSpectralTrace_positivePart (t : ℝ) :
    complexFibreIntegratedFullOneSpectralTrace C σ hSmooth L P A H t =
      (complexFibreIntegratedOneHarmonicMultiplicity C σ hSmooth L P A H : ℝ) +
        ∑' i : HeatZetaBridge.PositiveIndex ev,
          Real.exp (-t * ev i.val) := by
  unfold complexFibreIntegratedFullOneSpectralTrace
  rw [complexFibreIntegratedPositiveOneHeatSeries_eq C σ hSmooth L P A H t]

/-- The exact non-circular zero-mode shift. A trace-of-heat-semigroup
identification is deliberately NOT among the inputs or conclusions. -/
theorem complexFibreIntegratedFullOneSpectralTrace_zeroModeLedger
    {t : ℝ} (ht : 0 < t) :
    complexFibreIntegratedFullOneSpectralTrace C σ hSmooth L P A H t +
      (Nat.card (HeatZetaBridge.ZeroIndex ev) : ℝ) =
    HeatZetaBridge.spectralTrace ev t +
      (complexFibreIntegratedOneHarmonicMultiplicity C σ hSmooth L P A H : ℝ) := by
  rw [complexFibreIntegratedFullOneSpectralTrace_positivePart C σ hSmooth L P A H t,
    (S).trace_eq_zeroModes_add_positive ht]
  ring

/-- Equivalently, the difference of the two numerical heat-eigenvalue
sums is the constant H¹-H⁰ harmonic multiplicity shift. -/
theorem complexFibreIntegratedFullOneSpectralTrace_sub_zero
    {t : ℝ} (ht : 0 < t) :
    complexFibreIntegratedFullOneSpectralTrace C σ hSmooth L P A H t -
      HeatZetaBridge.spectralTrace ev t =
    (complexFibreIntegratedOneHarmonicMultiplicity C σ hSmooth L P A H : ℝ) -
      (Nat.card (HeatZetaBridge.ZeroIndex ev) : ℝ) := by
  have h := complexFibreIntegratedFullOneSpectralTrace_zeroModeLedger
    C σ hSmooth L P A H ht
  linarith

/-- The exact weak-Hodge index correction to the spectral heat series.
Both H⁰ and H¹ are the *actual* weak graph/cohomology constructions:
the left correction equals dim(weak H¹) - dim(weak H⁰).

This is a numerical eigenvalue-series equality, NOT the still-open
identification of the degree-one heat-operator trace. -/
theorem complexFibreIntegratedFullOneSpectralTrace_weakHodgeIndex
    {t : ℝ} (ht : 0 < t) :
    complexFibreIntegratedFullOneSpectralTrace C σ hSmooth L P A H t -
      HeatZetaBridge.spectralTrace ev t =
    (Module.finrank ℂ (ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H) : ℝ) -
      (Module.finrank ℂ (complexFibreIntegratedHarmonicKernel
        C σ hSmooth L P A H) : ℝ) := by
  rw [complexFibreIntegratedFullOneSpectralTrace_sub_zero
        C σ hSmooth L P A H ht,
      complexFibreIntegratedOneHarmonicMultiplicity,
      ← (complexFibreIntegratedWeakL2H1EquivOrthogonal
        C σ hSmooth L P A H).finrank_eq,
      complexFibreIntegratedHeatZeroIndex_card_harmonicKernel C σ hSmooth L P A H]


end ArithCoh.Archimedean
