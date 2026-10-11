module

public import RequestProject.Archimedean.ComplexFibreIntegratedHeatZeroModes
public import RequestProject.Archimedean.ComplexFibreAreaScalingResolventMultiplicities

/-!
# True zero-mode multiplicity invariance for geometric area scaling

The existing zero-index equivalence identifies the original heat zero
modes with the 1-eigenspace of its actual compact resolvent. The
checked cA resolvent multiplicity theorem at Laplacian eigenvalue zero
then proves zero-mode cardinality equality. No chosen bijection between
the original and scaled *full* spectral index types is introduced.

This is needed to compare the positive heat traces and Mellin/zeta
continuations after the all-time full geometric heat-trace identity.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance scaledHeatZeroPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "ev0" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  C σ hSmooth L P A H
local notation "ev1" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  C σ hSmooth L P A1 H

/-- The original and literal scaled complex-curve heat operators have
EXACTLY the same number of harmonic zero modes, derived from the
actual zero-resolvent correspondence and verified eigenspace finrank
transport. This is integer equality, not rationalized Picard equality. -/
theorem complexFibreAreaScale_heatZeroIndex_card :
    Nat.card (HeatZetaBridge.ZeroIndex ev1) =
      Nat.card (HeatZetaBridge.ZeroIndex ev0) := by
  rw [complexFibreIntegratedHeatZeroIndex_card_resolventOne
    C σ hSmooth L P A1 H,
    complexFibreIntegratedHeatZeroIndex_card_resolventOne
      C σ hSmooth L P A H]
  have hr := complexFibreIntegratedResolventEigenspace_areaScale_finrank
    C σ hSmooth L P A H c hc (0 : ℂ) (by norm_num) (by norm_num)
  rw [mul_zero, add_zero, inv_one, add_zero, inv_one] at hr
  exact hr.symm

end ArithCoh.Archimedean
