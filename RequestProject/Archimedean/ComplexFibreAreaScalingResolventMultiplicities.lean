module

public import RequestProject.Archimedean.ComplexFibreAreaScalingLaplacianEigenEquiv

/-!
# The genuine geometric resolvent eigenspace multiplicities under area scaling

This uses the already proved equality of the original unbounded
T*T eigenspace with the ACTUAL weak compact-resolvent eigenspace,
and the newly constructed geometrical T*T eigenspace equivalence.
It does not identify two arbitrarily indexed Hilbert bases and does not
invent a spectrum-scaling field in a modelled spectral-control structure.

The shift-nonzero conditions are explicit: for a true positive
Laplacian eigenvalue they follow from positivity. They are not
independent Riemann--Roch or Quillen hypotheses.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance areaScaleResMultiplicityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc

/-- Actual geometric compact resolvent eigenspace multiplicities under cA.
This compares true (1+T*T)^(-1), not a copied sequence of eigenvalue labels. -/
theorem complexFibreIntegratedResolventEigenspace_areaScale_finrank
    (lam : ℂ) (hshift0 : 1 + lam ≠ 0)
    (hshift1 : 1 + (((c : ℂ)⁻¹) * lam) ≠ 0) :
    Module.finrank ℂ
      (complexFibreIntegratedResolventEigenspace C σ hSmooth L P A H ((1 + lam)⁻¹)) =
    Module.finrank ℂ
      (complexFibreIntegratedResolventEigenspace C σ hSmooth L P A1 H
        ((1 + (((c : ℂ)⁻¹) * lam))⁻¹)) := by
  rw [
    ← complexFibreIntegratedWeakLaplacianEigenspace_eq_resolvent
        C σ hSmooth L P A H lam hshift0,
    ← complexFibreIntegratedWeakLaplacianEigenspace_eq_resolvent
        C σ hSmooth L P A1 H (((c : ℂ)⁻¹) * lam) hshift1]
  exact complexFibreIntegratedWeakLaplacianEigenspace_areaScale_finrank
    C σ hSmooth L P A H c hc lam

end ArithCoh.Archimedean
