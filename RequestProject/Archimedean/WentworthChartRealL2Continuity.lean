module

public import RequestProject.Archimedean.WentworthChartWeakRealPart

set_option autoImplicit false

/-! The real-plane representative of the original complex L2 chart is a
genuine continuous real-linear map. The accompanying compact smooth scalar
has exactly the original directional derivatives, so a common graph
approximation can be transported as one real Sobolev approximation. -/
@[expose] public noncomputable section
open TopologicalSpace MeasureTheory Set Filter
open scoped ContDiff Distributions Topology
namespace ArithCoh.Archimedean.WentworthCollar

/-- Real part followed by the actual volume-preserving Cartesian coordinate
identification, acting on the original L2 classes. -/
def chartPlaneRealL2 : ChartL2 →L[ℝ] Lp ℝ 2 (volume : Measure Plane) :=
  (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ)
    Complex.measurableEquivRealProd.symm
    Complex.volume_preserving_equiv_real_prod.symm).toContinuousLinearMap.comp
      (Complex.reCLM.compLpL 2 (volume : Measure ℂ))

theorem coeFn_chartPlaneRealL2 (u : ChartL2) :
    chartPlaneRealL2 u =ᵐ[volume] chartPlaneReal u := by
  have h1 := Lp.coeFn_compMeasurePreserving
    (Complex.reCLM.compLpL 2 (volume : Measure ℂ) u)
    Complex.volume_preserving_equiv_real_prod.symm
  have h2 := Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.ae_eq
    (Complex.reCLM.coeFn_compLpL u)
  exact h1.trans h2

/-- Literal real planar scalar of an original compact complex chart test. -/
def chartTestPlaneReal (f : 𝓓((⊤ : Opens ℂ), ℂ)) (p : Plane) : ℝ :=
  (f (Complex.equivRealProdCLM.symm p)).re

theorem chartTestPlaneReal_contDiff (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    ContDiff ℝ ∞ (chartTestPlaneReal f) :=
  Complex.reCLM.contDiff.comp (f.contDiff.comp Complex.equivRealProdCLM.symm.contDiff)

theorem chartTestPlaneReal_hasCompactSupport (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    HasCompactSupport (chartTestPlaneReal f) :=
  (f.hasCompactSupport.comp_homeomorph Complex.equivRealProdCLM.symm.toHomeomorph).comp_left
    (map_zero Complex.reCLM)

theorem chartPlaneRealL2_test_ae (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    chartPlaneRealL2 (chartTestL2 f) =ᵐ[volume] chartTestPlaneReal f := by
  have h := Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.ae_eq
    (coeFn_chartTestL2 f)
  refine (coeFn_chartPlaneRealL2 (chartTestL2 f)).trans ?_
  exact h.mono (fun _ hp => congrArg Complex.re hp)

private theorem chartTestPlaneReal_directional
    (f : 𝓓((⊤ : Opens ℂ), ℂ)) (p v : Plane) :
    fderiv ℝ (chartTestPlaneReal f) p v =
      (fderiv ℝ f (Complex.equivRealProdCLM.symm p)
        (Complex.equivRealProdCLM.symm v)).re := by
  have hd := Complex.reCLM.hasFDerivAt.comp p
    (((f.contDiff.differentiable (by simp)).differentiableAt
      (x := Complex.equivRealProdCLM.symm p)).hasFDerivAt.comp p
        Complex.equivRealProdCLM.symm.hasFDerivAt)
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) hd.fderiv

/-- The original direction 1 is exactly the Cartesian x derivative. -/
theorem chartTestPlaneReal_dx (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    chartTestPlaneReal (chartDirectional ⊤ 1 f) = dx (chartTestPlaneReal f) := by
  funext p
  exact (chartTestPlaneReal_directional f p (1, 0)).symm

/-- The original direction i is exactly the Cartesian y derivative. -/
theorem chartTestPlaneReal_dy (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    chartTestPlaneReal (chartDirectional ⊤ Complex.I f) = dy (chartTestPlaneReal f) := by
  funext p
  exact (chartTestPlaneReal_directional f p (0, 1)).symm

/-- Strong convergence in the original complex chart implies strong real
planar convergence of the same scalar representatives. -/
theorem tendsto_chartPlaneRealL2 {ι : Type*} {l : Filter ι}
    {u : ι → ChartL2} {v : ChartL2} (h : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => chartPlaneRealL2 (u i)) l (𝓝 (chartPlaneRealL2 v)) :=
  chartPlaneRealL2.continuous.continuousAt.tendsto.comp h

end ArithCoh.Archimedean.WentworthCollar
end
