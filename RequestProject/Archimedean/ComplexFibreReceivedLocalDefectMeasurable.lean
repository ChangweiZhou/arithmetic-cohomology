module

public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectContinuity

/-! A measurable totalization of the actual received defect with a genuine
smooth source cutoff. It is zero outside its proved positive-time window.
Inside every admissible time convolution the clipping disappears exactly. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedLocalDefectMeasurablePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (β : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))

local instance receivedLocalDefectMeasurableIndex : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "τlocal" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
local notation "Kdef" => complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ

def complexFibreReceivedLocalDefectClippedKernel
    (s : ℝ) (x : P.frames × ℂ) (y : ℂ) : ℂ := by
  classical
  exact if s ∈ Ioc 0 τlocal then Kdef s x y * (β y : ℂ) else 0

theorem complexFibreReceivedLocalDefectClippedKernel_eq
    {s : ℝ} (hs : s ∈ Ioc 0 τlocal) (x : P.frames × ℂ) (y : ℂ) :
    complexFibreReceivedLocalDefectClippedKernel C σ hSmooth L P A H j ψ hψ β s x y =
      Kdef s x y * (β y : ℂ) := by
  simp only [complexFibreReceivedLocalDefectClippedKernel, if_pos hs]

theorem measurable_complexFibreReceivedLocalDefectClippedKernel_entry (i : P.frames) :
    Measurable (fun p : ℝ × ℂ × ℂ =>
      complexFibreReceivedLocalDefectClippedKernel C σ hSmooth L P A H j ψ hψ β
        p.1 (i, p.2.1) p.2.2) := by
  classical
  have hβ : Continuous (fun p : ℝ × ℂ × ℂ => (β p.2.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (β.contDiff.continuous.comp continuous_snd.snd)
  have hc : ContinuousOn (fun p : ℝ × ℂ × ℂ => Kdef p.1 (i, p.2.1) p.2.2 * (β p.2.2 : ℂ))
      {p | p.1 ∈ Ioc 0 τlocal} :=
    (continuousOn_complexFibreReceivedLocalDefectKernel_entry C σ hSmooth L P A H j ψ hψ i).mul
      hβ.continuousOn
  have hm := hc.measurable_piecewise (continuous_const (y := (0 : ℂ))).continuousOn
    (measurableSet_Ioc.preimage measurable_fst)
  simpa only [complexFibreReceivedLocalDefectClippedKernel, Set.piecewise, Set.mem_setOf_eq] using hm

theorem measurable_complexFibreReceivedLocalDefectClippedKernel :
    Measurable (fun p : ℝ × (P.frames × ℂ) × ℂ =>
      complexFibreReceivedLocalDefectClippedKernel C σ hSmooth L P A H j ψ hψ β p.1 p.2.1 p.2.2) := by
  have hm : Measurable (fun q : P.frames × (ℝ × ℂ × ℂ) =>
      complexFibreReceivedLocalDefectClippedKernel C σ hSmooth L P A H j ψ hψ β
        q.2.1 (q.1, q.2.2.1) q.2.2.2) :=
    measurable_from_prod_countable_right
      (measurable_complexFibreReceivedLocalDefectClippedKernel_entry C σ hSmooth L P A H j ψ hψ β)
  have hmap : Measurable (fun p : ℝ × (P.frames × ℂ) × ℂ =>
      (p.2.1.1, (p.1, p.2.1.2, p.2.2))) :=
    measurable_snd.fst.fst.prodMk
      (measurable_fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd))
  exact hm.comp hmap

theorem complexFibreReceivedLocalDefectClippedKernel_convolution_eq
    {t : ℝ} (htlocal : t ≤ τlocal) (x : P.frames × ℂ) (y : ℂ) :
    (∫ s in Ioo 0 t, ∫ z,
      Hcorr (t - s) x z *
        complexFibreReceivedLocalDefectClippedKernel C σ hSmooth L P A H j ψ hψ β s z y ∂μ) =
      ∫ s in Ioo 0 t, ∫ z, Hcorr (t - s) x z * (Kdef s z y * (β y : ℂ)) ∂μ := by
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [complexFibreReceivedLocalDefectClippedKernel_eq C σ hSmooth L P A H j ψ hψ β
      ⟨hs.1, hs.2.le.trans htlocal⟩ z y]

end ArithCoh.Archimedean
