module

public import RequestProject.Jorgenson.Gluing.SpectralInputsAtlas
public import RequestProject.Jorgenson.Gluing.HilbertSchmidtNS

/-!
# Spectral inputs (T4), part 4: two-circle cuts and the flat NS fibre

* `twoTrace_iStable`: the two-circle trace `twoTrace = (γ₁, γ₂)` (realification of the complex
  circle traces `traceGraph`) has `I`-stable kernel, so the Dirichlet resolvent of every
  two-circle closed form `twoCircleClosedForm` is complex-linear and the Dirichlet eigenbasis of
  `SpectralInputsRealify` exists.
* `twoCircle_exists_kreinSpectralInputs`: the full hypothesis list `KreinSpectralInputs` for a
  two-circle cut of any AtlasPort surface, from `Infinite I`, `DirichletDense` and Hilbert–Schmidt
  of the Poisson operator.
* `nsFibre_exists_kreinSpectralInputs`: on the flat-neck NS plumbing fibre
  (`plumbingSpinTwoCircleClosedForm … (flatFibreSpinArea …) (flatFibreSpinMetric …)`), the
  Hilbert–Schmidt input is replaced by the outside diagonal sum `hout` of
  `nsTwoCircle_isHilbertSchmidt_P_of_outside` (T1).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ENNReal ContDiff Topology
open Filter Set MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Archimedean.HeatZetaBridge

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.SpectralInputs

section TwoCircle

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (T : TwoCircleCut 𝔛)

/-- The two-circle trace has `I`-stable kernel. -/
theorem twoTrace_iStable : IStable (twoTrace P A H T) := by
  intro u hu
  have key : ∀ v, twoTrace P A H T v =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).symm :
        CircleTraceSpace × CircleTraceSpace →L[ℝ] TwoCircleTraceSpace)
        (neckTraceReal T.c₁ P A H v, neckTraceReal T.c₂ P A H v) := fun v => rfl
  rw [key] at hu ⊢
  have hu' := (ContinuousLinearEquiv.map_eq_zero_iff _).1 hu
  rw [Prod.mk_eq_zero] at hu'
  have h1 : neckTraceReal T.c₁ P A H (Realify.up (Complex.I • Realify.down u)) = 0 :=
    iStable_map (traceGraph T.c₁ P A H) u hu'.1
  have h2 : neckTraceReal T.c₂ P A H (Realify.up (Complex.I • Realify.down u)) = 0 :=
    iStable_map (traceGraph T.c₂ P A H) u hu'.2
  rw [h1, h2]
  exact (ContinuousLinearEquiv.map_eq_zero_iff _).2 (Prod.mk_eq_zero.2 ⟨rfl, rfl⟩)

/-- **The hypothesis list on a two-circle cut of an AtlasPort surface.** -/
theorem twoCircle_exists_kreinSpectralInputs
    [Infinite (ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H)] {s : ℝ} (hs : 0 < s)
    (hd : DirichletDense ((twoCircleClosedForm P A H T).toFormData s hs))
    (hP : IsHilbertSchmidt ((twoCircleClosedForm P A H T).toFormData s hs).poisson) :
    ∃ S : KreinSpectralInputs (twoCircleClosedForm P A H T) s hs,
      ∀ t, 0 < t → spectralTrace S.ℓ t =
        2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H) t :=
  atlas_exists_kreinSpectralInputs 𝔛 P A H (twoTrace P A H T) (twoTrace_surjective P A H T)
    (twoTrace_iStable P A H T) hs hd hP

end TwoCircle

section NSFibre

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open scoped Manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable
  (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

set_option maxHeartbeats 1000000 in
/-- **The hypothesis list on the flat-neck NS fibre at `t`**, from `Infinite I`, density of
`ι(ker γ)` and the outside diagonal sum `hout` (T1) at some `0 < s < t`. -/
theorem nsFibre_exists_kreinSpectralInputs
    [Infinite (ComplexFibreIntegratedResolventBasisIndex
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))]
    {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hout : ∑' k, ENNReal.ofReal
      ⟪((nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R t -
          (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R s) (twoCircleBasis k),
        twoCircleBasis k⟫_ℝ ≠ ⊤)
    (hd : DirichletDense
      ((plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).toFormData t (hs.trans hst))) :
    ∃ S' : KreinSpectralInputs
        (plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) t (hs.trans hst),
      ∀ u, 0 < u → spectralTrace S'.ℓ u =
        2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue
          (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) u := by
  have hP := nsTwoCircle_isHilbertSchmidt_P_of_outside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt
    h₁ h₁₂ h₂ hs hst hout
  rw [ClosedForm.P_of_pos _ (hs.trans hst)] at hP
  exact twoCircle_exists_kreinSpectralInputs Pt _ _ _ (hs.trans hst) hd hP

end NSFibre

end ArithCoh.Jorgenson.Gluing.SpectralInputs
