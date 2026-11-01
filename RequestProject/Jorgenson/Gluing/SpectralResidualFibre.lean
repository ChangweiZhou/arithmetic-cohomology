module

public import RequestProject.Jorgenson.Gluing.SpectralResidualArea
public import RequestProject.Jorgenson.Gluing.SpectralResidualDense
public import RequestProject.Jorgenson.Gluing.OutsideHS

/-!
# Spectral residuals, part 3: the unconditional hypothesis list on the NS fibre (T4)

* `twoCircleCut_nonempty`: a surface carrying a two-circle cut is nonempty (the circle lies in
  a chart target);
* **`twoCircle_kreinSpectralInputs`**: on a two-circle cut of any AtlasPort surface, the full
  hypothesis list `KreinSpectralInputs` from Hilbert–Schmidt of the Poisson operator alone
  (`Infinite I` from positive area, `SpectralResidualArea`; `DirichletDense` from
  `twoCircle_dirichletDense`, `SpectralResidualDense`);
* `nsFibre_kreinSpectralInputs`: `nsFibre_exists_kreinSpectralInputs` with the outside diagonal
  sum `hout` replaced by the proved `nsTwoCircle_isHilbertSchmidt_P` (`OutsideHS`);
* **`nsFibre_kreinSpectralInputs_uncond`**: the hypothesis list on the flat-neck NS fibre with
  no hypotheses beyond the geometric setup.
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

/-- A surface with a two-circle cut is nonempty. -/
theorem twoCircleCut_nonempty (T : TwoCircleCut 𝔛) : Nonempty 𝔐 :=
  ⟨(complexFibreLineFrameChart 𝔛 T.c₁.j).symm (cyl (Real.log T.c₁.r₀) 0)⟩

/-- **The hypothesis list on a two-circle cut of an AtlasPort surface**, from Hilbert–Schmidt of
the Poisson operator alone. -/
theorem twoCircle_kreinSpectralInputs {s : ℝ} (hs : 0 < s)
    (hP : IsHilbertSchmidt ((twoCircleClosedForm P A H T).toFormData s hs).poisson) :
    ∃ S : KreinSpectralInputs (twoCircleClosedForm P A H T) s hs,
      ∀ t, 0 < t → spectralTrace S.ℓ t =
        2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H) t := by
  haveI := twoCircleCut_nonempty T
  haveI := atlas_infinite_index 𝔛 P A H
  exact twoCircle_exists_kreinSpectralInputs P A H T hs (twoCircle_dirichletDense P A H T hs) hP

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
/-- `nsFibre_exists_kreinSpectralInputs` with `hout` discharged by the proved Hilbert–Schmidt
property `nsTwoCircle_isHilbertSchmidt_P`. -/
theorem nsFibre_kreinSpectralInputs
    [Infinite (ComplexFibreIntegratedResolventBasisIndex
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))]
    {t : ℝ} (ht : 0 < t)
    (hd : DirichletDense
      ((plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).toFormData t ht)) :
    ∃ S' : KreinSpectralInputs
        (plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) t ht,
      ∀ u, 0 < u → spectralTrace S'.ℓ u =
        2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue
          (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) u := by
  have hP := nsTwoCircle_isHilbertSchmidt_P B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ ht
  rw [ClosedForm.P_of_pos _ ht] at hP
  exact twoCircle_exists_kreinSpectralInputs Pt _ _ _ ht hd hP

set_option maxHeartbeats 1000000 in
/-- **The hypothesis list on the flat-neck NS fibre, unconditionally**: for every `t > 0` there
is `KreinSpectralInputs` for the NS two-circle form at `t`, whose closed heat trace is twice the
AtlasPort heat trace. -/
theorem nsFibre_kreinSpectralInputs_uncond {t : ℝ} (ht : 0 < t) :
    ∃ S' : KreinSpectralInputs
        (plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) t ht,
      ∀ u, 0 < u → spectralTrace S'.ℓ u =
        2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue
          (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) u := by
  have hP := nsTwoCircle_isHilbertSchmidt_P B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ ht
  rw [ClosedForm.P_of_pos _ ht] at hP
  exact twoCircle_kreinSpectralInputs Pt _ _ _ ht hP

end NSFibre

end ArithCoh.Jorgenson.Gluing.SpectralInputs
