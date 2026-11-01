module
public import RequestProject.Jorgenson.Degeneration.ConformalAreaIntegrals

/-! A supported native nonnegative energy is integrable whenever its actual
coordinate density is integrable. The proof uses the constructed native area
and a finite norm integral, rather than drawing integrability from a formal
Bochner equality that could vanish on nonintegrable functions. -/
@[expose] public noncomputable section
open Set Topology MeasureTheory
open scoped ENNReal
namespace ArithCoh.Jorgenson.Degeneration.Conformal
variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [Nonempty M]
variable {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)

theorem AtlasMetric.area_lintegral_supported (i : ι) (f : M → ℝ≥0∞) (hf : Measurable f)
    (hsupport : Function.support f ⊆ (c i).source) :
    ∫⁻ p, f p ∂A.area =
      ∫⁻ z in (c i).target, ENNReal.ofReal (A.weight i z) * f ((c i).symm z) := by
  rw [← setLIntegral_eq_of_support_subset hsupport]
  exact A.area_lintegral_chart i f hf

theorem AtlasMetric.area_integrable_supported_of_coordinate (i : ι) (f : M → ℝ)
    (hf : StronglyMeasurable f) (hpos : ∀ p, 0 ≤ f p)
    (hsupport : Function.support f ⊆ (c i).source)
    (hcoord : Integrable (fun z => A.weight i z * f ((c i).symm z))
      (volume.restrict (c i).target)) : Integrable f A.area := by
  have hs : Function.support (fun p => ENNReal.ofReal (f p)) ⊆ (c i).source :=
    (Function.support_comp_subset ENNReal.ofReal_zero f).trans hsupport
  have he := A.area_lintegral_supported i (fun p => ENNReal.ofReal (f p))
    hf.measurable.ennreal_ofReal hs
  refine ⟨hf.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hpos),he]
  have hc := (hasFiniteIntegral_iff_norm _).mp hcoord.hasFiniteIntegral
  convert hc using 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (c i).open_target.measurableSet] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (A.positive i z hz).le (hpos _)),
    ENNReal.ofReal_mul (A.positive i z hz).le]

end ArithCoh.Jorgenson.Degeneration.Conformal
