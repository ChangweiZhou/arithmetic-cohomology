module

public import RequestProject.Archimedean.WentworthLogPolarMeasureTransport
public import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

/-! The literal differential of logarithmic polar coordinates acts on an
arbitrary L² Cartesian gradient. Its positive Jacobian exactly cancels the
squared conformal factor. This supplies the actual bounded gradient map for
transporting closed-graph approximations; the weak chain rule is separate. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Archimedean.WentworthCollar

def logGradientNormal (X Y : Plane → ℝ) (p : Plane) : ℝ :=
  Real.exp p.1 * (Real.cos p.2 * X (logPolar p) + Real.sin p.2 * Y (logPolar p))

def logGradientAngular (X Y : Plane → ℝ) (p : Plane) : ℝ :=
  Real.exp p.1 * (-Real.sin p.2 * X (logPolar p) + Real.cos p.2 * Y (logPolar p))

/-- This is the literal smooth chain rule, rather than a selected gradient map. -/
theorem logGradient_of_smooth {u : Plane → ℝ} (hu : Differentiable ℝ u) :
    logGradientNormal (dx u) (dy u) = dx (logPullback u) ∧
      logGradientAngular (dx u) (dy u) = dy (logPullback u) := by
  constructor
  · funext p
    exact (dx_logPullback hu p).symm
  · funext p
    exact (dy_logPullback hu p).symm

/-- Pointwise energy of the actual coordinate differential for arbitrary fields. -/
theorem logGradient_energy (X Y : Plane → ℝ) (p : Plane) :
    logGradientNormal X Y p ^ 2 + logGradientAngular X Y p ^ 2 =
      Real.exp (2 * p.1) * (X (logPolar p) ^ 2 + Y (logPolar p) ^ 2) := by
  rw [two_mul, Real.exp_add]
  unfold logGradientNormal logGradientAngular
  calc
    _ = Real.exp p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) *
        (X (logPolar p) ^ 2 + Y (logPolar p) ^ 2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Both literal transformed components are L² on every injective subchart.
No bound on the radial coordinate is imposed for gradient transport. -/
theorem logGradient_memLp
    {X Y : Plane → ℝ} (hX : MemLp X 2 (volume : Measure Plane))
    (hY : MemLp Y 2 (volume : Measure Plane))
    (s : Set Plane) (hs : MeasurableSet s) (hstrip : s ⊆ logPolarStrip) :
    MemLp (logGradientNormal X Y) 2 (volume.restrict s) ∧
      MemLp (logGradientAngular X Y) 2 (volume.restrict s) := by
  have hq := logPolar_quasiMeasurePreserving s hs hstrip
  have hx := hX.aestronglyMeasurable.comp_quasiMeasurePreserving hq
  have hy := hY.aestronglyMeasurable.comp_quasiMeasurePreserving hq
  have he : AEStronglyMeasurable (fun p : Plane => Real.exp p.1) (volume.restrict s) :=
    (Real.continuous_exp.comp continuous_fst).aestronglyMeasurable
  have hc : AEStronglyMeasurable (fun p : Plane => Real.cos p.2) (volume.restrict s) :=
    (Real.continuous_cos.comp continuous_snd).aestronglyMeasurable
  have hsin : AEStronglyMeasurable (fun p : Plane => Real.sin p.2) (volume.restrict s) :=
    (Real.continuous_sin.comp continuous_snd).aestronglyMeasurable
  have hn : AEStronglyMeasurable (logGradientNormal X Y) (volume.restrict s) :=
    he.mul ((hc.mul hx).add (hsin.mul hy))
  have ht : AEStronglyMeasurable (logGradientAngular X Y) (volume.restrict s) :=
    he.mul ((hsin.neg.mul hx).add (hc.mul hy))
  have hweight : IntegrableOn (fun p => Real.exp (2 * p.1) *
      (X (logPolar p) ^ 2 + Y (logPolar p) ^ 2)) s volume :=
    (integrableOn_image_logPolar_iff s hs hstrip
      (fun q => X q ^ 2 + Y q ^ 2)).mp
        (hX.integrable_sq.add hY.integrable_sq).integrableOn
  constructor
  · apply (memLp_two_iff_integrable_sq hn).mpr
    apply hweight.mono' (hn.pow 2)
    exact Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← logGradient_energy]
      exact le_add_of_nonneg_right (sq_nonneg _))
  · apply (memLp_two_iff_integrable_sq ht).mpr
    apply hweight.mono' (ht.pow 2)
    exact Filter.Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← logGradient_energy]
      exact le_add_of_nonneg_left (sq_nonneg _))

/-- The exact energy identity persists for arbitrary measurable L² fields. -/
theorem logGradient_integral_energy
    {X Y : Plane → ℝ} (hX : MemLp X 2 (volume : Measure Plane))
    (hY : MemLp Y 2 (volume : Measure Plane))
    (s : Set Plane) (hs : MeasurableSet s) (hstrip : s ⊆ logPolarStrip) :
    (∫ p in s, logGradientNormal X Y p ^ 2) +
        (∫ p in s, logGradientAngular X Y p ^ 2) =
      ∫ q in logPolar '' s, X q ^ 2 + Y q ^ 2 := by
  obtain ⟨hn, ht⟩ := logGradient_memLp hX hY s hs hstrip
  rw [← integral_add hn.integrable_sq ht.integrable_sq,
    integral_image_logPolar s hs hstrip]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (logGradient_energy X Y)

/-- The actual differential pullback cannot increase the total gradient
energy beyond the original planar energy. This is the bound used on differences
of genuine smooth approximations. -/
theorem logGradient_integral_energy_le
    {X Y : Plane → ℝ} (hX : MemLp X 2 (volume : Measure Plane))
    (hY : MemLp Y 2 (volume : Measure Plane))
    (s : Set Plane) (hs : MeasurableSet s) (hstrip : s ⊆ logPolarStrip) :
    (∫ p in s, logGradientNormal X Y p ^ 2) +
        (∫ p in s, logGradientAngular X Y p ^ 2) ≤
      (∫ q, X q ^ 2) + ∫ q, Y q ^ 2 := by
  rw [logGradient_integral_energy hX hY s hs hstrip]
  calc
    (∫ q in logPolar '' s, X q ^ 2 + Y q ^ 2) ≤
        ∫ q, X q ^ 2 + Y q ^ 2 :=
      setIntegral_le_integral (hX.integrable_sq.add hY.integrable_sq)
        (Filter.Eventually.of_forall (fun q => add_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ = _ := integral_add hX.integrable_sq hY.integrable_sq

end ArithCoh.Archimedean.WentworthCollar
end
