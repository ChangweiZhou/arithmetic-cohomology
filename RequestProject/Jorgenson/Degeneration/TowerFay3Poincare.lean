module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The Poincaré lemma on the plane for `C¹` real covector fields

For a `C¹` field of real covectors `β : ℂ → (ℂ →L[ℝ] ℝ)` which is closed (its derivative is
symmetric: `Dβ(W) v w = Dβ(W) w v`), the radial integral

  `radialPrim β W = ∫₀¹ β(t W) W dt`

is a primitive: `HasFDerivAt (radialPrim β) (β W) W` (`hasFDerivAt_radialPrim`).

Proof: differentiation under the integral sign (`hasFDerivAt_integral_of_dominated_of_fderiv_le`,
with the bound from continuity on a compact set), then
`β(tW) v + Dβ(tW)(t v) W = β(tW) v + t Dβ(tW) W v = d/dt (t β(tW) v)` (closedness), and the
fundamental theorem of calculus.

Also: line integrals of `β` along segments are differences of a primitive
(`integral_segment_eq_sub`), and a primitive of a lattice-periodic closed field has a translation
defect that does not depend on the base point (`primitive_translate_const`).

This is the planar input of the base case of route D (`docs/Jorgenson/TOWER_INTERSECTION_DESIGN.md`,
§3, "Base").
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory Metric

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay3

/-- **The radial primitive** `W ↦ ∫₀¹ β(t W) W dt`. -/
def radialPrim (β : ℂ → ℂ →L[ℝ] ℝ) (W : ℂ) : ℝ := ∫ t in (0 : ℝ)..1, β ((t : ℝ) • W) W

/-- The derivative in `W` of the integrand of `radialPrim`. -/
def radialDer (β : ℂ → ℂ →L[ℝ] ℝ) (W : ℂ) (t : ℝ) : ℂ →L[ℝ] ℝ :=
  (β (t • W)).comp (ContinuousLinearMap.id ℝ ℂ) +
    ((fderiv ℝ β (t • W)).comp (t • ContinuousLinearMap.id ℝ ℂ)).flip W

variable {β : ℂ → ℂ →L[ℝ] ℝ}

theorem radialDer_apply (W : ℂ) (t : ℝ) (v : ℂ) :
    radialDer β W t v = β (t • W) v + t * fderiv ℝ β (t • W) v W := by
  simp [radialDer]

theorem hasFDerivAt_integrand (hβ : ContDiff ℝ 1 β) (t : ℝ) (W : ℂ) :
    HasFDerivAt (fun x : ℂ => β (t • x) x) (radialDer β W t) W := by
  have hd : Differentiable ℝ β := hβ.differentiable one_ne_zero
  have hc : HasFDerivAt (fun x : ℂ => β (t • x))
      ((fderiv ℝ β (t • W)).comp (t • ContinuousLinearMap.id ℝ ℂ)) W :=
    (hd (t • W)).hasFDerivAt.comp W ((hasFDerivAt_id W).const_smul t)
  exact hc.clm_apply (hasFDerivAt_id W)

theorem continuous_radialDer (hβ : ContDiff ℝ 1 β) :
    Continuous (fun p : ℂ × ℝ => radialDer β p.1 p.2) := by
  have hc : Continuous β := hβ.continuous
  have hf : Continuous (fderiv ℝ β) := hβ.continuous_fderiv one_ne_zero
  have hs : Continuous (fun p : ℂ × ℝ => p.2 • p.1) := by fun_prop
  unfold radialDer
  refine Continuous.add ?_ ?_
  · exact (hc.comp hs).clm_comp continuous_const
  · have h1 : Continuous (fun p : ℂ × ℝ =>
        (fderiv ℝ β (p.2 • p.1)).comp (p.2 • ContinuousLinearMap.id ℝ ℂ)) :=
      (hf.comp hs).clm_comp (continuous_snd.smul continuous_const)
    have h2 : Continuous (fun p : ℂ × ℝ =>
        ((fderiv ℝ β (p.2 • p.1)).comp (p.2 • ContinuousLinearMap.id ℝ ℂ)).flip) :=
      (ContinuousLinearMap.flipₗᵢ ℝ ℂ ℂ ℝ).continuous.comp h1
    exact h2.clm_apply continuous_fst

/-- **The radial integral is a primitive of a closed `C¹` covector field on `ℂ`.** -/
theorem hasFDerivAt_radialPrim (hβ : ContDiff ℝ 1 β)
    (hcl : ∀ W v w, fderiv ℝ β W v w = fderiv ℝ β W w v) (W₀ : ℂ) :
    HasFDerivAt (radialPrim β) (β W₀) W₀ := by
  have hc : Continuous β := hβ.continuous
  have hd : Differentiable ℝ β := hβ.differentiable one_ne_zero
  have hF : ∀ x : ℂ, Continuous (fun t : ℝ => β (t • x) x) := fun x =>
    (hc.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hD := continuous_radialDer hβ
  have hD₀ : Continuous (fun t : ℝ => radialDer β W₀ t) :=
    hD.comp (continuous_const.prodMk continuous_id)
  -- the bound
  obtain ⟨C, hC⟩ := (isCompact_closedBall W₀ 1 |>.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun p : ℂ × ℝ => radialDer β p.1 p.2) (s := closedBall W₀ 1 ×ˢ Icc (0 : ℝ) 1)
    hD.continuousOn
  have key := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (a := 0) (b := 1) (F := fun x t => β (t • x) x)
    (F' := fun x t => radialDer β x t) (x₀ := W₀) (bound := fun _ => C)
    (ball_mem_nhds W₀ one_pos)
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
    ((hF W₀).intervalIntegrable _ _) hD₀.aestronglyMeasurable
    (Eventually.of_forall fun t ht x hx => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
      exact hC (x, t) ⟨ball_subset_closedBall hx, ht'⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ => hasFDerivAt_integrand hβ t x)
  have hval : (∫ t in (0 : ℝ)..1, radialDer β W₀ t) = β W₀ := by
    ext v
    rw [ContinuousLinearMap.intervalIntegral_apply (hD₀.intervalIntegrable _ _)]
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s * β (s • W₀) v)
        (radialDer β W₀ t v) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => β (s • W₀))
          (fderiv ℝ β (t • W₀) ((1 : ℝ) • W₀)) t :=
        (hd (t • W₀)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const W₀)
      have h2 : HasDerivAt (fun s : ℝ => β (s • W₀) v)
          (fderiv ℝ β (t • W₀) ((1 : ℝ) • W₀) v) t := by
        have := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t h1
        simpa using this
      have h3 := (hasDerivAt_id t).mul h2
      convert h3 using 1
      rw [radialDer_apply, one_smul, hcl]
      simp
    have hcont : Continuous (fun t : ℝ => radialDer β W₀ t v) :=
      hD₀.clm_apply continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable _ _)]
    simp
  rw [← hval]
  exact key

/-- A primitive of a covector field along a straight segment. -/
theorem integral_segment_eq_sub {Φ : ℂ → ℝ} (hΦ : ∀ W, HasFDerivAt Φ (β W) W)
    (hc : Continuous β) (W D : ℂ) :
    ∫ t in (0 : ℝ)..1, β (W + (t : ℂ) * D) D = Φ (W + D) - Φ W := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Φ (W + (s : ℂ) * D)) (β (W + (t : ℂ) * D) D) t := by
    intro t
    have hl : HasDerivAt (fun s : ℝ => W + (s : ℂ) * D) D t := by
      have := ((hasDerivAt_id t).ofReal_comp).mul_const D
      simpa using this.const_add W
    exact (hΦ _).comp_hasDerivAt t hl
  have hcont : Continuous (fun t : ℝ => β (W + (t : ℂ) * D) D) :=
    (hc.comp (by fun_prop)).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable _ _)]
  simp

/-- **The translation defect of a primitive of a periodic field is constant.** -/
theorem primitive_translate_const {Φ : ℂ → ℝ} (hΦ : ∀ W, HasFDerivAt Φ (β W) W) {l : ℂ}
    (hper : ∀ W, β (W + l) = β W) (W W' : ℂ) :
    Φ (W + l) - Φ W = Φ (W' + l) - Φ W' := by
  have hD : ∀ W, HasFDerivAt (fun x => Φ (x + l) - Φ x) (0 : ℂ →L[ℝ] ℝ) W := by
    intro W
    have h1 : HasFDerivAt (fun x => Φ (x + l)) (β (W + l)) W := by
      have := (hΦ (W + l)).comp W ((hasFDerivAt_id W).add_const l)
      simpa using this
    have := h1.sub (hΦ W)
    rwa [hper, sub_self] at this
  exact is_const_of_fderiv_eq_zero (fun x => (hD x).differentiableAt)
    (fun x => (hD x).fderiv) W W'

end ArithCoh.Jorgenson.Degeneration.TowerFay3
