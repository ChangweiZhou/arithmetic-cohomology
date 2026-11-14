module

public import RequestProject.Jorgenson.Gluing.NeckTracePlumbing
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The two-circle cut `Σ = C₁ ⊔ C₂` of the collar (gluing route, B4b)

The spike's cut (`DESIGN_SPIKE_C3C4.md` §2.1) is along two circles `C₁, C₂` of the collar,
bounding the annulus `N_ann` between them. Here:

* `TwoCircleCut 𝔛`: two `NeckCircle`s `c₁, c₂` in the **same** frame chart with disjoint, nested
  collar annuli (`c₁.r₂ < c₂.r₁`); the cut is `{|z| = c₁.r₀} ⊔ {|z| = c₂.r₀}`, bounding
  `{c₁.r₀ ≤ |z| ≤ c₂.r₀}`;
* `TwoCircleTraceSpace := WithLp 2 (CircleTraceSpace × CircleTraceSpace)` (a real Hilbert space);
* `twoTrace`: `γ = (γ₁, γ₂)` (the one-circle traces `neckTraceReal`);
  `norm_sq_twoTrace_le`: `‖γ u‖² ≤ (K₁ + K₂) ‖u‖²` (bounded);
* `twoTrace_surjective`: surjective. The right inverse of each circle (`extTerm`, supported in
  that circle's collar annulus) has zero trace on the other circle
  (`traceGraph_tsum_extTerm_eq_zero`), so `E₁ φ₁ + E₂ φ₂` has trace `(φ₁, φ₂)`;
* `twoCircleClosedForm`: the AtlasPort Krein form (`atlasClosedForm`) for the two-circle cut;
* `plumbingSpinTwoCircleCut`, `plumbingSpinTwoCircleClosedForm`: the instance on the NS neck of
  the plumbing spin line, circles `|z| = ρ₁ < ρ₂` with `4|τ| < ρ₁`, `ρ₂ < ¼` (e.g. the spike's
  `ρ₁ = |τ|/r₀`, `ρ₂ = r₀`, i.e. `|w| = r₀` and `|z| = r₀`).
-/

@[expose] public noncomputable section

open scoped ContDiff Topology InnerProductSpace ENNReal Distributions
open Set MeasureTheory Filter ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-- A cut of a collar along two circles in the same chart with disjoint nested collars. -/
structure TwoCircleCut (𝔛 : LineAtlas 𝔐) where
  c₁ : NeckCircle 𝔛
  c₂ : NeckCircle 𝔛
  same_chart : c₂.j = c₁.j
  sep : c₁.r₂ < c₂.r₁

/-- The boundary Hilbert space of the two-circle cut. -/
abbrev TwoCircleTraceSpace : Type := WithLp 2 (CircleTraceSpace × CircleTraceSpace)

variable (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-! ### Trace of a chart test function on another circle of the same chart -/

theorem traceGraph_chartTest (c' : NeckCircle 𝔛) {j : 𝔛.ι} (h : c'.j = j)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) (m : ℤ) :
    traceGraph c' P A H (complexFibreGlobalChartGraphTest 𝔛 P A H j u) m =
      (c'.factor m : ℂ) * circleCoeff c'.r₀ u m := by
  subst h
  rw [graphTest_eq_ofSmooth c' P A H, traceGraph_ofSmooth, traceSmooth_apply]
  change traceCoord c' (complexFibreGlobalChartTestSection 𝔛 c'.j u) m = _
  rw [traceCoord]
  congr 1
  unfold circleCoeff
  congr 1
  funext θ
  exact complexFibreOriginalLineCoefficient_supportedChartTest_self 𝔛 c'.j u _

/-- **Cross vanishing.** If the circle of `c'` (same chart) misses the collar annulus of `c`,
every extension mode of `c` has zero `c'`-trace. -/
theorem traceGraph_extTerm_eq_zero (c c' : NeckCircle 𝔛) (h : c'.j = c.j)
    (hr : c'.r₀ ∉ Icc c.r₁ c.r₂) (φ : lp (fun _ : ℤ => ℂ) 2) (n : ℤ) :
    traceGraph c' P A H (extTerm c P A H φ n) = 0 := by
  ext m
  rw [extTerm, traceGraph_chartTest P A H c' h]
  have h0 : (fun θ => (extSum c {n} fun n => φ n / (c.factor n : ℂ)) (cyl (Real.log c'.r₀) θ)) =
      fun _ => 0 := by
    funext θ
    refine extSum_eq_zero_off c _ _ fun hz => hr ?_
    have := (annulus_ext_subset c) hz
    rwa [annulus, mem_setOf_eq, norm_cyl, Real.exp_log c'.r₀_pos] at this
  rw [circleCoeff, h0, fourierCoeffOn_zero_fun, mul_zero]
  rfl

/-- The extension of a boundary datum on one circle (the right inverse of `traceGraph`). -/
def circleExt (c : NeckCircle 𝔛) (φ : lp (fun _ : ℤ => ℂ) 2) :
    complexFibreIntegratedGlobalGraph 𝔛 P A H :=
  ∑' n, extTerm c P A H φ n

theorem traceGraph_circleExt (c : NeckCircle 𝔛) (φ : lp (fun _ : ℤ => ℂ) 2) :
    traceGraph c P A H (circleExt P A H c φ) = φ := by
  have h1 := ((summable_extTerm c P A H φ).hasSum).mapL (traceGraph c P A H)
  have h2 : HasSum (fun n => lp.single 2 n (φ n)) φ := lp.hasSum_single (by norm_num) φ
  simp only [traceGraph_extTerm] at h1
  exact h1.unique h2

theorem traceGraph_tsum_extTerm_eq_zero (c c' : NeckCircle 𝔛) (h : c'.j = c.j)
    (hr : c'.r₀ ∉ Icc c.r₁ c.r₂) (φ : lp (fun _ : ℤ => ℂ) 2) :
    traceGraph c' P A H (circleExt P A H c φ) = 0 := by
  have h1 := ((summable_extTerm c P A H φ).hasSum).mapL (traceGraph c' P A H)
  simp only [traceGraph_extTerm_eq_zero P A H c c' h hr] at h1
  exact h1.unique hasSum_zero

/-! ### The two-circle trace -/

variable (T : TwoCircleCut 𝔛)

theorem TwoCircleCut.r₂_not_mem : T.c₂.r₀ ∉ Icc T.c₁.r₁ T.c₁.r₂ := fun h => by
  have := T.c₂.lt₁; linarith [h.2, T.sep]

theorem TwoCircleCut.r₁_not_mem : T.c₁.r₀ ∉ Icc T.c₂.r₁ T.c₂.r₂ := fun h => by
  have := T.c₁.lt₂; linarith [h.1, T.sep]

/-- **The two-circle trace** `γ = (γ₁, γ₂)`. -/
def twoTrace :
    Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] TwoCircleTraceSpace :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).symm :
      CircleTraceSpace × CircleTraceSpace →L[ℝ] TwoCircleTraceSpace).comp
    ((neckTraceReal T.c₁ P A H).prod (neckTraceReal T.c₂ P A H))

theorem twoTrace_fst (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    (twoTrace P A H T u).fst = neckTraceReal T.c₁ P A H u := rfl

theorem twoTrace_snd (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    (twoTrace P A H T u).snd = neckTraceReal T.c₂ P A H u := rfl

theorem norm_neckTraceReal_le (c : NeckCircle 𝔛)
    (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    ‖neckTraceReal c P A H u‖ ≤ Real.sqrt (traceConst c P A H) * ‖u‖ := by
  rw [neckTraceReal, Realify.map_apply]
  exact norm_traceGraph_le c P A H (Realify.down u)

/-- **Boundedness**: `‖γ u‖² ≤ (K₁ + K₂) ‖u‖²`. -/
theorem norm_sq_twoTrace_le (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    ‖twoTrace P A H T u‖ ^ 2 ≤ (traceConst T.c₁ P A H + traceConst T.c₂ P A H) * ‖u‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, twoTrace_fst, twoTrace_snd]
  have h1 := norm_neckTraceReal_le P A H T.c₁ u
  have h2 := norm_neckTraceReal_le P A H T.c₂ u
  have k1 := traceConst_nonneg T.c₁ P A H
  have k2 := traceConst_nonneg T.c₂ P A H
  have e1 : ‖neckTraceReal T.c₁ P A H u‖ ^ 2 ≤ traceConst T.c₁ P A H * ‖u‖ ^ 2 := by
    calc _ ≤ (Real.sqrt (traceConst T.c₁ P A H) * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt k1]
  have e2 : ‖neckTraceReal T.c₂ P A H u‖ ^ 2 ≤ traceConst T.c₂ P A H * ‖u‖ ^ 2 := by
    calc _ ≤ (Real.sqrt (traceConst T.c₂ P A H) * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt k2]
  linarith

/-- **Surjectivity of the two-circle trace.** -/
theorem twoTrace_surjective : Function.Surjective (twoTrace P A H T) := by
  intro b
  set φ₁ := Realify.down b.fst
  set φ₂ := Realify.down b.snd
  refine ⟨Realify.up (circleExt P A H T.c₁ φ₁ + circleExt P A H T.c₂ φ₂), ?_⟩
  have hd : ∀ (c : NeckCircle 𝔛) v,
      neckTraceReal c P A H (Realify.up v) = Realify.up (traceGraph c P A H v) := fun c v => by
    rw [neckTraceReal, Realify.map_apply, Realify.down_up]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (twoTrace P A H T _).fst = b.fst
    rw [twoTrace_fst, hd, map_add, traceGraph_circleExt,
      traceGraph_tsum_extTerm_eq_zero P A H T.c₂ T.c₁ T.same_chart.symm T.r₁_not_mem, add_zero]
    rfl
  · change (twoTrace P A H T _).snd = b.snd
    rw [twoTrace_snd, hd, map_add, traceGraph_circleExt,
      traceGraph_tsum_extTerm_eq_zero P A H T.c₁ T.c₂ T.same_chart T.r₂_not_mem, zero_add]
    rfl

/-- **The AtlasPort Krein form of the two-circle cut.** -/
def twoCircleClosedForm :
    Krein.ClosedForm (Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) TwoCircleTraceSpace
      (Realify (ComplexFibreLineL2 𝔛 P A H)) :=
  atlasClosedForm 𝔛 P A H (twoTrace P A H T) (twoTrace_surjective P A H T)

theorem twoCircleClosedForm_γ : (twoCircleClosedForm P A H T).γ = twoTrace P A H T := rfl

end ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### The plumbing instance -/

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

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

/-- **The NS two-circle cut of the plumbing neck**: circles `|z| = ρ₁` and `|z| = ρ₂`,
`4|τ| < ρ₁ < ρ₂ < ¼`, twist `½`, collars `[4|τ|, ρ₁ + (ρ₂-ρ₁)/3]` and `[ρ₂ - (ρ₂-ρ₁)/3, ¼]`. -/
def plumbingSpinTwoCircleCut (ρ₁ ρ₂ : ℝ) (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂)
    (h₂ : ρ₂ < 1 / 4) : TwoCircleCut (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) where
  c₁ :=
    { j := Sum.inr ()
      r₁ := 4 * ‖τ.value‖
      r₀ := ρ₁
      r₂ := ρ₁ + (ρ₂ - ρ₁) / 3
      pos := by have := norm_pos_iff.mpr τ.nonzero; positivity
      lt₁ := h₁
      lt₂ := by linarith
      sub := by
        rw [NeckTrace.plumbingSpinLineAtlas_neck_target]
        intro z hz
        apply NeckTrace.annulus_subset_neck τ (r₂ := 1 / 2) (by norm_num)
        exact ⟨hz.1, by linarith [hz.2]⟩
      τ := 1 / 2
      τ_nonneg := by norm_num
      τ_le := by norm_num }
  c₂ :=
    { j := Sum.inr ()
      r₁ := ρ₂ - (ρ₂ - ρ₁) / 3
      r₀ := ρ₂
      r₂ := 1 / 4
      pos := by have := norm_nonneg τ.value; linarith
      lt₁ := by linarith
      lt₂ := h₂
      sub := by
        rw [NeckTrace.plumbingSpinLineAtlas_neck_target]
        intro z hz
        apply NeckTrace.annulus_subset_neck τ (r₂ := 1 / 4) (by norm_num)
        exact ⟨by linarith [hz.1], hz.2⟩
      τ := 1 / 2
      τ_nonneg := by norm_num
      τ_le := by norm_num }
  same_chart := rfl
  sep := by simp only; linarith

/-- **The concrete Krein form of the spin fibre for the two-circle cut.** -/
def plumbingSpinTwoCircleClosedForm (ρ₁ ρ₂ : ℝ) (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂)
    (h₂ : ρ₂ < 1 / 4)
    (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
    (Ar : ComplexFibreSmoothAreaDensity (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
    (Hm : ComplexFibreSmoothLineCoefficientMetric
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)) :=
  twoCircleClosedForm Pt Ar Hm
    (plumbingSpinTwoCircleCut B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂)

end ArithCoh.Jorgenson.Gluing.CollarDtN
