module

public import RequestProject.Jorgenson.Gluing.CappedHSUpper

/-!
# `P(t)` is Hilbert–Schmidt for a two-chart cut with flat collars (B6 / T2, generic)

`FlatTwoChartCut Ar Hm`: two flat collars `C₁, C₂` (charts with disjoint sources, `Cᵢ.hi ≤ 1`)
and cut radii `Cᵢ.lo < rᵢ < Cᵢ.hi`; `toCut` is the `TwoChartCut` along `|z| = rᵢ` and
`form Pt` its AtlasPort closed form. At each circle the two-sided bounds of `CappedHSLower`
and `CappedHSUpper` (inner/outer collar at the midpoints) and the scalar gap `gap_two_le` give

* `diag_entry_le`: `⟪(R(t) − R(s)) b_k, b_k⟫ ≤ C / w_k²`;
* `diag_sum_ne_top`: `Σ_k ⟪(R(t) − R(s)) b_k, b_k⟫ < ∞`;
* **`isHilbertSchmidt_P`** and the **Krein trace identity** `trace_identity`.

No splitting of `R` is used: the full form has a flat collar on both sides of each circle.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions ENNReal
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.Nuclear

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedHS

/-! ### The scalar gap -/

theorem exp_neg_le_two_div_sq {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 2 / x ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hx.le
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
  nlinarith [sq_nonneg x]

/-- **The two-sided per-mode gap.** -/
theorem gap_two_le (ν : ℝ) {s t ℓ₁ ℓ₂ L M R : ℝ} (hs : 0 < s) (hst : s ≤ t) (hℓ₁ : 0 < ℓ₁)
    (hℓ₂ : 0 < ℓ₂) (hL : 0 ≤ L) (hM : 0 ≤ M) (hR : 0 < R) {low : ℝ}
    (hlow : 2 * collarKappa ν s - (3 / (s * ℓ₁ ^ 4) + 3 / (s * ℓ₂ ^ 4)) / collarKappa ν s ≤ low) :
    (2 * collarKappa ν t + L * ((M ^ 2 + 2 * collarKappa ν t * M) *
        Real.exp (-(collarKappa ν t * R / 2)))) - low ≤
      (8 * (t - s) + 2 * L * M ^ 2 / R + 16 * L * M / R ^ 2 + 3 / (s * ℓ₁ ^ 4) +
          3 / (s * ℓ₂ ^ 4)) / (Real.sqrt (min 1 (4 * s)) * traceWeight ν) := by
  have ht := hs.trans_le hst
  have hκs := collarKappa_pos ν hs
  have hκt := collarKappa_pos ν ht
  have hmono := collarKappa_mono ν hst
  have hsub := collarKappa_sub_le ν hs hst
  have hge := collarKappa_ge ν hs
  have hc0 : 0 < Real.sqrt (min 1 (4 * s)) * traceWeight ν :=
    mul_pos (Real.sqrt_pos.2 (lt_min one_pos (by linarith))) (traceWeight_pos ν)
  set κs := collarKappa ν s
  set κt := collarKappa ν t
  set x := κt * R / 2 with hx
  have hx0 : 0 < x := by positivity
  have he1 := exp_neg_le_inv hx0
  have he2 := exp_neg_le_two_div_sq hx0
  have hts : 0 ≤ t - s := by linarith
  have t1 : 2 * (κt - κs) ≤ 8 * (t - s) / κs := by
    have : 4 * (t - s) / κt ≤ 4 * (t - s) / κs :=
      div_le_div_of_nonneg_left (by positivity) hκs hmono
    have e : 8 * (t - s) / κs = 2 * (4 * (t - s) / κs) := by ring
    linarith
  have t2 : L * M ^ 2 * Real.exp (-x) ≤ 2 * L * M ^ 2 / R / κs := by
    calc L * M ^ 2 * Real.exp (-x) ≤ L * M ^ 2 * (1 / x) :=
          mul_le_mul_of_nonneg_left he1 (by positivity)
      _ = 2 * L * M ^ 2 / R / κt := by rw [hx]; field_simp
      _ ≤ 2 * L * M ^ 2 / R / κs := div_le_div_of_nonneg_left (by positivity) hκs hmono
  have t3 : L * (2 * κt * M) * Real.exp (-x) ≤ 16 * L * M / R ^ 2 / κs := by
    calc L * (2 * κt * M) * Real.exp (-x) ≤ L * (2 * κt * M) * (2 / x ^ 2) :=
          mul_le_mul_of_nonneg_left he2 (by positivity)
      _ = 16 * L * M / R ^ 2 / κt := by rw [hx]; field_simp; ring
      _ ≤ 16 * L * M / R ^ 2 / κs := div_le_div_of_nonneg_left (by positivity) hκs hmono
  have hK : 0 ≤ 8 * (t - s) + 2 * L * M ^ 2 / R + 16 * L * M / R ^ 2 + 3 / (s * ℓ₁ ^ 4) +
      3 / (s * ℓ₂ ^ 4) := by positivity
  have hfin := div_le_div_of_nonneg_left hK hc0 hge
  have hsplit : (8 * (t - s) + 2 * L * M ^ 2 / R + 16 * L * M / R ^ 2 + 3 / (s * ℓ₁ ^ 4) +
      3 / (s * ℓ₂ ^ 4)) / κs = 8 * (t - s) / κs + 2 * L * M ^ 2 / R / κs +
        16 * L * M / R ^ 2 / κs + (3 / (s * ℓ₁ ^ 4) + 3 / (s * ℓ₂ ^ 4)) / κs := by ring
  have hexp : L * ((M ^ 2 + 2 * κt * M) * Real.exp (-x)) =
      L * M ^ 2 * Real.exp (-x) + L * (2 * κt * M) * Real.exp (-x) := by ring
  rw [hexp]
  linarith

/-! ### The data -/

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-- **Two cut circles with flat collars in charts with disjoint sources.** -/
structure FlatTwoChartCut (Ar : ComplexFibreSmoothAreaDensity 𝔛)
    (Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛) where
  C₁ : FlatCollar Ar Hm
  C₂ : FlatCollar Ar Hm
  r₁ : ℝ
  r₂ : ℝ
  lo₁ : C₁.lo < r₁
  hi₁ : r₁ < C₁.hi
  lo₂ : C₂.lo < r₂
  hi₂ : r₂ < C₂.hi
  le₁ : C₁.hi ≤ 1
  le₂ : C₂.hi ≤ 1
  disj : Disjoint (complexFibreLineFrameChart 𝔛 C₁.j).source
    (complexFibreLineFrameChart 𝔛 C₂.j).source

variable {Ar : ComplexFibreSmoothAreaDensity 𝔛} {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛}
  (D : FlatTwoChartCut Ar Hm) (Pt : ComplexFibreFiniteFramePartition 𝔛)

namespace FlatTwoChartCut

/-- The cut along `|z| = r₁` (chart of `C₁`) and `|z| = r₂` (chart of `C₂`). -/
def toCut : TwoChartCut 𝔛 where
  c₁ := D.C₁.circle D.r₁ D.lo₁ D.hi₁
  c₂ := D.C₂.circle D.r₂ D.lo₂ D.hi₂
  disj := D.disj

/-- **The closed form of the cut.** -/
abbrev form := twoChartClosedForm Pt Ar Hm D.toCut

end FlatTwoChartCut

/-- One circle of the cut: the per-circle diagonal bound. -/
theorem circle_diag_entry_le (C : FlatCollar Ar Hm) (hC1 : C.hi ≤ 1) {r₀ : ℝ} (h₁ : C.lo < r₀)
    (h₂ : r₀ < C.hi)
    (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 Pt Ar Hm) →L[ℝ] TwoCircleTraceSpace)
    (hγ : Function.Surjective γ) (i : Fin 2)
    (hγi : ∀ u, twoComp i (γ u) = neckTraceReal (C.circle r₀ h₁ h₂) Pt Ar Hm u)
    (hγo : ∀ j : Fin 2, j ≠ i → ∀ U : 𝓓(complexFibreLineFrameTarget 𝔛 C.j, ℂ),
      twoComp j (γ (Realify.up (complexFibreGlobalChartGraphTest 𝔛 Pt Ar Hm C.j U))) = 0)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℤ) (r : Bool),
      ⟪((atlasClosedForm 𝔛 Pt Ar Hm γ hγ).R t - (atlasClosedForm 𝔛 Pt Ar Hm γ hγ).R s)
          (twoVec (i, n, r)), twoVec (i, n, r)⟫_ℝ ≤
        K / traceWeight ((n : ℝ) + 1 / 2) ^ 2 := by
  have ht := hs.trans hst
  set a := (C.lo + r₀) / 2
  set b := (r₀ + C.hi) / 2
  have ha : C.lo < a := by simp only [a]; linarith
  have har : a < r₀ := by simp only [a]; linarith
  have hrb : r₀ < b := by simp only [b]; linarith
  have hb : b < C.hi := by simp only [b]; linarith
  have hb1 : b ≤ 1 := by linarith
  have hγi' : ∀ u, twoComp i (γ u) =
      neckTraceReal (C.circle r₀ (ha.trans har) (hrb.trans hb)) Pt Ar Hm u := hγi
  obtain ⟨M, R, hM0, hR, hU⟩ := fc_R_upper C Pt γ hγ ha har hrb hb hb1 i hγi' hγo
  have hℓ₁ : 0 < Real.log (r₀ / a) := fc_length_pos C ha har
  have hℓ₂ : 0 < Real.log (b / r₀) := fc_length_pos C (ha.trans har) hrb
  have hL : 0 ≤ Real.log (b / a) := (fc_length_pos C ha (har.trans hrb)).le
  set K' := 8 * (t - s) + 2 * Real.log (b / a) * M ^ 2 / R + 16 * Real.log (b / a) * M / R ^ 2 +
    3 / (s * Real.log (r₀ / a) ^ 4) + 3 / (s * Real.log (b / r₀) ^ 4)
  have hK' : 0 ≤ K' := by have : 0 ≤ t - s := by linarith
                          positivity
  have hc0 : 0 < Real.sqrt (min 1 (4 * s)) := Real.sqrt_pos.2 (lt_min one_pos (by linarith))
  refine ⟨π / 2 * K' / Real.sqrt (min 1 (4 * s)), by positivity, fun n r => ?_⟩
  rw [ContinuousLinearMap.sub_apply, inner_sub_left]
  set ν : ℝ := (n : ℝ) + 1 / 2
  have hw := traceWeight_pos ν
  have hlR := lowR_ge (collarKappa_sq ν hs.le) hs (abs_lt_collarKappa ν hs) hℓ₁
  have hlL := lowL_ge (collarKappa_sq ν hs.le) hs (abs_lt_collarKappa ν hs) hℓ₂
  have hlow : 2 * collarKappa ν s - (3 / (s * Real.log (r₀ / a) ^ 4) +
      3 / (s * Real.log (b / r₀) ^ 4)) / collarKappa ν s ≤
      lowR (collarKappa ν s) ν (Real.log (r₀ / a)) + lowL (collarKappa ν s) ν (Real.log (b / r₀)) := by
    have e : (3 / (s * Real.log (r₀ / a) ^ 4) + 3 / (s * Real.log (b / r₀) ^ 4)) / collarKappa ν s =
        3 / (s * Real.log (r₀ / a) ^ 4 * collarKappa ν s) +
          3 / (s * Real.log (b / r₀) ^ 4 * collarKappa ν s) := by
      rw [add_div, div_div, div_div]
    rw [e]; linarith
  have hg := gap_two_le ν hs hst.le hℓ₁ hℓ₂ hL hM0 hR hlow
  exact entry_le_of_bounds hw hc0 hK' le_rfl (hU t ht n r)
    (fc_R_lower C Pt γ hγ ha har hrb hb i hγi' hs n r) hg

namespace FlatTwoChartCut

theorem form_γ_fst (u) : twoComp 0 ((D.form Pt).γ u) =
    neckTraceReal (D.C₁.circle D.r₁ D.lo₁ D.hi₁) Pt Ar Hm u := by
  rw [twoComp_zero]; rfl

theorem form_γ_snd (u) : twoComp 1 ((D.form Pt).γ u) =
    neckTraceReal (D.C₂.circle D.r₂ D.lo₂ D.hi₂) Pt Ar Hm u := by
  rw [twoComp_one]; rfl

theorem form_γ_snd_test (U : 𝓓(complexFibreLineFrameTarget 𝔛 D.C₁.j, ℂ)) :
    twoComp 1 ((D.form Pt).γ
      (Realify.up (complexFibreGlobalChartGraphTest 𝔛 Pt Ar Hm D.C₁.j U))) = 0 := by
  rw [form_γ_snd, neckTraceReal, Realify.map_apply, Realify.down_up,
    traceGraph_chartGraphTest_eq_zero_of_disjoint Pt Ar Hm _ D.disj U]
  rfl

theorem form_γ_fst_test (U : 𝓓(complexFibreLineFrameTarget 𝔛 D.C₂.j, ℂ)) :
    twoComp 0 ((D.form Pt).γ
      (Realify.up (complexFibreGlobalChartGraphTest 𝔛 Pt Ar Hm D.C₂.j U))) = 0 := by
  rw [form_γ_fst, neckTraceReal, Realify.map_apply, Realify.down_up,
    traceGraph_chartGraphTest_eq_zero_of_disjoint Pt Ar Hm _ D.disj.symm U]
  rfl

/-- **Diagonal entries of `R(t) − R(s)` are `O(w⁻²)`**, uniformly. -/
theorem diag_entry_le {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ K : ℝ, ∀ k : TwoIdx,
      ⟪((D.form Pt).R t - (D.form Pt).R s) (twoVec k), twoVec k⟫_ℝ ≤
        K / traceWeight ((k.2.1 : ℝ) + 1 / 2) ^ 2 := by
  obtain ⟨K₁, hK₁, h₁⟩ := circle_diag_entry_le Pt D.C₁ D.le₁ D.lo₁ D.hi₁ _
    (tcTrace_surjective Pt Ar Hm D.toCut) 0 (D.form_γ_fst Pt)
    (fun j hj U => by
      have : j = 1 := by fin_cases j <;> simp_all
      subst this; exact D.form_γ_snd_test Pt U) hs hst
  obtain ⟨K₂, hK₂, h₂⟩ := circle_diag_entry_le Pt D.C₂ D.le₂ D.lo₂ D.hi₂ _
    (tcTrace_surjective Pt Ar Hm D.toCut) 1 (D.form_γ_snd Pt)
    (fun j hj U => by
      have : j = 0 := by fin_cases j <;> simp_all
      subst this; exact D.form_γ_fst_test Pt U) hs hst
  refine ⟨K₁ + K₂, ?_⟩
  rintro ⟨i, n, r⟩
  have hw := pow_pos (traceWeight_pos ((n : ℝ) + 1 / 2)) 2
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact (h₁ n r).trans (div_le_div_of_nonneg_right (by linarith) hw.le)
  · exact (h₂ n r).trans (div_le_div_of_nonneg_right (by linarith) hw.le)

/-- **The diagonal sum is finite.** -/
theorem diag_sum_ne_top {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∑' k, ENNReal.ofReal
      ⟪((D.form Pt).R t - (D.form Pt).R s) (twoCircleBasis k), twoCircleBasis k⟫_ℝ ≠ ⊤ := by
  obtain ⟨K, hK⟩ := D.diag_entry_le Pt hs hst
  refine ne_top_of_le_ne_top
    (b := ∑' k : TwoIdx, ENNReal.ofReal (K / traceWeight ((k.2.1 : ℝ) + 1 / 2) ^ 2)) ?_
    (ENNReal.tsum_le_tsum fun k => by
      rw [twoCircleBasis_apply]; exact ENNReal.ofReal_le_ofReal (hK k))
  rw [tsum_twoIdx (fun n => ENNReal.ofReal (K / traceWeight ((n : ℝ) + 1 / 2) ^ 2))]
  exact ENNReal.mul_ne_top (by simp) (tsum_annulus_bound_ne_top (by norm_num) (by norm_num) K)

/-- **`P(t)` is Hilbert–Schmidt.** -/
theorem isHilbertSchmidt_P {t : ℝ} (ht : 0 < t) : IsHilbertSchmidt ((D.form Pt).P t) :=
  (D.form Pt).isHilbertSchmidt_P_of_diag (half_pos ht) (half_lt_self ht) twoCircleBasis
    (D.diag_sum_ne_top Pt (half_pos ht) (half_lt_self ht))

/-- **Krein trace identity.** -/
theorem trace_identity {t : ℝ} (ht : 0 < t) :
    IsNuclear (((D.form Pt).toFormData t ht).resolvent -
        ((D.form Pt).toFormData t ht).dirichletResolvent) ∧
      IsNuclear (deriv (D.form Pt).R t) ∧
      trace (((D.form Pt).toFormData t ht).resolvent -
          ((D.form Pt).toFormData t ht).dirichletResolvent) =
        trace (((D.form Pt).toFormData t ht).dtnInv ∘L deriv (D.form Pt).R t) :=
  ClosedForm.trace_resolvent_sub_eq_trace_dtnInv_deriv_of_hs _ ht (D.isHilbertSchmidt_P Pt ht)

end FlatTwoChartCut

end ArithCoh.Jorgenson.Gluing.CappedHS
