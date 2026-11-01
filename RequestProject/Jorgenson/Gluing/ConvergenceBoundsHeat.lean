module

public import RequestProject.Jorgenson.Gluing.ConvergenceLaplace

/-!
# T7: the heat-coefficient cancellations `hlead`, `hconst` from the Laplace side

The leading and constant heat coefficients of the double difference are **forced to cancel** by
the Laplace identity and a domination bound; no geometry (area or Euler characteristic) is
needed:

* `lead_eq_zero_of_laplace`: if `|D(t) − a/t − c| ≤ C t^p` on `(0, τ]` (`p > 0`) and
  `e^{−st} D(t)` is integrable on `(0, ∞)` for one `s`, then `a = 0` (`1/t` is not integrable at
  `0`);
* `const_eq_zero_of_laplace`: if `|D(t) − c| ≤ C t^p` on `(0, τ]`, `e^{−st} D(t)` is integrable
  for every `s > 0` and `|∫₀^∞ e^{−λt} D(t) dt| ≤ g(λ)` with `g` integrable on `(0, ∞)`, then
  `c = 0` (Abelian theorem: `λ ∫ e^{−λt} D → c` as `λ → ∞`, and `1/λ` is not integrable at `∞`);
* **`hlead_hconst_of_laplaceInputs`**: for four AtlasPort surfaces and four closed forms with the
  per-`λ` hypothesis `FourSurfaceLaplaceInputs` (Krein spectral inputs and the Dirichlet
  cancellation `hδ`), if the Krein double difference `Φ = Σ± Tr(R⁻¹R′)` satisfies
  `|Φ(λ)| ≤ g(λ)` on `(0, ∞)` with `g` integrable, then the alternating sums of the leading and of
  the constant heat coefficients vanish — exactly the hypotheses `hlead`, `hconst` of
  `atlas_logDet_doubleDifference_eq_integral_kreinTrace`.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.Convergence

open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Archimedean ArithCoh.Archimedean.HeatZetaBridge ArithCoh.Archimedean.AtlasPort

/-! ### Elementary Laplace facts -/

theorem integrableOn_exp_neg_mul_Ioi' {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-(s * t))) (Ioi 0) := by
  refine (integrableOn_exp_neg_mul_Ioi hs).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [mul_comm]

theorem integral_exp_neg_mul_Ioi' {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) = 1 / s := by
  rw [← integral_exp_neg_mul_Ioi hs]
  simp only [mul_comm]

theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => t ^ p * Real.exp (-(s * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := p) (p := 1) (b := s) (by linarith) le_rfl hs
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul]

theorem integral_rpow_mul_exp_neg_mul_Ioi' {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), t ^ p * Real.exp (-(s * t)) = (1 / s) ^ (p + 1) * Real.Gamma (p + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p + 1) (r := s) (by linarith) hs
  rw [← h]
  simp only [add_sub_cancel_right]

/-- `D` is integrable on `(0, τ]` if `e^{−st} D` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioc_of_laplace {D : ℝ → ℝ} {s τ : ℝ}
    (hint : IntegrableOn (fun t => Real.exp (-(s * t)) * D t) (Ioi 0)) :
    IntegrableOn D (Ioc 0 τ) := by
  have h := IntegrableOn.continuousOn_mul_of_subset (g := fun t => Real.exp (s * t))
    (K := Icc 0 τ) (by fun_prop) (hint.mono_set Ioc_subset_Ioi_self) isCompact_Icc
    measurableSet_Ioc Ioc_subset_Icc_self
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioc
  simp only
  rw [← mul_assoc, ← Real.exp_add]
  simp

/-! ### The leading coefficient -/

/-- **`a = 0`**: `1/t` is not integrable at `0`. -/
theorem lead_eq_zero_of_laplace {D : ℝ → ℝ} {a c C p τ s : ℝ} (hτ : 0 < τ) (hp : 0 < p)
    (hrem : ∀ t, 0 < t → t ≤ τ → |D t - a / t - c| ≤ C * t ^ p)
    (hint : IntegrableOn (fun t => Real.exp (-(s * t)) * D t) (Ioi 0)) : a = 0 := by
  have hD : IntegrableOn D (Ioc 0 τ) := integrableOn_Ioc_of_laplace hint
  have hmeas : AEStronglyMeasurable (fun t => D t - a / t - c) (volume.restrict (Ioc 0 τ)) := by
    refine (hD.aestronglyMeasurable.sub ?_).sub aestronglyMeasurable_const
    exact (measurable_const.div measurable_id).aestronglyMeasurable
  have hr : IntegrableOn (fun t => D t - a / t - c) (Ioc 0 τ) := by
    refine Integrable.mono' (integrableOn_const (C := C * τ ^ p) (by simp)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    refine (hrem t ht.1 ht.2).trans ?_
    have hC : 0 ≤ C := by
      have := (abs_nonneg _).trans (hrem t ht.1 ht.2)
      exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos ht.1 p)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2 hp.le) hC
  have hinv : IntegrableOn (fun t => a / t) (Ioc 0 τ) := by
    have h : IntegrableOn (fun t => D t - (D t - a / t - c) - c) (Ioc 0 τ) :=
      (hD.sub hr).sub (integrableOn_const (C := c) (s := Ioc 0 τ) (by simp))
    refine h.congr_fun (fun t _ => ?_) measurableSet_Ioc
    ring
  by_contra ha
  have h1 : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 τ) := by
    have h2 : IntegrableOn (fun t => a⁻¹ * (a / t)) (Ioc 0 τ) := hinv.const_mul a⁻¹
    refine (h2.mono_set Ioo_subset_Ioc_self).congr_fun (fun t ht => ?_)
      measurableSet_Ioo
    rw [Real.rpow_neg_one]
    field_simp
  exact absurd ((intervalIntegral.integrableOn_Ioo_rpow_iff hτ).1 h1) (by norm_num)

/-! ### The constant coefficient -/

/-- The Abelian estimate: for `λ ≥ 1`,
`|λ ∫ e^{−λt} D − c| ≤ C Γ(p+1) λ^{−p} + λ e^{τ} e^{−λτ} J`, `J = ∫_{τ}^∞ e^{−t}(|D| + |c|)`. -/
theorem abs_mul_laplace_sub_le {D : ℝ → ℝ} {c C p τ : ℝ} (hτ : 0 < τ) (hp : 0 < p)
    (hrem : ∀ t, 0 < t → t ≤ τ → |D t - c| ≤ C * t ^ p)
    (hint : ∀ s, 0 < s → IntegrableOn (fun t => Real.exp (-(s * t)) * D t) (Ioi 0))
    {lam : ℝ} (hlam : 1 ≤ lam) :
    |lam * (∫ t in Ioi 0, Real.exp (-(lam * t)) * D t) - c| ≤
      C * Real.Gamma (p + 1) * lam ^ (-p) + lam * (Real.exp τ * Real.exp (-(lam * τ)) *
        ∫ t in Ioi τ, Real.exp (-t) * (|D t| + |c|)) := by
  have hl0 : 0 < lam := by linarith
  set f : ℝ → ℝ := fun t => Real.exp (-(lam * t)) * (D t - c) with hf
  have hE := integrableOn_exp_neg_mul_Ioi' hl0
  have hfi : IntegrableOn f (Ioi 0) := by
    have : IntegrableOn (fun t => Real.exp (-(lam * t)) * D t - Real.exp (-(lam * t)) * c)
        (Ioi 0) := (hint lam hl0).sub (hE.mul_const c)
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [hf]; ring
  -- `∫ e^{−λt} D − c/λ = ∫ f`
  have e1 : (∫ t in Ioi 0, Real.exp (-(lam * t)) * D t) - c / lam = ∫ t in Ioi 0, f t := by
    have h2 : ∫ t in Ioi 0, f t = (∫ t in Ioi 0, Real.exp (-(lam * t)) * D t) -
        ∫ t in Ioi 0, Real.exp (-(lam * t)) * c := by
      rw [← integral_sub (hint lam hl0) (hE.mul_const c)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp only [hf]; ring
    rw [h2, integral_mul_const, integral_exp_neg_mul_Ioi' hl0]
    ring
  -- split at `τ`
  have hsplit : ∫ t in Ioi 0, f t = (∫ t in Ioc 0 τ, f t) + ∫ t in Ioi τ, f t := by
    rw [← Ioc_union_Ioi_eq_Ioi hτ.le]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hfi.mono_set Ioc_subset_Ioi_self) (hfi.mono_set (Ioi_subset_Ioi hτ.le))
  -- the near part
  have hG := integrableOn_rpow_mul_exp_neg_mul_Ioi hp hl0
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hrem τ hτ le_rfl)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hτ p)
  have hnear : |∫ t in Ioc 0 τ, f t| ≤ C * ((1 / lam) ^ (p + 1) * Real.Gamma (p + 1)) := by
    rw [← Real.norm_eq_abs]
    have h1 : ‖∫ t in Ioc 0 τ, f t‖ ≤ ∫ t in Ioc 0 τ, C * (t ^ p * Real.exp (-(lam * t))) := by
      refine norm_integral_le_of_norm_le ((hG.mono_set Ioc_subset_Ioi_self).const_mul C) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [hf, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have := hrem t ht.1 ht.2
      nlinarith [Real.exp_pos (-(lam * t))]
    refine h1.trans ?_
    rw [← integral_rpow_mul_exp_neg_mul_Ioi' hp hl0, ← integral_const_mul]
    refine setIntegral_mono_set (hG.const_mul C) ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have : 0 ≤ t ^ p := Real.rpow_nonneg ht.le p
    positivity
  -- the far part
  have hJ : IntegrableOn (fun t => Real.exp (-t) * (|D t| + |c|)) (Ioi τ) := by
    have h1 : IntegrableOn (fun t => ‖Real.exp (-(1 * t)) * D t‖ + Real.exp (-(1 * t)) * |c|)
        (Ioi 0) :=
      ((hint 1 one_pos).norm).add ((integrableOn_exp_neg_mul_Ioi' one_pos).mul_const |c|)
    refine (h1.mono_set (Ioi_subset_Ioi hτ.le)).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    ring
  have hfar : |∫ t in Ioi τ, f t| ≤ Real.exp τ * Real.exp (-(lam * τ)) *
      ∫ t in Ioi τ, Real.exp (-t) * (|D t| + |c|) := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hJ.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : τ < t)
    simp only [hf, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(lam * t)) ≤ Real.exp τ * Real.exp (-(lam * τ)) * Real.exp (-t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    have habs : |D t - c| ≤ |D t| + |c| := abs_sub _ _
    calc Real.exp (-(lam * t)) * |D t - c|
        ≤ (Real.exp τ * Real.exp (-(lam * τ)) * Real.exp (-t)) * (|D t| + |c|) :=
          mul_le_mul hexp habs (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- assemble
  have e2 : lam * (∫ t in Ioi 0, Real.exp (-(lam * t)) * D t) - c =
      lam * ((∫ t in Ioc 0 τ, f t) + ∫ t in Ioi τ, f t) := by
    rw [← hsplit, ← e1]; field_simp
  rw [e2, abs_mul, abs_of_pos hl0]
  have hpow : lam * (1 / lam) ^ (p + 1) = lam ^ (-p) := by
    rw [one_div, Real.inv_rpow hl0.le, Real.rpow_add hl0, Real.rpow_one, Real.rpow_neg hl0.le]
    field_simp
  calc lam * |(∫ t in Ioc 0 τ, f t) + ∫ t in Ioi τ, f t|
      ≤ lam * (|∫ t in Ioc 0 τ, f t| + |∫ t in Ioi τ, f t|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hl0.le
    _ ≤ lam * (C * ((1 / lam) ^ (p + 1) * Real.Gamma (p + 1)) +
          Real.exp τ * Real.exp (-(lam * τ)) * ∫ t in Ioi τ, Real.exp (-t) * (|D t| + |c|)) :=
        mul_le_mul_of_nonneg_left (add_le_add hnear hfar) hl0.le
    _ = C * Real.Gamma (p + 1) * (lam * (1 / lam) ^ (p + 1)) + lam * (Real.exp τ *
          Real.exp (-(lam * τ)) * ∫ t in Ioi τ, Real.exp (-t) * (|D t| + |c|)) := by ring
    _ = _ := by rw [hpow]

theorem tendsto_mul_exp_neg_mul {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun lam : ℝ => lam * Real.exp (-(lam * τ))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.atTop_mul_const hτ)).const_mul τ⁻¹
  rw [mul_zero] at h
  refine h.congr fun lam => ?_
  simp only [Function.comp_apply, id, pow_one]
  field_simp

/-- **`c = 0`**: the Abelian limit `λ L(λ) → c` and non-integrability of `1/λ` at `∞`. -/
theorem const_eq_zero_of_laplace {D : ℝ → ℝ} {c C p τ : ℝ} {g : ℝ → ℝ} (hτ : 0 < τ)
    (hp : 0 < p) (hrem : ∀ t, 0 < t → t ≤ τ → |D t - c| ≤ C * t ^ p)
    (hint : ∀ s, 0 < s → IntegrableOn (fun t => Real.exp (-(s * t)) * D t) (Ioi 0))
    (hg : IntegrableOn g (Ioi 0))
    (hbd : ∀ lam, 0 < lam → |∫ t in Ioi 0, Real.exp (-(lam * t)) * D t| ≤ g lam) : c = 0 := by
  by_contra hc
  have hc0 : 0 < |c| := abs_pos.2 hc
  set J := ∫ t in Ioi τ, Real.exp (-t) * (|D t| + |c|)
  have hT : Tendsto (fun lam : ℝ => C * Real.Gamma (p + 1) * lam ^ (-p) +
      Real.exp τ * J * (lam * Real.exp (-(lam * τ)))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop hp).const_mul (C * Real.Gamma (p + 1))
    have h2 := (tendsto_mul_exp_neg_mul hτ).const_mul (Real.exp τ * J)
    simpa using h1.add h2
  have hev : ∀ᶠ lam in atTop, C * Real.Gamma (p + 1) * lam ^ (-p) +
      Real.exp τ * J * (lam * Real.exp (-(lam * τ))) < |c| / 2 :=
    hT.eventually (gt_mem_nhds (by linarith))
  obtain ⟨Λ, hΛ⟩ := eventually_atTop.1 hev
  set Λ' := max Λ 1
  have hΛ'0 : 0 < Λ' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hlow : ∀ lam ∈ Ioi Λ', |c| / 2 * lam ^ (-1 : ℝ) ≤ g lam := by
    intro lam (hl : Λ' < lam)
    have hl1 : 1 ≤ lam := (le_max_right _ _).trans hl.le
    have hl0 : 0 < lam := by linarith
    have hA := abs_mul_laplace_sub_le hτ hp hrem hint hl1
    have hB := hΛ lam ((le_max_left _ _).trans hl.le)
    set L := ∫ t in Ioi 0, Real.exp (-(lam * t)) * D t
    have hAB : |lam * L - c| < |c| / 2 := by
      refine lt_of_le_of_lt hA ?_
      calc C * Real.Gamma (p + 1) * lam ^ (-p) +
            lam * (Real.exp τ * Real.exp (-(lam * τ)) * J)
          = C * Real.Gamma (p + 1) * lam ^ (-p) +
            Real.exp τ * J * (lam * Real.exp (-(lam * τ))) := by ring
        _ < |c| / 2 := hB
    have h1 : |c| / 2 ≤ lam * |L| := by
      have := abs_sub_abs_le_abs_sub c (lam * L)
      rw [abs_sub_comm, abs_mul, abs_of_pos hl0] at this
      linarith
    have h2 : |c| / 2 * lam ^ (-1 : ℝ) ≤ |L| := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hl0]
      linarith
    exact h2.trans (hbd lam hl0)
  have hint' : IntegrableOn (fun lam : ℝ => |c| / 2 * lam ^ (-1 : ℝ)) (Ioi Λ') := by
    refine Integrable.mono' (hg.mono_set (Ioi_subset_Ioi hΛ'0.le)) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine continuousOn_const.mul fun x (hx : Λ' < x) => ?_
      exact (Real.continuousAt_rpow_const x (-1) (Or.inl (hΛ'0.trans hx).ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hl
      have hl0 : 0 < lam := hΛ'0.trans hl
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hlow lam hl
  have h3 : IntegrableOn (fun lam : ℝ => lam ^ (-1 : ℝ)) (Ioi Λ') := by
    have h4 : IntegrableOn (fun lam : ℝ => 2 / |c| * (|c| / 2 * lam ^ (-1 : ℝ))) (Ioi Λ') :=
      hint'.const_mul (2 / |c|)
    refine h4.congr_fun (fun lam _ => ?_) measurableSet_Ioi
    field_simp
  exact absurd ((integrableOn_Ioi_rpow_iff hΛ'0).1 h3) (by norm_num)

/-! ### Application: the four-surface double difference -/

section Atlas

variable {𝔐₁ 𝔐₀ 𝔐₁' 𝔐₀' : Type}
  [TopologicalSpace 𝔐₁] [CompactSpace 𝔐₁] [T2Space 𝔐₁]
  [TopologicalSpace 𝔐₀] [CompactSpace 𝔐₀] [T2Space 𝔐₀]
  [TopologicalSpace 𝔐₁'] [CompactSpace 𝔐₁'] [T2Space 𝔐₁']
  [TopologicalSpace 𝔐₀'] [CompactSpace 𝔐₀'] [T2Space 𝔐₀']
  {𝔛₁ : LineAtlas 𝔐₁} {𝔛₀ : LineAtlas 𝔐₀} {𝔛₁' : LineAtlas 𝔐₁'} {𝔛₀' : LineAtlas 𝔐₀'}
  (P₁ : ComplexFibreFiniteFramePartition 𝔛₁) (A₁ : ComplexFibreSmoothAreaDensity 𝔛₁)
  (H₁ : ComplexFibreSmoothLineCoefficientMetric 𝔛₁)
  (P₀ : ComplexFibreFiniteFramePartition 𝔛₀) (A₀ : ComplexFibreSmoothAreaDensity 𝔛₀)
  (H₀ : ComplexFibreSmoothLineCoefficientMetric 𝔛₀)
  (P₁' : ComplexFibreFiniteFramePartition 𝔛₁') (A₁' : ComplexFibreSmoothAreaDensity 𝔛₁')
  (H₁' : ComplexFibreSmoothLineCoefficientMetric 𝔛₁')
  (P₀' : ComplexFibreFiniteFramePartition 𝔛₀') (A₀' : ComplexFibreSmoothAreaDensity 𝔛₀')
  (H₀' : ComplexFibreSmoothLineCoefficientMetric 𝔛₀')

variable {V₁ V₀ V₁' V₀' B₁ B₀ B₁' B₀' W₁ W₀ W₁' W₀' : Type*}
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁'] [InnerProductSpace ℝ V₁'] [CompleteSpace V₁']
  [NormedAddCommGroup V₀'] [InnerProductSpace ℝ V₀'] [CompleteSpace V₀']
  [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup B₀] [InnerProductSpace ℝ B₀] [CompleteSpace B₀]
  [NormedAddCommGroup B₁'] [InnerProductSpace ℝ B₁'] [CompleteSpace B₁']
  [NormedAddCommGroup B₀'] [InnerProductSpace ℝ B₀'] [CompleteSpace B₀']
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁'] [CompleteSpace W₁']
  [NormedAddCommGroup W₀'] [InnerProductSpace ℝ W₀'] [CompleteSpace W₀']

/-- The per-`λ` Laplace identity of the heat double difference: `e^{−λt} D(t)` is integrable and
`∫₀^∞ e^{−λt} D = ½ Φ(λ)`. -/
theorem laplace_heatDoubleDifference {F₁ : ClosedForm V₁ B₁ W₁} {F₀ : ClosedForm V₀ B₀ W₀}
    {F₁' : ClosedForm V₁' B₁' W₁'} {F₀' : ClosedForm V₀' B₀' W₀'}
    (hS : FourSurfaceLaplaceInputs P₁ A₁ H₁ P₀ A₀ H₀ P₁' A₁' H₁' P₀' A₀' H₀' F₁ F₀ F₁' F₀')
    {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun t => Real.exp (-(lam * t)) *
      (spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁) t -
        spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀ P₀ A₀ H₀) t -
        spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁' P₁' A₁' H₁') t +
        spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀' P₀' A₀' H₀') t))
      (Ioi 0) ∧
    ∫ t in Ioi 0, Real.exp (-(lam * t)) *
      (spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁) t -
        spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀ P₀ A₀ H₀) t -
        spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁' P₁' A₁' H₁') t +
        spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀' P₀' A₀' H₀') t) =
      (1 / 2) * (kreinTrace F₁ lam - kreinTrace F₀ lam - kreinTrace F₁' lam +
        kreinTrace F₀' lam) := by
  set e₁ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁
  set e₀ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀ P₀ A₀ H₀
  set f₁ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁' P₁' A₁' H₁'
  set f₀ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀' P₀' A₀' H₀'
  obtain ⟨S₁, S₀, S₁', S₀', h₁, h₀, h₁', h₀', hδ⟩ := hS lam hlam
  have i₁ := S₁.trace_eq_laplace.1
  have i₀ := S₀.trace_eq_laplace.1
  have i₁' := S₁'.trace_eq_laplace.1
  have i₀' := S₀'.trace_eq_laplace.1
  have hsum : IntegrableOn (fun t =>
      Real.exp (-(lam * t)) * (spectralTrace S₁.ℓ t - spectralTrace S₁.m t) -
      Real.exp (-(lam * t)) * (spectralTrace S₀.ℓ t - spectralTrace S₀.m t) -
      Real.exp (-(lam * t)) * (spectralTrace S₁'.ℓ t - spectralTrace S₁'.m t) +
      Real.exp (-(lam * t)) * (spectralTrace S₀'.ℓ t - spectralTrace S₀'.m t)) (Ioi 0) :=
    ((i₁.sub i₀).sub i₁').add i₀'
  have hhalf : IntegrableOn (fun t => (1 / 2) * (
      Real.exp (-(lam * t)) * (spectralTrace S₁.ℓ t - spectralTrace S₁.m t) -
      Real.exp (-(lam * t)) * (spectralTrace S₀.ℓ t - spectralTrace S₀.m t) -
      Real.exp (-(lam * t)) * (spectralTrace S₁'.ℓ t - spectralTrace S₁'.m t) +
      Real.exp (-(lam * t)) * (spectralTrace S₀'.ℓ t - spectralTrace S₀'.m t))) (Ioi 0) :=
    hsum.const_mul (1 / 2)
  refine ⟨hhalf.congr_fun (fun t (ht : 0 < t) => ?_) measurableSet_Ioi, ?_⟩
  · rw [h₁ t ht, h₀ t ht, h₁' t ht, h₀' t ht]
    have := hδ t ht
    linear_combination (-(1 / 2) * Real.exp (-(lam * t))) * this
  · have h2 := KreinSpectralInputs.laplace_doubleDifference_two S₁ S₀ S₁' S₀' h₁ h₀ h₁' h₀' hδ
    have e : (fun t => Real.exp (-(lam * t)) * (2 * (spectralTrace e₁ t - spectralTrace e₀ t -
        spectralTrace f₁ t + spectralTrace f₀ t))) =
        fun t => 2 * (Real.exp (-(lam * t)) * (spectralTrace e₁ t - spectralTrace e₀ t -
        spectralTrace f₁ t + spectralTrace f₀ t)) := by
      funext t; ring
    rw [e, integral_const_mul] at h2
    simp only [kreinTrace_of_pos _ hlam]
    rw [← h2]; ring

/-- **T7: `hlead` and `hconst` from the Laplace side.** For four AtlasPort surfaces and four
closed forms with `FourSurfaceLaplaceInputs`, if `|Φ| ≤ g` on `(0, ∞)` with `g` integrable
(`Φ = Σ± kreinTrace`), the alternating sums of the leading and of the constant heat coefficients
vanish. -/
theorem hlead_hconst_of_laplaceInputs {F₁ : ClosedForm V₁ B₁ W₁} {F₀ : ClosedForm V₀ B₀ W₀}
    {F₁' : ClosedForm V₁' B₁' W₁'} {F₀' : ClosedForm V₀' B₀' W₀'}
    (hS : FourSurfaceLaplaceInputs P₁ A₁ H₁ P₀ A₀ H₀ P₁' A₁' H₁' P₀' A₀' H₀' F₁ F₀ F₁' F₀')
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hbd : ∀ lam ∈ Ioi (0 : ℝ), |kreinTrace F₁ lam - kreinTrace F₀ lam - kreinTrace F₁' lam +
      kreinTrace F₀' lam| ≤ g lam) :
    (complexFibreIntegratedHeatTwoTermExpansion 𝔛₁ P₁ A₁ H₁).leading -
        (complexFibreIntegratedHeatTwoTermExpansion 𝔛₀ P₀ A₀ H₀).leading -
        (complexFibreIntegratedHeatTwoTermExpansion 𝔛₁' P₁' A₁' H₁').leading +
        (complexFibreIntegratedHeatTwoTermExpansion 𝔛₀' P₀' A₀' H₀').leading = 0 ∧
    (complexFibreIntegratedHeatTwoTermExpansion 𝔛₁ P₁ A₁ H₁).constantTerm -
        (complexFibreIntegratedHeatTwoTermExpansion 𝔛₀ P₀ A₀ H₀).constantTerm -
        (complexFibreIntegratedHeatTwoTermExpansion 𝔛₁' P₁' A₁' H₁').constantTerm +
        (complexFibreIntegratedHeatTwoTermExpansion 𝔛₀' P₀' A₀' H₀').constantTerm = 0 := by
  set e₁ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁
  set e₀ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀ P₀ A₀ H₀
  set f₁ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁' P₁' A₁' H₁'
  set f₀ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₀' P₀' A₀' H₀'
  set E₁ := complexFibreIntegratedHeatTwoTermExpansion 𝔛₁ P₁ A₁ H₁
  set E₀ := complexFibreIntegratedHeatTwoTermExpansion 𝔛₀ P₀ A₀ H₀
  set G₁ := complexFibreIntegratedHeatTwoTermExpansion 𝔛₁' P₁' A₁' H₁'
  set G₀ := complexFibreIntegratedHeatTwoTermExpansion 𝔛₀' P₀' A₀' H₀'
  set D : ℝ → ℝ := fun t => spectralTrace e₁ t - spectralTrace e₀ t - spectralTrace f₁ t +
    spectralTrace f₀ t with hD
  set a := E₁.leading - E₀.leading - G₁.leading + G₀.leading
  set c := E₁.constantTerm - E₀.constantTerm - G₁.constantTerm + G₀.constantTerm
  set C := E₁.errorConstant + E₀.errorConstant + G₁.errorConstant + G₀.errorConstant
  set τ := min (min E₁.time E₀.time) (min G₁.time G₀.time)
  have hτ : 0 < τ := lt_min (lt_min E₁.time_pos E₀.time_pos) (lt_min G₁.time_pos G₀.time_pos)
  have hL := fun lam (hlam : 0 < lam) =>
    laplace_heatDoubleDifference P₁ A₁ H₁ P₀ A₀ H₀ P₁' A₁' H₁' P₀' A₀' H₀' hS hlam
  have hrem : ∀ t, 0 < t → t ≤ τ → |D t - a / t - c| ≤ C * t ^ (1 / (2 : ℝ)) := by
    intro t ht htτ
    have x₁ := E₁.remainder t ht (htτ.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have x₀ := E₀.remainder t ht (htτ.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have y₁ := G₁.remainder t ht (htτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have y₀ := G₀.remainder t ht (htτ.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hE₁ : E₁.exponent = 1 / 2 := rfl
    have hE₀ : E₀.exponent = 1 / 2 := rfl
    have hG₁ : G₁.exponent = 1 / 2 := rfl
    have hG₀ : G₀.exponent = 1 / 2 := rfl
    rw [hE₁] at x₁
    rw [hE₀] at x₀
    rw [hG₁] at y₁
    rw [hG₀] at y₀
    have e : D t - a / t - c =
        (spectralTrace e₁ t - E₁.leading / t - E₁.constantTerm) -
        (spectralTrace e₀ t - E₀.leading / t - E₀.constantTerm) -
        (spectralTrace f₁ t - G₁.leading / t - G₁.constantTerm) +
        (spectralTrace f₀ t - G₀.leading / t - G₀.constantTerm) := by
      simp only [hD, a, c]; ring
    rw [e]
    simp only [C, add_mul]
    have a₁ := abs_le.1 x₁
    have a₀ := abs_le.1 x₀
    have b₁ := abs_le.1 y₁
    have b₀ := abs_le.1 y₀
    rw [abs_le]
    constructor <;> linarith [a₁.1, a₁.2, a₀.1, a₀.2, b₁.1, b₁.2, b₀.1, b₀.2]
  have ha : a = 0 := lead_eq_zero_of_laplace (s := 1) hτ (by norm_num) hrem (hL 1 one_pos).1
  refine ⟨ha, ?_⟩
  have hrem' : ∀ t, 0 < t → t ≤ τ → |D t - c| ≤ C * t ^ (1 / (2 : ℝ)) := by
    intro t ht htτ
    have := hrem t ht htτ
    rwa [ha, zero_div, sub_zero] at this
  have hg2 : IntegrableOn (fun lam => g lam / 2) (Ioi 0) := hg.div_const 2
  refine const_eq_zero_of_laplace hτ (by norm_num) hrem' (fun s hs => (hL s hs).1) hg2
    fun lam hlam => ?_
  rw [(hL lam hlam).2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := hbd lam hlam
  linarith

end Atlas

end ArithCoh.Jorgenson.Gluing.Convergence
