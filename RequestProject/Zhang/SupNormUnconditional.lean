import RequestProject.Zhang.SupNormFibre
import RequestProject.Archimedean.ComplexFibreSmoothLineMetric
import RequestProject.Archimedean.ComplexFibreFiniteFramePartition
import RequestProject.Archimedean.ComplexFibreCompact

/-!
# The sup-norm versus `L²` bound on `X_σ`, unconditionally

Let `h` be a smooth metric on a line bundle `L` over `X_σ`
(`ComplexFibreSmoothLineCoefficientMetric`: frame weights `w_i = ‖e_i‖²`),
`ψ_i` smooth functions on the frame charts (the local weights of a second
metrized line `M` written in the frames of `L`, `‖·‖²_M = e^{−ψ_i}`), `A` a
smooth area density and `P` a finite frame partition of unity. A holomorphic
section of `L^{⊗ n} ⊗ M` is given in the frame charts by holomorphic `f_i`, and
its pointwise squared norm is

  `N(φ_i⁻¹ z) = |f_i(z)|² · w_i(z)^n · e^{−ψ_i(z)} = |f_i(z)|² e^{−(n φ_i + ψ_i)(z)}`,
  with `φ_i = −log w_i`.

**`sup_le_L2_unconditional`**: there are `C > 0` and `n₀`, depending only on
`(P, A, h, ψ)` (not on `n` or on the section), such that for every `n ≥ n₀`
and every such section

  `N(x) ≤ C n² ∫_{X_σ} N dμ_A` for all `x ∈ X_σ`,

i.e. `‖s‖_sup ≤ √C · n · ‖s‖_{L²}`. All the data of `sup_le_L2_frameAtlas`
(SupNormFibre.lean) are produced here:

* the chart pieces are the topological supports `tsupport (P.weight i)`
  (compact, covering `X_σ`, contained in the chart sources);
* the margin `r₀` comes from `IsCompact.exists_cthickening_subset_open`;
* the uniform Lipschitz constants of `φ_i, ψ_i` come from the mean value
  inequality and a bound on the derivative over the compact thickening
  (`exists_margin_lipschitz`);
* the lower bound of the area density on the thickening comes from compactness.

The tensor powers `L^{⊗ n} ⊗ M` enter only through their frames: the frame of
`L^{⊗ n} ⊗ M` on chart `i` is `e_i^{⊗ n} ⊗ m_i`, with squared norm `w_i^n e^{−ψ_i}`.
The sheaf `sheafTensor`-power with this metric is not constructed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Real
open scoped ContDiff Topology

namespace ArithCoh.Zhang

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.Archimedean

/-- **Margin and uniform Lipschitz bound on a compact subset of an open set.** -/
theorem exists_margin_lipschitz {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ r > 0, ∃ Λ ≥ 0, cthickening r K ⊆ U ∧ IsCompact (cthickening r K) ∧
      ∀ c ∈ K, ∀ z ∈ ball c r, |f z - f c| ≤ Λ * ‖z - c‖ := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hK' : IsCompact (cthickening r K) := hK.cthickening
  have hcont : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  obtain ⟨Λ₀, hΛ₀⟩ := hK'.exists_bound_of_continuousOn (hcont.mono hrU)
  refine ⟨r, hr, max Λ₀ 0, le_max_right _ _, hrU, hK', fun c hc z hz => ?_⟩
  have hball : ball c r ⊆ cthickening r K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening hc r)
  have hdiff : ∀ y ∈ ball c r, DifferentiableAt ℝ f y := fun y hy =>
    (hf.contDiffAt (hU.mem_nhds (hrU (hball hy)))).differentiableAt (by simp)
  have h := (convex_ball c r).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun y hy => (hΛ₀ y (hball hy)).trans (le_max_left Λ₀ 0)) (mem_ball_self hr) hz
  rwa [Real.norm_eq_abs] at h

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)} {L : C.X.Modules}

local instance supUncondTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance supUncondMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance supUncondBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- **Sup norm vs `L²` on `X_σ`, polynomially in `n`, with no analytic hypotheses.** -/
theorem sup_le_L2_unconditional (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (h : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (ψ : P.frames → ℂ → ℝ)
    (hψ : ∀ i, ContDiffOn ℝ ∞ (ψ i) (complexFibreLineFrameChart C σ hSmooth L i.val).target) :
    ∃ Cst > 0, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n →
      ∀ (f : P.frames → ℂ → ℂ) (N : ComplexRationalPoint C σ → ℝ),
        Continuous N → (∀ p, 0 ≤ N p) →
        (∀ i, DifferentiableOn ℂ (f i) (complexFibreLineFrameChart C σ hSmooth L i.val).target) →
        (∀ i, ∀ z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target,
          N ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) =
            ‖f i z‖ ^ 2 * exp (-(n * (-Real.log (h.weight i.val z)) + ψ i z))) →
        ∀ x, N x ≤ Cst * (n : ℝ) ^ 2 *
          ∫ p, N p ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A := by
  classical
  letI := complexRationalPoint_compactSpace C σ
  set φc := fun i : P.frames => complexFibreLineFrameChart C σ hSmooth L i.val
  -- chart pieces and their images
  set Kset : P.frames → Set (ComplexRationalPoint C σ) := fun i => tsupport (P.weight i)
  have hKsrc : ∀ i, Kset i ⊆ (φc i).source := fun i => P.support i
  have hKimg : ∀ i, IsCompact ((φc i) '' Kset i) := fun i =>
    (isClosed_tsupport _).isCompact.image_of_continuousOn ((φc i).continuousOn.mono (hKsrc i))
  have hKimgU : ∀ i, (φc i) '' Kset i ⊆ (φc i).target := by
    rintro i _ ⟨y, hy, rfl⟩
    exact (φc i).map_source (hKsrc i hy)
  have hcover : ∀ x, ∃ i, x ∈ Kset i := by
    intro x
    by_contra hne
    push_neg at hne
    have : ∑ i, P.weight i x = 0 := Finset.sum_eq_zero fun i _ =>
      image_eq_zero_of_notMem_tsupport (hne i)
    rw [P.sum_one] at this
    exact one_ne_zero this
  rcases isEmpty_or_nonempty P.frames with hι | hι
  · refine ⟨1, one_pos, 0, fun n _ _ f N _ _ _ _ x => ?_⟩
    obtain ⟨i, _⟩ := hcover x
    exact isEmptyElim i
  -- per-chart margins, Lipschitz constants and density bounds
  have hφs : ∀ i : P.frames, ContDiffOn ℝ ∞ (fun z => -Real.log (h.weight i.val z)) (φc i).target :=
    fun i => ((h.smooth i.val).log fun z hz => (h.positive i.val z hz).ne').neg
  choose r₁ hr₁ Λ₁ hΛ₁ hsub₁ hcpt₁ hlip₁ using fun i =>
    exists_margin_lipschitz (φc i).open_target (hKimg i) (hKimgU i) (hφs i)
  choose r₂ hr₂ Λ₂ hΛ₂ hsub₂ hcpt₂ hlip₂ using fun i =>
    exists_margin_lipschitz (φc i).open_target (hKimg i) (hKimgU i) (hψ i)
  set r₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i => min (r₁ i) (r₂ i)
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff _).mpr fun i _ => lt_min (hr₁ i) (hr₂ i)
  have hr₀le : ∀ i, r₀ ≤ r₁ i ∧ r₀ ≤ r₂ i := fun i =>
    le_min_iff.mp (Finset.inf'_le _ (Finset.mem_univ i))
  -- the density is bounded below on the compact thickenings
  have hAbound : ∀ i, ∃ a > 0, ∀ z ∈ cthickening (r₁ i) ((φc i) '' Kset i), a ≤ A.weight i.val z := by
    intro i
    rcases (cthickening (r₁ i) ((φc i) '' Kset i)).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by rw [he] at hz; exact absurd hz (notMem_empty z)⟩
    obtain ⟨z₀, hz₀, hmin⟩ := (hcpt₁ i).exists_isMinOn hne
      ((A.smooth i.val).continuousOn.mono (hsub₁ i))
    exact ⟨A.weight i.val z₀, A.positive i.val z₀ (hsub₁ i hz₀), fun z hz => hmin hz⟩
  choose a ha haw using hAbound
  set a₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty a
  have ha₀ : 0 < a₀ := (Finset.lt_inf'_iff _).mpr fun i _ => ha i
  set L₁ : ℝ := Finset.univ.sup' Finset.univ_nonempty Λ₁
  set L₂ : ℝ := Finset.univ.sup' Finset.univ_nonempty Λ₂
  have hL₁ : ∀ i, Λ₁ i ≤ L₁ := fun i => Finset.le_sup' _ (Finset.mem_univ i)
  have hL₂ : ∀ i, Λ₂ i ≤ L₂ := fun i => Finset.le_sup' _ (Finset.mem_univ i)
  have hL₁0 : 0 ≤ L₁ := (hΛ₁ hι.some).trans (hL₁ _)
  have hL₂0 : 0 ≤ L₂ := (hΛ₂ hι.some).trans (hL₂ _)
  -- `n₀` with `1/n₀ < r₀`
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt r₀⁻¹
  refine ⟨exp (L₁ + L₂) / π * a₀⁻¹, by positivity, n₀, fun n hn hn0 f N hNc hN0 hhol hN x => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hrn : (n : ℝ)⁻¹ < r₀ := by
    have h1 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : r₀⁻¹ < n := lt_of_lt_of_le hn₀ h1
    rw [inv_lt_comm₀ hnR hr₀]; exact h2
  have hball_sub : ∀ i, ∀ y ∈ Kset i, closedBall (φc i y) r₀ ⊆
      cthickening (r₁ i) ((φc i) '' Kset i) := fun i y hy =>
    (closedBall_subset_closedBall (hr₀le i).1).trans
      (closedBall_subset_cthickening (mem_image_of_mem _ hy) _)
  have hball_sub₂ : ∀ i, ∀ y ∈ Kset i, closedBall (φc i y) r₀ ⊆
      cthickening (r₂ i) ((φc i) '' Kset i) := fun i y hy =>
    (closedBall_subset_closedBall (hr₀le i).2).trans
      (closedBall_subset_cthickening (mem_image_of_mem _ hy) _)
  have key := sup_le_L2_frameAtlas P A (fun i : P.frames => i.val) Kset hcover hKsrc n hn0 r₀ hrn
    (fun i y hy => (hball_sub i y hy).trans (hsub₁ i)) a₀ ha₀
    (fun i y hy z hz => (Finset.inf'_le _ (Finset.mem_univ i)).trans (haw i z (hball_sub i y hy hz)))
    f (fun i z => -Real.log (h.weight i.val z)) ψ L₁ L₂ hL₁0 hL₂0 N hNc hN0
    (fun i z hz => hN i z hz)
    (fun i y hy => (hhol i).mono (ball_subset_closedBall.trans
      ((hball_sub i y hy).trans (hsub₁ i))))
    (fun i y hy => (hφs i).continuousOn.mono ((hball_sub i y hy).trans (hsub₁ i)))
    (fun i y hy => (hψ i).continuousOn.mono ((hball_sub₂ i y hy).trans (hsub₂ i)))
    (fun i y hy z hz => (hlip₁ i _ (mem_image_of_mem _ hy) z
      (ball_subset_ball (hr₀le i).1 hz)).trans
        (mul_le_mul_of_nonneg_right (hL₁ i) (norm_nonneg _)))
    (fun i y hy z hz => (hlip₂ i _ (mem_image_of_mem _ hy) z
      (ball_subset_ball (hr₀le i).2 hz)).trans
        (mul_le_mul_of_nonneg_right (hL₂ i) (norm_nonneg _))) x
  calc N x ≤ (n : ℝ) ^ 2 * (exp (L₁ + L₂) / π * a₀⁻¹) *
        ∫ p, N p ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A := key
    _ = _ := by ring

end ArithCoh.Zhang
