import FaltingsArakelovAdmissibleOmegaRegularity

/-! # MBerg step (3a): joint smoothness of `log G` off the diagonal, in any pair of charts

For frame charts `φ_i`, `φ_k` put `L(z, w) = log G(φ_i⁻¹ z, φ_k⁻¹ w)`. Given the off-diagonal
joint continuity part of `ArakelovGreenJointRegularity` (MJR), `L` is `C^∞` near every point
`(z, w)` with `φ_i⁻¹ z ≠ φ_k⁻¹ w`.

Proof: both slices are smooth off the pole, with `Δ_w L = -2π A_k(w)/V` and
`Δ_z L = -2π A_i(z)/V` (Green equation and reciprocity). So
`L(z, w) - L(z₀, w) - L(z, w₀)` is separately harmonic and jointly continuous; the mollifier
argument (`arakelovSeparatelyHarmonic_contDiffOn`) makes it smooth.

* `arakelovGreenLog_index_contDiffAt`, `arakelovGreenLog_index_laplacian`: the slice facts in an
  arbitrary frame chart (the canonical-chart versions are in the GreenLaplacian/Slice files);
* `arakelovTwoSlices_contDiffAt`: the analysis lemma with two different Laplacians;
* `arakelovGreenLog_jointContDiffAt`: the joint smoothness.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set Metric
open InnerProductSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology Classical ContDiff
namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Analysis: two slice families with fixed Laplacians -/

theorem arakelovTwoSlices_contDiffAt {Kf : ℂ × ℂ → ℝ} {U V : Set ℂ} (hU : IsOpen U)
    (hV : IsOpen V) {z₀ w₀ : ℂ} (hz₀ : z₀ ∈ U) (hw₀ : w₀ ∈ V)
    (hKc : ContinuousOn Kf (U ×ˢ V))
    (hs₂ : ∀ z ∈ U, ∀ w ∈ V, ContDiffAt ℝ ∞ (fun η => Kf (z, η)) w)
    (hs₁ : ∀ z ∈ U, ∀ w ∈ V, ContDiffAt ℝ ∞ (fun η => Kf (η, w)) z)
    {c₁ c₂ : ℂ → ℂ}
    (hΔ₂ : ∀ z ∈ U, ∀ w ∈ V, localEuclideanLaplacian (fun η => (Kf (z, η) : ℂ)) w = c₂ w)
    (hΔ₁ : ∀ z ∈ U, ∀ w ∈ V, localEuclideanLaplacian (fun η => (Kf (η, w) : ℂ)) z = c₁ z) :
    ContDiffAt ℝ ∞ Kf (z₀, w₀) := by
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by decide
  have hr₂ : ∀ z ∈ U, ∀ z' ∈ U, ∀ y ∈ V,
      Laplacian.laplacian (fun η => Kf (z, η)) y = Laplacian.laplacian (fun η => Kf (z', η)) y := by
    intro z hz z' hz' y hy
    have h1 := arakelovLaplacian_ofReal ((hs₂ z hz y hy).of_le h2le)
    have h2 := arakelovLaplacian_ofReal ((hs₂ z' hz' y hy).of_le h2le)
    rw [hΔ₂ z hz y hy] at h1
    rw [hΔ₂ z' hz' y hy] at h2
    exact_mod_cast h1.symm.trans h2
  have hr₁ : ∀ w ∈ V, ∀ w' ∈ V, ∀ y ∈ U,
      Laplacian.laplacian (fun η => Kf (η, w)) y = Laplacian.laplacian (fun η => Kf (η, w')) y := by
    intro w hw w' hw' y hy
    have h1 := arakelovLaplacian_ofReal ((hs₁ y hy w hw).of_le h2le)
    have h2 := arakelovLaplacian_ofReal ((hs₁ y hy w' hw').of_le h2le)
    rw [hΔ₁ y hy w hw] at h1
    rw [hΔ₁ y hy w' hw'] at h2
    exact_mod_cast h1.symm.trans h2
  let k : ℂ × ℂ → ℝ := fun p => Kf p - Kf (z₀, p.2) - Kf (p.1, w₀)
  have hkw : ∀ z ∈ U, HarmonicOnNhd (fun y => k (z, y)) V := by
    intro z hz y hy
    exact arakelovHarmonicAt_sub_sub hV hy (fun y' hy' => (hs₂ z hz y' hy').of_le h2le)
      (fun y' hy' => (hs₂ z₀ hz₀ y' hy').of_le h2le)
      (fun y' hy' => hr₂ z hz z₀ hz₀ y' hy') (Kf (z, w₀))
  have hkz : ∀ w ∈ V, HarmonicOnNhd (fun y => k (y, w)) U := by
    intro w hw y hy
    have hfun : (fun y => k (y, w)) = fun y => Kf (y, w) - Kf (y, w₀) - Kf (z₀, w) := by
      funext y
      simp only [k]
      ring
    rw [hfun]
    exact arakelovHarmonicAt_sub_sub hU hy (fun y' hy' => (hs₁ y' hy' w hw).of_le h2le)
      (fun y' hy' => (hs₁ y' hy' w₀ hw₀).of_le h2le)
      (fun y' hy' => hr₁ w hw w₀ hw₀ y' hy') (Kf (z₀, w))
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.mp hV w₀ hw₀
  set R := min ε₁ ε₂ / 2 with hRdef
  have hR : 0 < R := by positivity
  have hRU : closedBall z₀ R ⊆ U :=
    (closedBall_subset_ball (by rw [hRdef]; linarith [min_le_left ε₁ ε₂, lt_min hε₁ hε₂])).trans hb₁
  have hRV : closedBall w₀ R ⊆ V :=
    (closedBall_subset_ball (by rw [hRdef]; linarith [min_le_right ε₁ ε₂, lt_min hε₁ hε₂])).trans hb₂
  have hkc : ContinuousOn k (U ×ˢ V) := by
    refine (hKc.sub ?_).sub ?_
    · exact hKc.comp (continuous_const.prodMk continuous_snd).continuousOn
        (fun p hp => ⟨hz₀, hp.2⟩)
    · exact hKc.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.1, hw₀⟩)
  let r : ℂ × ℂ → ℂ × ℂ := fun p => (arakelovBallRetract z₀ R p.1, arakelovBallRetract w₀ R p.2)
  have hr : Continuous r :=
    ((arakelovBallRetract_continuous hR).comp continuous_fst).prodMk
      ((arakelovBallRetract_continuous hR).comp continuous_snd)
  have hrN : ∀ p, r p ∈ U ×ˢ V := fun p =>
    ⟨hRU (arakelovBallRetract_mem hR.le _), hRV (arakelovBallRetract_mem hR.le _)⟩
  let k' : ℂ × ℂ → ℝ := k ∘ r
  have hk'c : Continuous k' := hkc.comp_continuous hr hrN
  have hk'eq : ∀ p ∈ closedBall z₀ R ×ˢ closedBall w₀ R, k' p = k p := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only [k', r, Function.comp_apply, arakelovBallRetract_of_mem hu,
      arakelovBallRetract_of_mem hv]
  have h₁ : ∀ z ∈ ball z₀ R, HarmonicOnNhd (fun w => k' (z, w)) (ball w₀ R) := by
    intro z hz y hy
    have hev : (fun w => k' (z, w)) =ᶠ[𝓝 y] fun w => k (z, w) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw
      exact hk'eq (z, w) ⟨ball_subset_closedBall hz, ball_subset_closedBall hw⟩
    rw [harmonicAt_congr_nhds hev]
    exact hkw z (hRU (ball_subset_closedBall hz)) y (hRV (ball_subset_closedBall hy))
  have h₂ : ∀ w ∈ ball w₀ R, HarmonicOnNhd (fun z => k' (z, w)) (ball z₀ R) := by
    intro w hw y hy
    have hev : (fun z => k' (z, w)) =ᶠ[𝓝 y] fun z => k (z, w) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact hk'eq (z, w) ⟨ball_subset_closedBall hz, ball_subset_closedBall hw⟩
    rw [harmonicAt_congr_nhds hev]
    exact hkz w (hRV (ball_subset_closedBall hw)) y (hRU (ball_subset_closedBall hy))
  have hk'd := arakelovSeparatelyHarmonic_contDiffOn hk'c hR h₁ h₂
  have hmem : ball z₀ (R / 4) ×ˢ ball w₀ (R / 4) ∈ 𝓝 (z₀, w₀) :=
    prod_mem_nhds (ball_mem_nhds _ (by positivity)) (ball_mem_nhds _ (by positivity))
  have hkd : ContDiffAt ℝ ∞ k (z₀, w₀) := by
    refine (hk'd.contDiffAt hmem).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with p hp
    exact (hk'eq p ⟨ball_subset_closedBall (ball_subset_ball (by linarith) hp.1),
      ball_subset_closedBall (ball_subset_ball (by linarith) hp.2)⟩).symm
  have hA : ContDiffAt ℝ ∞ ((fun η => Kf (z₀, η)) ∘ Prod.snd) (z₀, w₀) :=
    ContDiffAt.comp (z₀, w₀) (hs₂ z₀ hz₀ w₀ hw₀) contDiffAt_snd
  have hB : ContDiffAt ℝ ∞ ((fun y => Kf (y, w₀)) ∘ Prod.fst) (z₀, w₀) :=
    ContDiffAt.comp (z₀, w₀) (hs₁ z₀ hz₀ w₀ hw₀) contDiffAt_fst
  have hK : Kf = fun p => k p + Kf (z₀, p.2) + Kf (p.1, w₀) := by
    funext p
    simp only [k]
    ring
  rw [hK]
  exact (hkd.add hA).add hB

/-! ### The Green function in arbitrary frame charts -/

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovOmegaBJPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovOmegaBJPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
local instance arakelovOmegaBJPointT2 :
    T2Space (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPoint_t2Space C.toProjectiveFlatRelativeCurve σ

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Ix" => ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ
  (SheafOfModules.unit C.X.ringCatSheaf)
local notation "Φ" => complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf)

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

local notation "GA" => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P A
  hConnected
local notation "VA" => Measure.real (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve
  σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ

/-- Smoothness of `log G(q, φ_i⁻¹ ·)` off the pole, in an arbitrary frame chart. -/
theorem arakelovGreenLog_index_contDiffAt (i : Ix) (q : Pt) {w : ℂ} (hw : w ∈ (Φ i).target)
    (hne : (Φ i).symm w ≠ q) :
    ContDiffAt ℝ ∞ (fun η => Real.log (GA q ((Φ i).symm η))) w := by
  obtain ⟨t, ht⟩ := complexFibreGlobalCutoffNegLog_exists_smooth_germ C₀ σ hSmooth q ((Φ i).symm w) hne
  let s := t + complexFibreLogRegularPart C₀ σ hSmooth P A hConnected q
  have hs : complexFibreNormalizedLogPotential C₀ σ hSmooth P A hConnected q =ᶠ[𝓝 ((Φ i).symm w)]
      s.val := by
    filter_upwards [ht] with y' hy'
    change complexFibreGlobalCutoffNegLog C₀ σ hSmooth q y' +
      (complexFibreLogRegularPart C₀ σ hSmooth P A hConnected q).val y' =
      t.val y' + (complexFibreLogRegularPart C₀ σ hSmooth P A hConnected q).val y'
    rw [hy']
  have hsc : ContDiffAt ℝ ∞ (fun η => s.val ((Φ i).symm η)) w :=
    complexFibreScalarInChart_contDiffAt C₀ σ hSmooth s.val i.center w s.property hw.1
  have hct : ContinuousAt (Φ i).symm w := (Φ i).continuousAt_symm hw
  have hev : (fun η => Real.log (GA q ((Φ i).symm η))) =ᶠ[𝓝 w]
      fun η => -(s.val ((Φ i).symm η)).re := by
    filter_upwards [hct.eventually_ne hne, hct.eventually hs] with η h1 h2
    rw [complexFibreMultiplicativeGreen_apply_of_ne C₀ σ hSmooth P A hConnected q _ h1,
      Real.log_exp, h2]
  exact (((Complex.reCLM.contDiff.contDiffAt).comp w hsc).neg).congr_of_eventuallyEq hev

/-- The Green equation in an arbitrary frame chart: `Δ_E log G(q, φ_i⁻¹ ·) = -2π A_i / V`. -/
theorem arakelovGreenLog_index_laplacian (i : Ix) (q : Pt) {w₀ : ℂ} (hw₀ : w₀ ∈ (Φ i).target)
    (hne : (Φ i).symm w₀ ≠ q) :
    localEuclideanLaplacian
        (fun w => ((Real.log (GA q ((Φ i).symm w)) : ℝ) : ℂ)) w₀ =
      ((-(2 * Real.pi * A.weight i w₀ / VA) : ℝ) : ℂ) := by
  set y := (Φ i).symm w₀ with hy
  obtain ⟨t, ht⟩ := complexFibreGlobalCutoffNegLog_exists_smooth_germ C₀ σ hSmooth q y hne
  let R := complexFibreLogRegularPart C₀ σ hSmooth P A hConnected q
  let s := t + R
  have hs : complexFibreNormalizedLogPotential C₀ σ hSmooth P A hConnected q =ᶠ[𝓝 y] s.val := by
    filter_upwards [ht] with y' hy'
    change complexFibreGlobalCutoffNegLog C₀ σ hSmooth q y' + R.val y' = t.val y' + R.val y'
    rw [hy']
  have hΔ := complexFibreNormalizedLogPotential_smooth_germ_laplacian C₀ σ hSmooth A P hConnected
    q y hne s hs
  have hc := complexFibreSmoothScalarFaltingsLaplacian_in_chart C₀ σ hSmooth A s i w₀ hw₀
  change (complexFibreSmoothScalarFaltingsLaplacian C₀ σ hSmooth A s).val y = _ at hc
  rw [hΔ] at hc
  set f := complexFibreScalarInChart C₀ σ hSmooth s.val i.center with hf
  have hApos : 0 < A.weight i w₀ := A.positive i _ hw₀
  have hfΔ : localEuclideanLaplacian f w₀ = ((2 * Real.pi * A.weight i w₀ / VA : ℝ) : ℂ) := by
    have hA : (A.weight i w₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hApos.ne'
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (2 * (Real.pi : ℂ) * (A.weight i w₀ : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hπ) hA
    have hc2 : ((VA⁻¹ : ℝ) : ℂ) = (2 * (Real.pi : ℂ) * (A.weight i w₀ : ℂ))⁻¹ *
        localEuclideanLaplacian f w₀ := by
      rw [neg_mul] at hc
      exact neg_injective hc
    have hc' : localEuclideanLaplacian f w₀ =
        (2 * (Real.pi : ℂ) * (A.weight i w₀ : ℂ)) * ((VA⁻¹ : ℝ) : ℂ) := by
      rw [hc2, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    rw [hc']
    push_cast
    ring
  have hfC : ContDiffAt ℝ 2 f w₀ :=
    (complexFibreScalarInChart_contDiffAt C₀ σ hSmooth s.val i.center w₀ s.property hw₀.1).of_le
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hct : ContinuousAt (Φ i).symm w₀ := (Φ i).continuousAt_symm hw₀
  have hne' : ∀ᶠ w in 𝓝 w₀, (Φ i).symm w ≠ q := hct.eventually_ne hne
  have hev : (fun w => ((Real.log (GA q ((Φ i).symm w)) : ℝ) : ℂ)) =ᶠ[𝓝 w₀]
      fun w => (scalarRealProjection.comp (-(ContinuousLinearMap.id ℝ ℂ))) (f w) := by
    filter_upwards [hne', hct.eventually hs] with w h1 h2
    rw [complexFibreMultiplicativeGreen_apply_of_ne C₀ σ hSmooth P A hConnected q _ h1,
      Real.log_exp]
    change _ = scalarRealProjection (-(s.val ((Φ i).symm w)))
    rw [← h2, scalarRealProjection_apply, Complex.neg_re, Complex.ofReal_neg]
  have hL := localEuclideanLaplacian_comp_clm
    (scalarRealProjection.comp (-(ContinuousLinearMap.id ℝ ℂ))) hfC
  simp only [Function.comp_def] at hL
  rw [arakelovLaplacian_congr hev, hL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.id_apply,
    scalarRealProjection_apply, hfΔ, Complex.neg_re, Complex.ofReal_re]

/-- **Joint smoothness of `log G` off the diagonal** in any two frame charts (conditional on the
off-diagonal continuity part of `ArakelovGreenJointRegularity`). -/
theorem arakelovGreenLog_jointContDiffAt
    (hJ1 : ContinuousOn (fun x : Pt × Pt => Real.log (GA x.1 x.2)) {x : Pt × Pt | x.1 ≠ x.2})
    (i k : Ix) {z₀ w₀ : ℂ} (hz₀ : z₀ ∈ (Φ i).target) (hw₀ : w₀ ∈ (Φ k).target)
    (hne : (Φ i).symm z₀ ≠ (Φ k).symm w₀) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => Real.log (GA ((Φ i).symm p.1) ((Φ k).symm p.2))) (z₀, w₀) := by
  let W : Set (ℂ × ℂ) := ((Φ i).target ×ˢ (Φ k).target) ∩
    (fun p : ℂ × ℂ => ((Φ i).symm p.1, (Φ k).symm p.2)) ⁻¹' {x : Pt × Pt | x.1 ≠ x.2}
  have hcW : ContinuousOn (fun p : ℂ × ℂ => ((Φ i).symm p.1, (Φ k).symm p.2))
      ((Φ i).target ×ˢ (Φ k).target) :=
    ((Φ i).continuousOn_symm.comp continuous_fst.continuousOn (fun p hp => hp.1)).prodMk
      ((Φ k).continuousOn_symm.comp continuous_snd.continuousOn (fun p hp => hp.2))
  have hWo : IsOpen W :=
    hcW.isOpen_inter_preimage ((Φ i).open_target.prod (Φ k).open_target) isClosed_diagonal.isOpen_compl
  have hWm : W ∈ 𝓝 (z₀, w₀) := hWo.mem_nhds ⟨⟨hz₀, hw₀⟩, hne⟩
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hWm
  let U := interior u
  let V := interior v
  have hUV : U ×ˢ V ⊆ W := fun p hp => huv ⟨interior_subset hp.1, interior_subset hp.2⟩
  have hzU : z₀ ∈ U := mem_interior_iff_mem_nhds.mpr hu
  have hwV : w₀ ∈ V := mem_interior_iff_mem_nhds.mpr hv
  let L : ℂ × ℂ → ℝ := fun p => Real.log (GA ((Φ i).symm p.1) ((Φ k).symm p.2))
  have hmem : ∀ {z w : ℂ}, z ∈ U → w ∈ V →
      z ∈ (Φ i).target ∧ w ∈ (Φ k).target ∧ (Φ i).symm z ≠ (Φ k).symm w := by
    intro z w hz hw
    have h := hUV (show (z, w) ∈ U ×ˢ V from ⟨hz, hw⟩)
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hLc : ContinuousOn L (U ×ˢ V) :=
    hJ1.comp (hcW.mono fun p hp => (hUV hp).1) (fun p hp => (hUV hp).2)
  have hsym : ∀ {w : ℂ}, (fun η => L (η, w)) = fun η => Real.log (GA ((Φ k).symm w) ((Φ i).symm η)) := by
    intro w
    funext η
    simp only [L]
    rw [complexFibreMultiplicativeGreen_reciprocity]
  refine arakelovTwoSlices_contDiffAt isOpen_interior isOpen_interior hzU hwV hLc
    (c₂ := fun w => ((-(2 * Real.pi * A.weight k w / VA) : ℝ) : ℂ))
    (c₁ := fun z => ((-(2 * Real.pi * A.weight i z / VA) : ℝ) : ℂ)) ?_ ?_ ?_ ?_
  · intro z hz w hw
    obtain ⟨-, hw', hne'⟩ := hmem hz hw
    exact arakelovGreenLog_index_contDiffAt C σ hSmooth P A hConnected k _ hw' (Ne.symm hne')
  · intro z hz w hw
    obtain ⟨hz', -, hne'⟩ := hmem hz hw
    rw [hsym]
    exact arakelovGreenLog_index_contDiffAt C σ hSmooth P A hConnected i _ hz' hne'
  · intro z hz w hw
    obtain ⟨-, hw', hne'⟩ := hmem hz hw
    exact arakelovGreenLog_index_laplacian C σ hSmooth P A hConnected k _ hw' (Ne.symm hne')
  · intro z hz w hw
    obtain ⟨hz', -, hne'⟩ := hmem hz hw
    have h := arakelovGreenLog_index_laplacian C σ hSmooth P A hConnected i ((Φ k).symm w) hz' hne'
    have hfun : (fun η => ((L (η, w) : ℝ) : ℂ)) =
        fun η => ((Real.log (GA ((Φ k).symm w) ((Φ i).symm η)) : ℝ) : ℂ) := by
      funext η
      rw [congrFun (hsym (w := w)) η]
    rw [hfun]
    exact h

end ArithCoh.Faltings.RiemannRochConstruction
