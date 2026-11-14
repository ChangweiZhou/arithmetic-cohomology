module

public import RequestProject.Jorgenson.Degeneration.TowerDualOldPotential
public import RequestProject.Jorgenson.Degeneration.TowerDualEndgame
public import RequestProject.Jorgenson.Degeneration.TowerGlueFibre
public import RequestProject.Theta.Support.RiemannBump
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Route D (part (a)): cutting a form with a potential modulo `ℤ` off the two disks

Let `β` be a closed `C^∞` form on a surface with a potential `Φ` modulo `ℤ`, and `R` a marked pair
(charts `e₁, e₂`). On a disk `|z| < 1 + ε` of each marked chart `β = dg` (Poincaré lemma on a
ball), and `Φ − g` is constant modulo `ℤ` there (`modConst_of_primitive`, preconnectedness). With a
cutoff `χ = 1` near the closed unit disk, `φ = −χ (g + c)` (transported to the surface by
`chartPull`) gives (**`exists_disk_cut`**):

* `β + dφ = 0` on the two open unit disks `reg₁ R ∪ reg₂ R`;
* `Φ + φ ∈ ℤ` there.

`addD β φ`: the form `β + dφ`; `modAddD Φ`: its potential `Φ + φ`.
-/

@[expose] public noncomputable section

open Set Complex Filter Metric
open scoped Topology ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDualForms

open ArithCoh.Theta ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.TowerGlue

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-! ### `β + dφ` -/

/-- **The form `β + dφ`.** -/
def addD (β : SmoothRealForm S) (φ : M → ℝ) (hφ : ChartSmooth S φ) : SmoothRealForm S where
  coeff i z := β.coeff i z + (dForm φ hφ).coeff i z
  smooth i := (β.smooth i).add ((dForm φ hφ).smooth i)
  cocycle i j z hz := by
    rw [β.cocycle i j z hz, (dForm φ hφ).cocycle i j z hz, ContinuousLinearMap.add_comp]

theorem addD_coeff (β : SmoothRealForm S) (φ : M → ℝ) (hφ : ChartSmooth S φ) (i : S.ι) (z : ℂ) :
    (addD β φ hφ).coeff i z = β.coeff i z + fderiv ℝ (φ ∘ (S.chart i).symm) z := rfl

theorem addD_isClosedForm {β : SmoothRealForm S} (hβ : β.IsClosedForm) {φ : M → ℝ}
    (hφ : ChartSmooth S φ) : (addD β φ hφ).IsClosedForm := by
  intro i z hz v w
  have hO := (S.chart i).open_target.mem_nhds hz
  have h1 : DifferentiableAt ℝ (β.coeff i) z :=
    ((β.smooth i).contDiffAt hO).differentiableAt (by simp)
  have hφz : ContDiffAt ℝ ∞ (φ ∘ (S.chart i).symm) z := (hφ i).contDiffAt hO
  have h2 : DifferentiableAt ℝ (fun z => fderiv ℝ (φ ∘ (S.chart i).symm) z) z :=
    (hφz.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  change fderiv ℝ (fun z => β.coeff i z + fderiv ℝ (φ ∘ (S.chart i).symm) z) z v w =
    fderiv ℝ (fun z => β.coeff i z + fderiv ℝ (φ ∘ (S.chart i).symm) z) z w v
  have h3 : HasFDerivAt (fun z => β.coeff i z + fderiv ℝ (φ ∘ (S.chart i).symm) z)
      (fderiv ℝ (β.coeff i) z + fderiv ℝ (fun z => fderiv ℝ (φ ∘ (S.chart i).symm) z) z) z :=
    h1.hasFDerivAt.add h2.hasFDerivAt
  rw [h3.fderiv]
  simp only [ContinuousLinearMap.add_apply]
  rw [hβ i z hz v w, hφz.isSymmSndFDerivAt (by simp; exact ENat.LEInfty.out) v w]

theorem chainPeriod_addD (β : SmoothRealForm S) {φ : M → ℝ} (hφ : ChartSmooth S φ)
    (δ : ChartLoop S) : (addD β φ hφ).chainPeriod δ.chain = β.chainPeriod δ.chain := by
  have h0 := ArithCoh.Jorgenson.Degeneration.TowerDual.chainPeriod_eq_zero_of_primitive (dForm φ hφ) φ (fun i z hz =>
    ((hφ i).differentiableOn (by simp) z hz |>.differentiableAt
      ((S.chart i).open_target.mem_nhds hz)).hasFDerivAt) δ
  have hsplit : (addD β φ hφ).chainPeriod δ.chain =
      β.chainPeriod δ.chain + (dForm φ hφ).chainPeriod δ.chain := by
    unfold SmoothRealForm.chainPeriod
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ∀ (α : SmoothRealForm S), IntervalIntegrable
        (fun t => α.coeff (δ.chain.index k) (δ.chain.curve k t) (deriv (δ.chain.curve k) t))
        MeasureTheory.volume 0 1 := fun α =>
      ContinuousOn.intervalIntegrable ((((α.smooth _).continuousOn).comp
        (δ.chain.smooth k).continuous.continuousOn (δ.chain.mem k)).clm_apply
        ((δ.chain.smooth k).continuous_deriv le_rfl).continuousOn)
    rw [← intervalIntegral.integral_add (hc β) (hc (dForm φ hφ))]
    rfl
  rw [hsplit, h0, add_zero]

/-- **The potential of `β + dφ`.** -/
def modAddD {β : SmoothRealForm S} (Φ : ModPotential β) {φ : M → ℝ}
    (hφ : ChartSmooth S φ) : ModPotential (TowerDualForms.addD β φ hφ) where
  Φ p := Φ.Φ p + φ p
  loc i z hz := by
    obtain ⟨r, hr, g, hball, hg, hn⟩ := Φ.loc i z hz
    refine ⟨r, hr, fun w => g w + (φ ∘ (S.chart i).symm) w, hball, fun w hw => ?_,
      fun w hw => ?_⟩
    · have hd : DifferentiableAt ℝ (φ ∘ (S.chart i).symm) w :=
        ((hφ i).differentiableOn (by simp) w (hball hw)).differentiableAt
          ((S.chart i).open_target.mem_nhds (hball hw))
      exact (hg w hw).add hd.hasFDerivAt
    · obtain ⟨n, hn⟩ := hn w hw
      exact ⟨n, by simp only [Function.comp_apply, hn]; ring⟩

/-! ### One marked chart -/

section Chart

variable [T2Space M] (k : S.ι) (hdisk : closedBall (0 : ℂ) 1 ⊆ (S.chart k).target)
include hdisk

theorem exists_ball_subset_target : ∃ ε > 0, ball (0 : ℂ) (1 + ε) ⊆ (S.chart k).target := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (S.chart k).open_target hdisk
  refine ⟨δ, hδ, ?_⟩
  rw [thickening_closedBall hδ zero_le_one, add_comm] at hsub
  exact hsub

omit hdisk in
/-- **`Φ − g` is constant modulo `ℤ`** on a preconnected open set where `g` is a primitive. -/
theorem modConst_of_primitive {β : SmoothRealForm S} (Φ : ModPotential β) {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUt : U ⊆ (S.chart k).target) {g : ℂ → ℝ}
    (hg : ∀ z ∈ U, HasFDerivAt g (β.coeff k z) z) {z₀ z : ℂ} (hz₀ : z₀ ∈ U) (hz : z ∈ U) :
    ∃ n : ℤ, Φ.Φ ((S.chart k).symm z) - g z = Φ.Φ ((S.chart k).symm z₀) - g z₀ + n := by
  set F : ℂ → ℝ := fun w => Φ.Φ ((S.chart k).symm w) - g w
  refine hUc.induction₂ (fun x y => ∃ n : ℤ, F y = F x + n) (fun x hx => ?_)
    (fun x y w _ _ _ ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ => ⟨n₁ + n₂, by rw [h₂, h₁]; push_cast; ring⟩)
    (fun x y _ _ ⟨n, h⟩ => ⟨-n, by rw [h]; push_cast; ring⟩) hz₀ hz
  obtain ⟨r, hr, g', hball, hg', hn⟩ := Φ.loc k x (hUt hx)
  obtain ⟨r', hr', hr'U⟩ := Metric.isOpen_iff.mp hUo x hx
  set ρ := min r r'
  have hρ : 0 < ρ := lt_min hr hr'
  have hV : ball x ρ ⊆ ball x r ∩ U := fun w hw =>
    ⟨ball_subset_ball (min_le_left _ _) hw, hr'U (ball_subset_ball (min_le_right _ _) hw)⟩
  have hconst : ∀ w ∈ ball x ρ, g' w - g w = g' x - g x := by
    intro w hw
    have hd : ∀ y ∈ ball x ρ, HasFDerivAt (fun y => g' y - g y) 0 y := fun y hy => by
      have := (hg' y (hV hy).1).sub (hg y (hV hy).2)
      rwa [sub_self] at this
    refine ((convex_ball x ρ).is_const_of_fderivWithin_eq_zero
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => ?_) hw (mem_ball_self hρ))
    rw [fderivWithin_of_isOpen isOpen_ball hy]
    exact (hd y hy).fderiv
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x hρ)] with w hw
  obtain ⟨n₁, h₁⟩ := hn x (mem_ball_self hr)
  obtain ⟨n₂, h₂⟩ := hn w (hV hw).1
  refine ⟨n₂ - n₁, ?_⟩
  have hc := hconst w hw
  simp only [F, h₁, h₂]
  push_cast
  linarith

/-- **The cut on one marked chart.** -/
theorem exists_chart_cut {β : SmoothRealForm S} (hβ : β.IsClosedForm) (Φ : ModPotential β) :
    ∃ φ : M → ℝ, ChartSmooth S φ ∧ (∀ p, p ∉ (S.chart k).source → φ p = 0) ∧
      (∀ i, ∀ w ∈ (S.chart i).target, (S.chart i).symm w ∈ (S.chart k).source →
        ‖S.chart k ((S.chart i).symm w)‖ < 1 →
        β.coeff i w + fderiv ℝ (φ ∘ (S.chart i).symm) w = 0) ∧
      ∀ p ∈ (S.chart k).source, ‖S.chart k p‖ < 1 → ∃ n : ℤ, Φ.Φ p + φ p = n := by
  obtain ⟨ε, hε, hU⟩ := exists_ball_subset_target k hdisk
  set U := ball (0 : ℂ) (1 + ε)
  -- the primitive on the disk
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℝ, ∀ z ∈ U, HasFDerivAt g (β.coeff k z) z :=
    (convex_ball (0 : ℂ) (1 + ε)).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
      (((β.smooth k).mono hU).differentiableOn (by simp))
      (fun a ha x y => hβ k a (hU ha) x y)
  have hgs : ContDiffOn ℝ ∞ g U := by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun z hz => (hg z hz).differentiableAt.differentiableWithinAt,
      ((β.smooth k).mono hU).congr fun z hz => (hg z hz).fderiv⟩
  have h0U : (0 : ℂ) ∈ U := mem_ball_self (by linarith)
  set c := Φ.Φ ((S.chart k).symm 0) - g 0
  -- the cutoff
  let χ : ContDiffBump (0 : ℂ) := ⟨1 + ε / 4, 1 + ε / 2, by linarith, by linarith⟩
  set h : ℂ → ℝ := fun z => -(χ z * (g z + c))
  set K := closedBall (0 : ℂ) (1 + ε / 2)
  have hχ0 : ∀ z, 1 + ε / 2 < ‖z‖ → χ z = 0 := fun z hz =>
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)
  have hhK : ∀ z ∉ K, h z = 0 := fun z hz => by
    simp only [h, hχ0 z (by simpa [K, mem_closedBall, dist_zero_right] using hz), zero_mul,
      neg_zero]
  have hKU : K ⊆ U := closedBall_subset_ball (by linarith)
  have hh : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : ‖z‖ < 1 + ε
    · have hzU : z ∈ U := by simpa [U, mem_ball, dist_zero_right] using hz
      exact ((χ.contDiffAt).mul ((hgs.contDiffAt (isOpen_ball.mem_nhds hzU)).add
        contDiffAt_const)).neg
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show 1 + ε / 2 < ‖z‖ by push_neg at hz; linarith)] with w hw
      simp only [h, hχ0 w hw, zero_mul, neg_zero]
  have hKt : K ⊆ (S.chart k).target := hKU.trans hU
  refine ⟨chartPull k h, chartSmooth_chartPull hh (isCompact_closedBall _ _) hKt hhK, ?_, ?_, ?_⟩
  · intro p hp
    simp [chartPull, hp]
  · intro i w hw hs hn
    set T := transition S.chart i k
    have hwT : w ∈ T.source := ⟨hw, hs⟩
    have hTc : ContinuousAt T w :=
      ((((groupoid_contDiff (S.holo i k)).restrict_scalars ℝ).contDiffAt
        (T.open_source.mem_nhds hwT)).continuousAt)
    have hTw : T w = S.chart k ((S.chart i).symm w) := rfl
    have hTwU : T w ∈ U := by
      rw [mem_ball, dist_zero_right, hTw]; linarith
    have hev : (chartPull k h) ∘ (S.chart i).symm =ᶠ[𝓝 w] fun w' => -(g (T w') + c) := by
      have h1 : ∀ᶠ w' in 𝓝 w, ‖T w'‖ < 1 + ε / 4 :=
        hTc.eventually (isOpen_lt continuous_norm continuous_const |>.mem_nhds
          (show ‖T w‖ < 1 + ε / 4 by rw [hTw]; linarith))
      filter_upwards [T.open_source.mem_nhds hwT, h1] with w' hw' h1'
      have hs' : (S.chart i).symm w' ∈ (S.chart k).source := hw'.2
      simp only [Function.comp_apply, chartPull, hs', if_true, h]
      rw [χ.one_of_mem_closedBall (by
        rw [mem_closedBall, dist_zero_right]; exact h1'.le), one_mul]
      rfl
    have hTd := transition_hasDerivAt S.chart S.holo i k hwT
    have hgT : HasFDerivAt (fun w' => -(g (T w') + c))
        (-((β.coeff k (T w)).comp ((deriv T w) • (1 : ℂ →L[ℝ] ℂ)))) w := by
      have := ((hg (T w) hTwU).comp w ((hTd.hasFDerivAt.restrictScalars ℝ))).add_const c
      convert this.neg using 3
      ext
      simp [mul_comm, T]
    rw [hev.fderiv_eq, hgT.fderiv, ← β.cocycle i k w hwT]
    simp
  · intro p hp hn
    have hpU : S.chart k p ∈ U := by rw [mem_ball, dist_zero_right]; linarith
    obtain ⟨n, hn'⟩ := modConst_of_primitive k Φ isOpen_ball (convex_ball _ _).isPreconnected
      hU hg h0U hpU
    refine ⟨n, ?_⟩
    have hsymm : (S.chart k).symm (S.chart k p) = p := (S.chart k).left_inv hp
    rw [hsymm] at hn'
    simp only [chartPull, hp, if_true, h]
    rw [χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]; show _ ≤ 1 + ε / 4; linarith), one_mul]
    simp only [c] at hn' ⊢
    linarith

end Chart

/-! ### Both marked charts -/

section Pair

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  {S : FiniteHolAtlas X} {R : BaseCharts X} {e₁ e₂ : S.ι}

/-- **The cut off the two unit disks.** -/
theorem exists_disk_cut (he₁ : S.chart e₁ = R.first) (he₂ : S.chart e₂ = R.second)
    {β : SmoothRealForm S} (hβ : β.IsClosedForm) (Φ : ModPotential β) :
    ∃ φ : X → ℝ, ∃ hφ : ChartSmooth S φ,
      (∀ i, ∀ w ∈ (S.chart i).target, (S.chart i).symm w ∈ reg₁ R ∪ reg₂ R →
        (addD β φ hφ).coeff i w = 0) ∧
      ∀ p ∈ reg₁ R ∪ reg₂ R, ∃ n : ℤ, (modAddD Φ hφ).Φ p = n := by
  obtain ⟨φ₁, hφ₁, h₁0, h₁d, h₁n⟩ := exists_chart_cut e₁ (he₁ ▸ R.first_disk) hβ Φ
  obtain ⟨φ₂, hφ₂, h₂0, h₂d, h₂n⟩ := exists_chart_cut e₂ (he₂ ▸ R.second_disk) hβ Φ
  rw [he₁] at h₁0 h₁d h₁n
  rw [he₂] at h₂0 h₂d h₂n
  have hφ := hφ₁.add hφ₂
  refine ⟨fun p => φ₁ p + φ₂ p, hφ, ?_, ?_⟩
  · intro i w hw hx
    have hO := (S.chart i).open_target.mem_nhds hw
    have hd₁ : DifferentiableAt ℝ (φ₁ ∘ (S.chart i).symm) w :=
      ((hφ₁ i).contDiffAt hO).differentiableAt (by simp)
    have hd₂ : DifferentiableAt ℝ (φ₂ ∘ (S.chart i).symm) w :=
      ((hφ₂ i).contDiffAt hO).differentiableAt (by simp)
    rw [addD_coeff]
    have hsum : fderiv ℝ ((fun p => φ₁ p + φ₂ p) ∘ (S.chart i).symm) w =
        fderiv ℝ (φ₁ ∘ (S.chart i).symm) w + fderiv ℝ (φ₂ ∘ (S.chart i).symm) w :=
      fderiv_add hd₁ hd₂
    rw [hsum]
    have hz : ∀ (φ' : X → ℝ) (e e' : OpenPartialHomeomorph X ℂ), (∀ p, p ∉ e.source → φ' p = 0) →
        Disjoint e'.source e.source → (S.chart i).symm w ∈ e'.source →
        fderiv ℝ (φ' ∘ (S.chart i).symm) w = 0 := by
      intro φ' e e' h0 hdis hm
      have hev : φ' ∘ (S.chart i).symm =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
        filter_upwards [((S.chart i).isOpen_inter_preimage_symm e'.open_source).mem_nhds
          ⟨hw, hm⟩] with w' hw'
        exact h0 _ (disjoint_left.mp hdis hw'.2)
      rw [hev.fderiv_eq]
      simp
    rcases hx with hx | hx
    · have hn : ‖R.first ((S.chart i).symm w)‖ < 1 := by simpa [mem_ball_zero_iff] using hx.2
      rw [hz φ₂ R.second R.first h₂0 R.disjoint hx.1, add_zero]
      exact h₁d i w hw hx.1 hn
    · have hn : ‖R.second ((S.chart i).symm w)‖ < 1 := by simpa [mem_ball_zero_iff] using hx.2
      rw [hz φ₁ R.first R.second h₁0 R.disjoint.symm hx.1, zero_add]
      exact h₂d i w hw hx.1 hn
  · intro p hp
    change ∃ n : ℤ, Φ.Φ p + (φ₁ p + φ₂ p) = n
    rcases hp with hp | hp
    · have hn : ‖R.first p‖ < 1 := by simpa [mem_ball_zero_iff] using hp.2
      rw [h₂0 p (disjoint_left.mp R.disjoint hp.1), add_zero]
      exact h₁n p hp.1 hn
    · have hn : ‖R.second p‖ < 1 := by simpa [mem_ball_zero_iff] using hp.2
      rw [h₁0 p (disjoint_left.mp R.disjoint.symm hp.1), zero_add]
      exact h₂n p hp.1 hn

end Pair

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
