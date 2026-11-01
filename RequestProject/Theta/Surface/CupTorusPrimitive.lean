module

public import RequestProject.Theta.Surface.WedgeIntegral

/-!
# L3′ step 2: potentials modulo `ℤ` and the weighted cup integral

* `ModPotential β`: a function `Φ : M → ℝ` which near every chart point is, up to an
  integer, a local primitive of the closed form `β` (the chain potential of a form with integral
  periods).
* `ModPotential.hasFDerivAt_comp`, `ModPotential.chartSmooth_comp`: for a `1`-periodic smooth
  `u : ℝ → ℝ`, `u ∘ Φ` is a smooth function on `M` with `d(u ∘ Φ) = u'(Φ) · β`.
* `perPrim a`: the periodic primitive `x ↦ ∫₀ˣ (a − 1)` of a `1`-periodic `a` of mass `1`.
* `wedgeW P w α β = Σᵢ ∫ ρᵢ · w · (α ∧ β)ᵢ`: the weighted cup integral.
* **`wedgeW_eq_formWedge`** (no Stokes on `T²` needed): for `1`-periodic smooth `a, b` of
  mass `1`, `∫ a(Φ) b(Ψ) α ∧ β = ∫ α ∧ β`, because
  `(a(Φ) b(Ψ) − 1) α ∧ β = d(A(Φ) b(Ψ)) ∧ β − d(B(Ψ)) ∧ α` with `A, B` the periodic primitives,
  and `formWedge_dForm_eq_zero`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory Metric
open scoped Topology ContDiff Manifold
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-! ### Periodic functions -/

theorem periodic_add_int {u : ℝ → ℝ} (hu : Function.Periodic u 1) (x : ℝ) (n : ℤ) :
    u (x + n) = u x := by
  have := hu.int_mul n x
  simpa using this

theorem periodic_deriv {u : ℝ → ℝ} (hu : Function.Periodic u 1) : Function.Periodic (deriv u) 1 := by
  intro x
  have h : (fun y => u (y + 1)) = u := funext hu
  rw [← deriv_comp_add_const, h]

theorem ChartSmooth.continuous {f : M → ℝ} (hf : ChartSmooth S f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨i, hp⟩ := S.cover p
  have hev : (f ∘ (S.chart i).symm) ∘ (S.chart i) =ᶠ[𝓝 p] f := by
    filter_upwards [(S.chart i).open_source.mem_nhds hp] with q hq
    simp [(S.chart i).left_inv hq]
  refine ContinuousAt.congr ?_ hev
  exact ((hf i).continuousOn.continuousAt ((S.chart i).open_target.mem_nhds
    ((S.chart i).map_source hp))).comp ((S.chart i).continuousAt hp)

theorem ChartSmooth.add {f g : M → ℝ} (hf : ChartSmooth S f) (hg : ChartSmooth S g) :
    ChartSmooth S (fun p => f p + g p) := fun i => (hf i).add (hg i)

/-! ### Potentials modulo `ℤ` -/

/-- A potential of `β` modulo `ℤ`: near every chart point, `Φ` is (pointwise up to integers)
a local primitive of `β`. -/
structure ModPotential (β : SmoothRealForm S) where
  Φ : M → ℝ
  loc : ∀ i, ∀ z ∈ (S.chart i).target, ∃ r > 0, ∃ g : ℂ → ℝ, ball z r ⊆ (S.chart i).target ∧
    (∀ w ∈ ball z r, HasFDerivAt g (β.coeff i w) w) ∧
    ∀ w ∈ ball z r, ∃ n : ℤ, Φ ((S.chart i).symm w) = g w + n

namespace ModPotential

variable {β : SmoothRealForm S}

/-- A local lift is smooth. -/
theorem lift_contDiffOn {i : S.ι} {z : ℂ} {r : ℝ} {g : ℂ → ℝ}
    (hball : ball z r ⊆ (S.chart i).target) (hg : ∀ w ∈ ball z r, HasFDerivAt g (β.coeff i w) w) :
    ContDiffOn ℝ ∞ g (ball z r) := by
  rw [contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨fun w hw => (hg w hw).differentiableAt.differentiableWithinAt, ?_⟩
  exact ((β.smooth i).mono hball).congr fun w hw => (hg w hw).fderiv

theorem comp_eventuallyEq (Φ : ModPotential β) {u : ℝ → ℝ} (hu : Function.Periodic u 1)
    {i : S.ι} {z : ℂ} {r : ℝ} {g : ℂ → ℝ} (hr : 0 < r)
    (hn : ∀ w ∈ ball z r, ∃ n : ℤ, Φ.Φ ((S.chart i).symm w) = g w + n) :
    (u ∘ Φ.Φ) ∘ (S.chart i).symm =ᶠ[𝓝 z] u ∘ g := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
  obtain ⟨n, hn⟩ := hn w hw
  simp only [Function.comp_apply, hn, periodic_add_int hu]

/-- `d(u ∘ Φ) = u'(Φ) · β`. -/
theorem hasFDerivAt_comp (Φ : ModPotential β) {u : ℝ → ℝ} (hu : Function.Periodic u 1)
    (hud : Differentiable ℝ u) {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target) :
    HasFDerivAt ((u ∘ Φ.Φ) ∘ (S.chart i).symm)
      (deriv u (Φ.Φ ((S.chart i).symm z)) • β.coeff i z) z := by
  obtain ⟨r, hr, g, -, hg, hn⟩ := Φ.loc i z hz
  have h1 : HasFDerivAt (u ∘ g) (deriv u (g z) • β.coeff i z) z :=
    (hud (g z)).hasDerivAt.comp_hasFDerivAt z (hg z (mem_ball_self hr))
  obtain ⟨n, hnz⟩ := hn z (mem_ball_self hr)
  have h2 : deriv u (Φ.Φ ((S.chart i).symm z)) = deriv u (g z) := by
    rw [hnz, periodic_add_int (periodic_deriv hu)]
  rw [h2]
  exact h1.congr_of_eventuallyEq (Φ.comp_eventuallyEq hu hr hn)

theorem chartSmooth_comp (Φ : ModPotential β) {u : ℝ → ℝ} (hu : Function.Periodic u 1)
    (hus : ContDiff ℝ ∞ u) : ChartSmooth S (u ∘ Φ.Φ) := by
  intro i z hz
  obtain ⟨r, hr, g, hball, hg, hn⟩ := Φ.loc i z hz
  have hgc : ContDiffAt ℝ ∞ g z :=
    (lift_contDiffOn hball hg).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  exact ((hus.contDiffAt.comp z hgc).congr_of_eventuallyEq
    (Φ.comp_eventuallyEq hu hr hn)).contDiffWithinAt

theorem continuous_comp (Φ : ModPotential β) {u : ℝ → ℝ} (hu : Function.Periodic u 1)
    (hus : ContDiff ℝ ∞ u) : Continuous (u ∘ Φ.Φ) :=
  (Φ.chartSmooth_comp hu hus).continuous

end ModPotential

/-! ### Periodic primitives -/

/-- The primitive `x ↦ ∫₀ˣ (a − 1)`. -/
def perPrim (a : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (a t - 1)

theorem perPrim_hasDerivAt {a : ℝ → ℝ} (ha : Continuous a) (x : ℝ) :
    HasDerivAt (perPrim a) (a x - 1) x :=
  ((ha.sub continuous_const).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem perPrim_periodic {a : ℝ → ℝ} (ha : Continuous a) (hap : Function.Periodic a 1)
    (ha1 : ∫ x in (0 : ℝ)..1, a x = 1) : Function.Periodic (perPrim a) 1 := by
  intro x
  have hc : Continuous fun t => a t - 1 := ha.sub continuous_const
  have hp : Function.Periodic (fun t => a t - 1) 1 := fun t => by simp only [hap t]
  unfold perPrim
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x (x + 1)), hp.intervalIntegral_add_eq x 0, zero_add,
    intervalIntegral.integral_sub (ha.intervalIntegrable 0 1) intervalIntegrable_const, ha1]
  simp

theorem perPrim_contDiff {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (perPrim a) := by
  have hd : deriv (perPrim a) = fun x => a x - 1 :=
    funext fun x => (perPrim_hasDerivAt ha.continuous x).deriv
  rw [contDiff_infty_iff_deriv, hd]
  exact ⟨fun x => (perPrim_hasDerivAt ha.continuous x).differentiableAt,
    ha.sub contDiff_const⟩

/-! ### The weighted cup integral -/

variable (S) in
/-- `∫_M w · α ∧ β` through a chart partition. -/
def wedgeW (P : ChartPartition S) (w : M → ℝ) (α β : SmoothRealForm S) : ℝ :=
  ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target,
    P.toPartitionOfUnity i ((S.chart i).symm z) *
      (w ((S.chart i).symm z) * cw (α.coeff i z) (β.coeff i z))

theorem cw_self (a : ℂ →L[ℝ] ℝ) : cw a a = 0 := by unfold cw; ring

/-- **Step 2**: for `1`-periodic smooth `a, b` of mass `1`, `∫ a(Φ) b(Ψ) α ∧ β = ∫ α ∧ β`. -/
theorem wedgeW_eq_formWedge [CompactSpace M] (P : SmoothChartPartition S)
    {α β : SmoothRealForm S} (hα : α.IsClosedForm) (hβ : β.IsClosedForm)
    (Φ : ModPotential α) (Ψ : ModPotential β) {a b : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hap : Function.Periodic a 1) (ha1 : ∫ x in (0 : ℝ)..1, a x = 1)
    (hb : ContDiff ℝ ∞ b) (hbp : Function.Periodic b 1) (hb1 : ∫ x in (0 : ℝ)..1, b x = 1) :
    wedgeW S P.toChartPartition (fun p => a (Φ.Φ p) * b (Ψ.Φ p)) α β =
      formWedge S P.toChartPartition α β := by
  letI := S.fintype
  set A := perPrim a
  set B := perPrim b
  have hAp : Function.Periodic A 1 := perPrim_periodic ha.continuous hap ha1
  have hBp : Function.Periodic B 1 := perPrim_periodic hb.continuous hbp hb1
  have hAs : ContDiff ℝ ∞ A := perPrim_contDiff ha
  have hBs : ContDiff ℝ ∞ B := perPrim_contDiff hb
  have hAd : ∀ x, deriv A x = a x - 1 := fun x => (perPrim_hasDerivAt ha.continuous x).deriv
  have hBd : ∀ x, deriv B x = b x - 1 := fun x => (perPrim_hasDerivAt hb.continuous x).deriv
  have hdiff : ∀ {u : ℝ → ℝ}, ContDiff ℝ ∞ u → Differentiable ℝ u := fun hu =>
    hu.differentiable (by simp)
  set u₁ : M → ℝ := fun p => (A ∘ Φ.Φ) p * (b ∘ Ψ.Φ) p
  set u₂ : M → ℝ := B ∘ Ψ.Φ
  have hu₁ : ChartSmooth S u₁ := (Φ.chartSmooth_comp hAp hAs).mul (Ψ.chartSmooth_comp hbp hb)
  have hu₂ : ChartSmooth S u₂ := Ψ.chartSmooth_comp hBp hBs
  -- the pointwise identity
  have hpt : ∀ i, ∀ z ∈ (S.chart i).target,
      P.toPartitionOfUnity i ((S.chart i).symm z) *
        ((fun p => a (Φ.Φ p) * b (Ψ.Φ p)) ((S.chart i).symm z) * cw (α.coeff i z) (β.coeff i z)) =
      P.toPartitionOfUnity i ((S.chart i).symm z) * cw (α.coeff i z) (β.coeff i z) +
      P.toPartitionOfUnity i ((S.chart i).symm z) * cw ((dForm u₁ hu₁).coeff i z) (β.coeff i z) -
      P.toPartitionOfUnity i ((S.chart i).symm z) * cw ((dForm u₂ hu₂).coeff i z) (α.coeff i z) := by
    intro i z hz
    have h1 : HasFDerivAt (u₁ ∘ (S.chart i).symm)
        ((A (Φ.Φ ((S.chart i).symm z))) • (deriv b (Ψ.Φ ((S.chart i).symm z)) • β.coeff i z) +
          (b (Ψ.Φ ((S.chart i).symm z))) • (deriv A (Φ.Φ ((S.chart i).symm z)) • α.coeff i z)) z :=
      (Φ.hasFDerivAt_comp hAp (hdiff hAs) hz).mul (Ψ.hasFDerivAt_comp hbp (hdiff hb) hz)
    have h2 := Ψ.hasFDerivAt_comp hBp (hdiff hBs) hz
    rw [dForm_coeff, dForm_coeff, h1.fderiv, h2.fderiv, hAd, hBd, cw_add_left, cw_smul_left,
      cw_smul_left, cw_smul_left, cw_smul_left, cw_self, cw_smul_left, cw_antisymm (β.coeff i z)]
    simp only
    ring
  have hsplit : wedgeW S P.toChartPartition (fun p => a (Φ.Φ p) * b (Ψ.Φ p)) α β =
      formWedge S P.toChartPartition α β + formWedge S P.toChartPartition (dForm u₁ hu₁) β -
        formWedge S P.toChartPartition (dForm u₂ hu₂) α := by
    unfold wedgeW formWedge
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h12 : IntegrableOn (fun z => P.toPartitionOfUnity i ((S.chart i).symm z) *
        cw (α.coeff i z) (β.coeff i z) + P.toPartitionOfUnity i ((S.chart i).symm z) *
        cw ((dForm u₁ hu₁).coeff i z) (β.coeff i z)) (S.chart i).target :=
      (integrableOn_wedge_density _ α β i).add (integrableOn_wedge_density _ (dForm u₁ hu₁) β i)
    rw [setIntegral_congr_fun (S.chart i).open_target.measurableSet (hpt i),
      integral_sub h12 (integrableOn_wedge_density _ (dForm u₂ hu₂) α i),
      integral_add (integrableOn_wedge_density _ α β i)
      (integrableOn_wedge_density _ (dForm u₁ hu₁) β i)]
  rw [hsplit, formWedge_dForm_eq_zero P hu₁ β hβ, formWedge_dForm_eq_zero P hu₂ α hα]
  ring

end ArithCoh.Theta
