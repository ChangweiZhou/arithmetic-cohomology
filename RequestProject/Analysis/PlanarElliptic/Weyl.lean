module

public import RequestProject.Analysis.PlanarElliptic.ConvolutionLaplacian
public import RequestProject.Analysis.PlanarElliptic.RadialMeanValue
public import RequestProject.Theta.Analytic.WeylLemma

/-!
# Weyl's lemma in the plane

`weylLemmaPlane : ArithCoh.Theta.WeylLemmaPlane`. A locally integrable, weakly harmonic
`u : ℂ → ℝ` on an open set `U` agrees almost everywhere on `U` with a function harmonic on `U`.

Proof (classical, by mollification with the radial mollifier `ρ_ε`):
1. on a disc `B = ball a R` with `closedBall a R ⊆ U`, put `ũ = 1_B u` (integrable) and
   `h_ε = ũ ⋆ ρ_ε`; it is smooth, and `Δ h_ε = ũ ⋆ Δρ_ε = 0` on `ball a (R - ε)` by weak
   harmonicity (`laplacian_convolution_eq_zero_of_weak`);
2. by the mean value property `h_ε ⋆ ρ_δ = h_ε` near `a`
   (`convolution_mollifier_eq_of_harmonic`), and by associativity/commutativity
   `h_ε ⋆ ρ_δ = ũ ⋆ (ρ_ε ⋆ ρ_δ) = h_δ ⋆ ρ_ε`; hence `h_ε = h_δ` on `ball a (R / 2)`;
3. `h_δ → ũ` a.e. (`ae_tendsto_convolution_mollifier`), so `u = h_{R/8}` a.e. on `ball a (R/2)`;
4. the local harmonic representatives agree on overlaps (continuous and a.e. equal), so they glue.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Real ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff Convolution

namespace ArithCoh.PlanarElliptic

theorem lsmul_flip_eq : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
  ext
  simp

/-- Convolution of real functions is commutative. -/
theorem convolution_comm_real (g k : ℂ → ℝ) :
    g ⋆[lsmul ℝ ℝ, volume] k = k ⋆[lsmul ℝ ℝ, volume] g := by
  rw [← convolution_flip, lsmul_flip_eq]

/-- Associativity `(f ⋆ g) ⋆ k = f ⋆ (g ⋆ k)` for `f` locally integrable and `g, k` continuous with
compact support. -/
theorem convolution_assoc_real {f g k : ℂ → ℝ} (hf : LocallyIntegrable f)
    (hcg : HasCompactSupport g) (hg : Continuous g) (hck : HasCompactSupport k)
    (hk : Continuous k) (x₀ : ℂ) :
    ((f ⋆[lsmul ℝ ℝ, volume] g) ⋆[lsmul ℝ ℝ, volume] k) x₀ =
      (f ⋆[lsmul ℝ ℝ, volume] (g ⋆[lsmul ℝ ℝ, volume] k)) x₀ := by
  have hgk_cs : HasCompactSupport
      ((fun x => ‖g x‖) ⋆[mul ℝ ℝ, volume] fun x => ‖k x‖) :=
    hcg.norm.convolution (mul ℝ ℝ) hck.norm
  have hgk_c : Continuous ((fun x => ‖g x‖) ⋆[mul ℝ ℝ, volume] fun x => ‖k x‖) :=
    hck.norm.continuous_convolution_right (mul ℝ ℝ) hg.norm.locallyIntegrable hk.norm
  refine convolution_assoc (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ)
    (fun a b c => by simp [mul_assoc]) hf.aestronglyMeasurable hg.aestronglyMeasurable
    hk.aestronglyMeasurable
    (Eventually.of_forall (hcg.convolutionExists_right (lsmul ℝ ℝ) hf hg))
    (Eventually.of_forall (hck.norm.convolutionExists_right (mul ℝ ℝ)
      hg.norm.locallyIntegrable hk.norm))
    (hgk_cs.convolutionExists_right (mul ℝ ℝ) (locallyIntegrableOn_univ.mp (locallyIntegrableOn_univ.mpr hf).norm) hgk_c x₀)

theorem tsupport_mollifier_reflect_subset {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    tsupport (fun t => mollifier ε (w - t)) ⊆ closedBall w ε := by
  apply closure_minimal _ isClosed_closedBall
  intro t ht
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  by_contra h
  exact ht (mollifier_eq_zero hε (not_le.mp h).le)

section Local

variable {u : ℂ → ℝ} {U : Set ℂ}

/-- **Local Weyl lemma.** On a disc whose closure lies in `U`, a weakly harmonic locally integrable
function agrees a.e. on the half disc with a continuous function harmonic there. -/
theorem exists_harmonic_ae_eq_ball
    (hW : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, u z * Laplacian.laplacian φ z = 0)
    (hloc : LocallyIntegrableOn u U) {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hBall : closedBall a R ⊆ U) :
    ∃ H : ℂ → ℝ, Continuous H ∧ HarmonicOnNhd H (ball a (R / 2)) ∧
      ∀ᵐ z ∂volume, z ∈ ball a (R / 2) → u z = H z := by
  set B := ball a R with hBdef
  have hint : Integrable (B.indicator u) := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (hloc.integrableOn_compact_subset hBall (isCompact_closedBall a R)).mono_set
      ball_subset_closedBall
  have hli : LocallyIntegrable (B.indicator u) := hint.locallyIntegrable
  set h : ℝ → ℂ → ℝ := fun ε => B.indicator u ⋆[lsmul ℝ ℝ, volume] mollifier ε with hhdef
  have hsmooth : ∀ ε, 0 < ε → ContDiff ℝ ∞ (h ε) := fun ε hε =>
    contDiff_convolution hli (hasCompactSupport_mollifier hε) mollifier_contDiff
  have hharm : ∀ ε, 0 < ε → HarmonicOnNhd (h ε) (ball a (R - ε)) := by
    intro ε hε y hy
    refine ⟨(hsmooth ε hε).contDiffAt.of_le two_le_infty, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hy] with w hw
    refine laplacian_convolution_eq_zero_of_weak hW (ball_subset_closedBall.trans hBall) hli
      (hasCompactSupport_mollifier hε) mollifier_contDiff
      ((tsupport_mollifier_reflect_subset hε w).trans (closedBall_subset_ball' ?_))
    rw [mem_ball] at hw
    linarith
  have hmvp : ∀ ε δ, 0 < ε → 0 < δ → ∀ x, dist x a < R - ε - δ →
      (h ε ⋆[lsmul ℝ ℝ, volume] mollifier δ) x = h ε x := by
    intro ε δ hε hδ x hx
    exact convolution_mollifier_eq_of_harmonic (hsmooth ε hε).continuous hδ
      ((hharm ε hε).mono (closedBall_subset_ball' (by linarith)))
  have hsymm : ∀ ε δ, 0 < ε → 0 < δ → ∀ x,
      (h ε ⋆[lsmul ℝ ℝ, volume] mollifier δ) x = (h δ ⋆[lsmul ℝ ℝ, volume] mollifier ε) x := by
    intro ε δ hε hδ x
    simp only [hhdef]
    rw [convolution_assoc_real hli (hasCompactSupport_mollifier hε) mollifier_continuous
        (hasCompactSupport_mollifier hδ) mollifier_continuous,
      convolution_assoc_real hli (hasCompactSupport_mollifier hδ) mollifier_continuous
        (hasCompactSupport_mollifier hε) mollifier_continuous,
      convolution_comm_real (mollifier ε) (mollifier δ)]
  have hconst : ∀ ε, 0 < ε → ε ≤ R / 8 → ∀ x ∈ ball a (R / 2), h ε x = h (R / 8) x := by
    intro ε hε hεR x hx
    rw [mem_ball] at hx
    rw [← hmvp ε (R / 8) hε (by positivity) x (by linarith), hsymm ε (R / 8) hε (by positivity),
      hmvp (R / 8) ε (by positivity) hε x (by linarith)]
  refine ⟨h (R / 8), (hsmooth (R / 8) (by positivity)).continuous,
    (hharm (R / 8) (by positivity)).mono (ball_subset_ball (by linarith)), ?_⟩
  filter_upwards [ae_tendsto_convolution_mollifier hli] with z hz hzB
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), h ε z = h (R / 8) z := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R / 8 by positivity)] with ε hε
    exact hconst ε hε.1 hε.2.le z hzB
  have hlim := tendsto_nhds_unique hz (tendsto_const_nhds.congr' (EventuallyEq.symm hev))
  have hzB' : z ∈ B := ball_subset_ball (by linarith) hzB
  rw [indicator_of_mem hzB'] at hlim
  exact hlim

end Local

/-- **Weyl's lemma in the plane**, with the hypotheses written out. -/
theorem weylLemmaPlane_unfolded :
    ∀ (U : Set ℂ), IsOpen U → ∀ u : ℂ → ℝ, LocallyIntegrableOn u U →
      (∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        ∫ z, u z * Laplacian.laplacian φ z = 0) →
      ∃ v : ℂ → ℝ, HarmonicOnNhd v U ∧ ∀ᵐ z ∂(volume.restrict U), u z = v z := by
  intro U hU u hloc hW
  have key : ∀ z ∈ U, ∃ r > 0, ball z r ⊆ U ∧ ∃ H : ℂ → ℝ, Continuous H ∧
      HarmonicOnNhd H (ball z r) ∧ ∀ᵐ w ∂volume, w ∈ ball z r → u w = H w := by
    intro z hz
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU z hz
    have hcl : closedBall z (R / 2) ⊆ U :=
      (closedBall_subset_ball (by linarith)).trans hRU
    obtain ⟨H, hHc, hHh, hHae⟩ := exists_harmonic_ae_eq_ball hW hloc (by positivity) hcl
    exact ⟨R / 2 / 2, by positivity,
      (ball_subset_ball (by linarith)).trans ((ball_subset_closedBall).trans hcl),
      H, hHc, hHh, hHae⟩
  choose! r hr hrU H hHc hHh hHae using key
  have hagree : ∀ z ∈ U, ∀ w ∈ U, EqOn (H z) (H w) (ball z (r z) ∩ ball w (r w)) := by
    intro z hz w hw
    have hopen : IsOpen (ball z (r z) ∩ ball w (r w)) := isOpen_ball.inter isOpen_ball
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hopen (hHc z hz).continuousOn (hHc w hw).continuousOn
    rw [EventuallyEq, ae_restrict_iff' hopen.measurableSet]
    filter_upwards [hHae z hz, hHae w hw] with y h1 h2 hy
    rw [← h1 hy.1, h2 hy.2]
  set v : ℂ → ℝ := fun z => H z z with hvdef
  have hvloc : ∀ z ∈ U, EqOn v (H z) (ball z (r z)) := by
    intro z hz w hw
    have hwU : w ∈ U := hrU z hz hw
    exact hagree w hwU z hz ⟨mem_ball_self (hr w hwU), hw⟩
  refine ⟨v, ?_, ?_⟩
  · intro z hz
    have hev : v =ᶠ[𝓝 z] H z := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (hr z hz))] with w hw
      exact hvloc z hz hw
    exact (harmonicAt_congr_nhds hev).mpr (hHh z hz z (mem_ball_self (hr z hz)))
  · rw [ae_restrict_iff' hU.measurableSet, ae_iff]
    apply measure_null_of_locally_null
    intro x hx
    simp only [mem_setOf_eq, Classical.not_imp] at hx
    refine ⟨_ ∩ ball x (r x), inter_mem_nhdsWithin _
      (isOpen_ball.mem_nhds (mem_ball_self (hr x hx.1))), ?_⟩
    refine measure_mono_null ?_ (ae_iff.mp (hHae x hx.1))
    rintro w ⟨hws, hwb⟩
    simp only [mem_setOf_eq, Classical.not_imp] at hws ⊢
    refine ⟨hwb, ?_⟩
    rw [← hvloc x hx.1 hwb]
    exact hws.2

/-- **Weyl's lemma in the plane**: discharges `ArithCoh.Theta.WeylLemmaPlane`. -/
theorem weylLemmaPlane : ArithCoh.Theta.WeylLemmaPlane :=
  weylLemmaPlane_unfolded

end ArithCoh.PlanarElliptic
