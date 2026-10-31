module

public import RequestProject.Faltings.Elliptic.TorusGreenNormalization
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Uniqueness of the torus Green function (row E03, torus form; milestone M20b)

Faltings p. 417 (the Green function of `X = C/⟨1, τ⟩` is determined up to an additive constant
by its curvature and its logarithmic singularity): if `h : ℂ → ℝ` is `⟨1, τ⟩`-periodic, `C²` with
`Δh = -2π/b` off the lattice (the curvature of `g_τ`), and `h(z) = log|z| + k(z)` near `0` with `k`
of class `C²` at `0`, then `h = g_τ + c` off the lattice (`faltingsEllipticTorusGreen_unique`).
`g_τ` itself has these properties (`faltingsEllipticTorusGreen_contDiffAt`,
`faltingsEllipticTorusGreen_laplacian`, `faltingsEllipticTorusGreen_eq_log_add_reg`).

Proof: `U = h - g_τ` extends across the lattice to a harmonic function on `ℂ` (the Laplacian of
the `C²` regular part vanishes on a punctured neighbourhood, hence at the centre by continuity).
Its complex partial `∂U/∂x - i ∂U/∂y` is entire and doubly periodic, hence bounded, hence
constant (Liouville); so `U` is affine, and periodicity forces the linear part to vanish
(`faltingsElliptic_harmonic_periodic_eq_const`).

With the normalization `∫ h dμ = 0` the constant is `0` (`faltingsEllipticTorusGreen_eq_of_isGreen`):
`g_τ` is *the* normalized Green function of `C/⟨1, τ⟩`.
-/

@[expose] public noncomputable section

open Complex Filter Topology InnerProductSpace Laplacian MeasureTheory
open scoped Real

namespace ArithCoh.Faltings.Elliptic

/-! ### Doubly periodic harmonic functions are constant -/

theorem faltingsElliptic_periodic_lattice {α : Type*} {f : ℂ → α} {τ : ℂ}
    (h1 : Function.Periodic f 1) (h2 : Function.Periodic f τ) (z : ℂ) (j k : ℤ) :
    f (z + (j + k * τ)) = f z := by
  have := ((h1.int_mul j).add_period (h2.int_mul k)) z
  simpa using this

/-- Every `z` is `w + (j + kτ)` with `w` in the closed fundamental parallelogram. -/
theorem faltingsElliptic_exists_fundamental {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    ∃ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 ∧ t ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ j k : ℤ,
      z = ((s : ℂ) + t * τ) + (j + k * τ) := by
  set s₀ := z.re - z.im * τ.re / τ.im
  set t₀ := z.im / τ.im
  refine ⟨Int.fract s₀, Int.fract t₀, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⌊s₀⌋, ⌊t₀⌋, ?_⟩
  have hz : z = (s₀ : ℂ) + t₀ * τ := by
    apply Complex.ext <;> simp [s₀, t₀] <;> field_simp <;> ring
  rw [hz, show (s₀ : ℂ) = (Int.fract s₀ : ℝ) + (⌊s₀⌋ : ℤ) by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor],
    show (t₀ : ℂ) = (Int.fract t₀ : ℝ) + (⌊t₀⌋ : ℤ) by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, Int.fract_add_floor]]
  ring

theorem faltingsElliptic_clm_ext_one_I {L M : ℂ →L[ℝ] ℝ} (h1 : L 1 = M 1) (hI : L I = M I) :
    L = M := by
  ext v
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by
    apply Complex.ext <;> simp
  rw [hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, hI]

/-- **A doubly periodic harmonic function on `ℂ` is constant.** -/
theorem faltingsElliptic_harmonic_periodic_eq_const {τ : ℂ} (hτ : 0 < τ.im) {u : ℂ → ℝ}
    (hu : ∀ z, HarmonicAt u z) (h1 : Function.Periodic u 1) (h2 : Function.Periodic u τ)
    (z : ℂ) : u z = u 0 := by
  set F : ℂ → ℂ := fun z => (fderiv ℝ u z 1 : ℂ) - I * fderiv ℝ u z I with hF
  have hFd : Differentiable ℂ F := fun z => HarmonicAt.differentiableAt_complex_partial (hu z)
  have hdper : ∀ c : ℂ, Function.Periodic u c → Function.Periodic (fderiv ℝ u) c := by
    intro c hc w
    have : (fun x => u (x + c)) = u := funext hc
    rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := u) c, this]
  have hF1 : Function.Periodic F 1 := fun w => by simp only [hF, hdper 1 h1 w]
  have hFτ : Function.Periodic F τ := fun w => by simp only [hF, hdper τ h2 w]
  -- boundedness
  set K : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * τ) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hFd.continuous.continuousOn
  have hbd : Bornology.IsBounded (Set.range F) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C, ?_⟩
    rintro _ ⟨w, rfl⟩
    obtain ⟨s, t, hs, ht, j, k, rfl⟩ := faltingsElliptic_exists_fundamental hτ w
    rw [faltingsElliptic_periodic_lattice hF1 hFτ]
    exact hC _ ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  have hFc : ∀ w, F w = F 0 := fun w => hFd.apply_eq_apply_of_bounded hbd w 0
  -- the derivative is constant
  have hD : ∀ w, fderiv ℝ u w = fderiv ℝ u 0 := by
    intro w
    have h := hFc w
    simp only [hF] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    exact faltingsElliptic_clm_ext_one_I hre him
  set L := fderiv ℝ u 0
  have hdiff : ∀ w, DifferentiableAt ℝ u w := fun w => (hu w).1.differentiableAt (by norm_num)
  have hv : ∀ w, u w - L w = u 0 - L 0 := by
    intro w
    refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := fun x => u x - L x)
      (fun x => (hdiff x).sub L.differentiableAt) (fun x => ?_) w 0
    exact ((hdiff x).hasFDerivAt.sub L.hasFDerivAt).fderiv.trans (by rw [hD, sub_self])
  have hL0 : L 0 = 0 := map_zero L
  have hL1 : L 1 = 0 := by
    have := hv 1
    have e : u 1 = u 0 := by simpa using h1 0
    rw [e, hL0] at this; linarith
  have hLτ : L τ = 0 := by
    have := hv τ
    have e : u τ = u 0 := by simpa using h2 0
    rw [e, hL0] at this; linarith
  have hLI : L I = 0 := by
    have hτv : τ = (τ.re : ℝ) • (1 : ℂ) + (τ.im : ℝ) • I := by apply Complex.ext <;> simp
    rw [hτv, map_add, map_smul, map_smul, hL1, smul_zero, zero_add, smul_eq_mul] at hLτ
    exact (mul_eq_zero.1 hLτ).resolve_left hτ.ne'
  have hLz : L z = 0 := by
    have hzv : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • I := by apply Complex.ext <;> simp
    rw [hzv, map_add, map_smul, map_smul, hL1, hLI, smul_zero, smul_zero, add_zero]
  have := hv z
  rw [hLz, hL0] at this
  linarith

/-! ### `g_τ` near the lattice -/

/-- The off-lattice locus is the non-vanishing locus of `θ(τ, (1+τ)/2 + ·)`; it is open. -/
theorem faltingsElliptic_offLattice_iff {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (∀ j k : ℤ, z ≠ j + k * τ) ↔ jacobiTheta₂ ((1 + τ) / 2 + z) τ ≠ 0 := by
  rw [Ne, faltingsElliptic_jacobiTheta₂_eq_zero_iff hτ]
  constructor
  · rintro h ⟨j, k, hjk⟩
    exact h j k (by linear_combination hjk)
  · rintro h j k rfl
    exact h ⟨j, k, rfl⟩

theorem faltingsElliptic_theta_shift_differentiable {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (fun w : ℂ => jacobiTheta₂ ((1 + τ) / 2 + w) τ) := fun w =>
  (differentiableAt_jacobiTheta₂_fst _ hτ).comp w ((differentiableAt_id).const_add _)

theorem faltingsElliptic_isOpen_offLattice {τ : ℂ} (hτ : 0 < τ.im) :
    IsOpen {z : ℂ | ∀ j k : ℤ, z ≠ j + k * τ} := by
  have : {z : ℂ | ∀ j k : ℤ, z ≠ j + k * τ} =
      (fun w : ℂ => jacobiTheta₂ ((1 + τ) / 2 + w) τ) ⁻¹' {0}ᶜ := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact faltingsElliptic_offLattice_iff hτ z
  rw [this]
  exact isOpen_compl_singleton.preimage (faltingsElliptic_theta_shift_differentiable hτ).continuous

/-- `g_τ` is `C²` off the lattice. -/
theorem faltingsEllipticTorusGreen_contDiffAt {τ : ℂ} (hτ : 0 < τ.im) {z : ℂ}
    (hz : ∀ j k : ℤ, z ≠ j + k * τ) : ContDiffAt ℝ 2 (faltingsEllipticTorusGreen τ) z := by
  have hθd := faltingsElliptic_theta_shift_differentiable hτ
  have hθz : jacobiTheta₂ ((1 + τ) / 2 + z) τ ≠ 0 := (faltingsElliptic_offLattice_iff hτ z).1 hz
  have hev : ∀ᶠ w in 𝓝 z, jacobiTheta₂ ((1 + τ) / 2 + w) τ ≠ 0 :=
    hθd.continuous.continuousAt.eventually_ne hθz
  have hsplit : (fun w => (Real.log (τ.im ^ (1 / 4 : ℝ)) - Real.log (faltingsEllipticEtaNorm τ)) +
      ((-(π / τ.im)) • (fun w : ℂ => (w.im + τ.im / 2) ^ 2) w +
        Real.log ‖jacobiTheta₂ ((1 + τ) / 2 + w) τ‖)) =ᶠ[𝓝 z] faltingsEllipticTorusGreen τ := by
    filter_upwards [hev] with w hw
    have hw' : jacobiTheta₂ (w + (1 + τ) / 2) τ ≠ 0 := by rwa [add_comm]
    unfold faltingsEllipticTorusGreen
    rw [faltingsElliptic_log_thetaNorm_eq hτ hw', add_comm w]
    have hz0im : ((1 + τ) / 2 + w).im = w.im + τ.im / 2 := by simp; ring
    rw [hz0im]
    simp only [smul_eq_mul]
    ring
  refine ContDiffAt.congr_of_eventuallyEq ?_ hsplit.symm
  refine contDiffAt_const.add (ContDiffAt.add ?_ ?_)
  · exact ((faltingsElliptic_contDiff_im_sq _).contDiffAt).const_smul _
  · exact ((hθd.analyticAt z).harmonicAt_log_norm hθz).1

/-- The regular part of `g_τ` at `0`: `g_τ(z) = log|z| + reg(z)` near `0`. -/
def faltingsEllipticTorusGreenReg (τ z : ℂ) : ℝ :=
  Real.log ‖dslope (fun w : ℂ => jacobiTheta₂ ((1 + τ) / 2 + w) τ) 0 z‖ +
    (Real.log (τ.im ^ (1 / 4 : ℝ)) - π * (z.im + τ.im / 2) ^ 2 / τ.im -
      Real.log (faltingsEllipticEtaNorm τ))

theorem faltingsElliptic_dslope_theta_analyticAt {τ : ℂ} (hτ : 0 < τ.im) :
    AnalyticAt ℂ (dslope (fun w : ℂ => jacobiTheta₂ ((1 + τ) / 2 + w) τ) 0) 0 := by
  have h := (Complex.differentiableOn_dslope (f := fun w : ℂ => jacobiTheta₂ ((1 + τ) / 2 + w) τ)
    (s := Set.univ) (c := 0) Filter.univ_mem).2
    (faltingsElliptic_theta_shift_differentiable hτ).differentiableOn
  exact h.analyticAt Filter.univ_mem

theorem faltingsElliptic_dslope_theta_zero {τ : ℂ} (hτ : 0 < τ.im) :
    dslope (fun w : ℂ => jacobiTheta₂ ((1 + τ) / 2 + w) τ) 0 0 ≠ 0 := by
  rw [dslope_same]
  have h : deriv (fun w : ℂ => jacobiTheta₂ ((1 + τ) / 2 + w) τ) 0 =
      deriv (fun z => jacobiTheta₂ z τ) ((1 + τ) / 2) := by
    have hd := hasDerivAt_jacobiTheta₂_fst ((1 + τ) / 2) hτ
    have hd' := HasDerivAt.comp_const_add ((1 + τ) / 2) 0 (by rwa [add_zero])
    rw [hd'.deriv, hd.deriv]
  rw [h]
  intro h0
  have := faltingsElliptic_norm_thetaPrime hτ
  rw [h0, norm_zero] at this
  have hη := norm_pos_iff.2 (ModularForm.eta_ne_zero hτ)
  have : 0 < 2 * π * ‖ModularForm.eta τ‖ ^ 3 * Real.exp (π * τ.im / 4) := by positivity
  linarith

theorem faltingsEllipticTorusGreenReg_contDiffAt {τ : ℂ} (hτ : 0 < τ.im) :
    ContDiffAt ℝ 2 (faltingsEllipticTorusGreenReg τ) 0 := by
  have h1 := ((faltingsElliptic_dslope_theta_analyticAt hτ).harmonicAt_log_norm
    (faltingsElliptic_dslope_theta_zero hτ)).1
  have h2 : ContDiffAt ℝ 2 (fun z : ℂ => Real.log (τ.im ^ (1 / 4 : ℝ)) -
      π * (z.im + τ.im / 2) ^ 2 / τ.im - Real.log (faltingsEllipticEtaNorm τ)) 0 := by
    have hq := (faltingsElliptic_contDiff_im_sq (τ.im / 2)).contDiffAt (x := (0 : ℂ))
    exact (contDiffAt_const.sub ((hq.const_smul π).div_const τ.im)).sub contDiffAt_const
  exact h1.add h2

/-- `g_τ(z) = log|z| + reg(z)` on a punctured neighbourhood of `0`. -/
theorem faltingsEllipticTorusGreen_eq_log_add_reg {τ : ℂ} (hτ : 0 < τ.im) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      faltingsEllipticTorusGreen τ z = Real.log ‖z‖ + faltingsEllipticTorusGreenReg τ z := by
  have hr : 0 < min 1 τ.im := lt_min one_pos hτ
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)]
    with z hz hz1
  have hz0 : z ≠ 0 := hz
  have hoff := faltingsElliptic_small_not_mem_lattice hτ hz0 (by simpa using hz1)
  have hθ := (faltingsElliptic_offLattice_iff hτ z).1 hoff
  have hfz : jacobiTheta₂ ((1 + τ) / 2 + z) τ =
      z * dslope (fun w : ℂ => jacobiTheta₂ ((1 + τ) / 2 + w) τ) 0 z := by
    rw [dslope_of_ne _ hz0, slope_def_field]
    simp only [add_zero, faltingsElliptic_theta_odd_zero hτ, sub_zero]
    field_simp
  have hφ : dslope (fun w : ℂ => jacobiTheta₂ ((1 + τ) / 2 + w) τ) 0 z ≠ 0 := by
    intro h; rw [h, mul_zero] at hfz; exact hθ hfz
  have hθ' : jacobiTheta₂ (z + (1 + τ) / 2) τ ≠ 0 := by rwa [add_comm]
  unfold faltingsEllipticTorusGreen faltingsEllipticTorusGreenReg
  rw [faltingsElliptic_log_thetaNorm_eq hτ hθ', add_comm z, hfz, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 hz0) (norm_ne_zero_iff.2 hφ)]
  have him : ((1 + τ) / 2 + z).im = z.im + τ.im / 2 := by simp; ring
  rw [him]
  ring

/-! ### Uniqueness -/

theorem faltingsElliptic_laplacian_sub {f g : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) : Δ (f - g) x = Δ f x - Δ g x := by
  have h1 : f - g = f + (fun y => (-1 : ℝ) • g y) := by funext w; simp [sub_eq_add_neg]
  rw [h1, hf.laplacian_add (hg.const_smul (-1 : ℝ))]
  have h3 : Δ (fun y => (-1 : ℝ) • g y) x = (-1 : ℝ) • Δ g x := laplacian_smul (-1 : ℝ) hg
  rw [h3]
  simp [sub_eq_add_neg]

/-- **Uniqueness of the Green function** (E03, torus form): a doubly periodic `h`, `C²` with
the curvature `Δh = -2π/b` of `g_τ` off the lattice and with a logarithmic singularity
`h(z) = log|z| + k(z)` (`k` of class `C²` at `0`), differs from `g_τ` by a constant. -/
theorem faltingsEllipticTorusGreen_unique {τ : ℂ} (hτ : 0 < τ.im) {h k : ℂ → ℝ}
    (h1 : Function.Periodic h 1) (h2 : Function.Periodic h τ)
    (hreg : ∀ z, (∀ j k : ℤ, z ≠ j + k * τ) → ContDiffAt ℝ 2 h z ∧ Δ h z = -2 * π / τ.im)
    (hk : ContDiffAt ℝ 2 k 0) (hsing : ∀ᶠ z in 𝓝[≠] (0 : ℂ), h z = Real.log ‖z‖ + k z) :
    ∃ c : ℝ, ∀ z, (∀ j k : ℤ, z ≠ j + k * τ) → h z = faltingsEllipticTorusGreen τ z + c := by
  set O : Set ℂ := {z : ℂ | ∀ j k : ℤ, z ≠ j + k * τ} with hO
  have hOo : IsOpen O := faltingsElliptic_isOpen_offLattice hτ
  set g := faltingsEllipticTorusGreen τ
  set kg := faltingsEllipticTorusGreenReg τ
  have hg1 : Function.Periodic g 1 := faltingsEllipticTorusGreen_add_one τ
  have hg2 : Function.Periodic g τ := faltingsEllipticTorusGreen_add_tau hτ
  have hO1 : ∀ z, z + 1 ∈ O ↔ z ∈ O := by
    intro z; simp only [hO, Set.mem_setOf_eq]
    constructor
    · intro h j k hz; exact h (j + 1) k (by rw [hz]; push_cast; ring)
    · intro h j k hz; exact h (j - 1) k (by push_cast; linear_combination hz)
  have hOτ : ∀ z, z + τ ∈ O ↔ z ∈ O := by
    intro z; simp only [hO, Set.mem_setOf_eq]
    constructor
    · intro h j k hz; exact h j (k + 1) (by rw [hz]; push_cast; ring)
    · intro h j k hz; exact h j (k - 1) (by push_cast; linear_combination hz)
  classical
  set U : ℂ → ℝ := fun z => if z ∈ O then h z - g z else k 0 - kg 0 with hU
  have hU1 : Function.Periodic U 1 := fun z => by
    simp only [hU, hO1 z, h1 z, hg1 z]
  have hUτ : Function.Periodic U τ := fun z => by
    simp only [hU, hOτ z, h2 z, hg2 z]
  -- harmonic off the lattice
  have hharmO : ∀ z ∈ O, HarmonicAt U z := by
    intro z hz
    have heq : U =ᶠ[𝓝 z] h - g := by
      filter_upwards [hOo.mem_nhds hz] with w hw
      simp [hU, hw]
    rw [harmonicAt_congr_nhds heq]
    refine ⟨(hreg z hz).1.sub (faltingsEllipticTorusGreen_contDiffAt hτ hz), ?_⟩
    filter_upwards [hOo.mem_nhds hz] with w hw
    rw [faltingsElliptic_laplacian_sub (hreg w hw).1 (faltingsEllipticTorusGreen_contDiffAt hτ hw),
      (hreg w hw).2, faltingsEllipticTorusGreen_laplacian hτ hw]
    simp
  -- harmonic at the lattice points
  have hharmL : ∀ z, z ∉ O → HarmonicAt U z := by
    intro ω hω
    have hω' : ∃ j k : ℤ, ω = j + k * τ := by
      simp only [hO, Set.mem_setOf_eq, not_forall, not_not] at hω; exact hω
    obtain ⟨j, kk, hωjk⟩ := hω'
    set K : ℂ → ℝ := fun w => k (w - ω) - kg (w - ω) with hKdef
    have htr : ContDiffAt ℝ 2 (fun w : ℂ => w - ω) ω := contDiffAt_id.sub contDiffAt_const
    have hk' : ContDiffAt ℝ 2 k (ω - ω) := by rw [sub_self]; exact hk
    have hkg' : ContDiffAt ℝ 2 kg (ω - ω) := by
      rw [sub_self]; exact faltingsEllipticTorusGreenReg_contDiffAt hτ
    have hKc : ContDiffAt ℝ 2 K ω :=
      (ContDiffAt.comp (g := k) (f := fun w : ℂ => w - ω) ω hk' htr).sub
        (ContDiffAt.comp (g := kg) (f := fun w : ℂ => w - ω) ω hkg' htr)
    -- `w ↦ w - ω` sends punctured neighbourhoods of `ω` to those of `0`
    have hpunct : ∀ {P : ℂ → Prop}, (∀ᶠ z in 𝓝[≠] (0 : ℂ), P z) →
        ∀ᶠ w in 𝓝 ω, w ≠ ω → P (w - ω) := by
      intro P hP
      rw [eventually_nhdsWithin_iff] at hP
      have ht : Tendsto (fun w : ℂ => w - ω) (𝓝 ω) (𝓝 0) := by
        simpa using (continuous_sub_right ω).tendsto ω
      filter_upwards [ht.eventually hP] with w hw hne
      exact hw (sub_ne_zero.2 hne)
    have hsmall : ∀ᶠ w in 𝓝 ω, w ≠ ω → w ∈ O := by
      have hr : 0 < min 1 τ.im := lt_min one_pos hτ
      filter_upwards [Metric.ball_mem_nhds ω hr] with w hw hne j' k' hjk
      refine faltingsElliptic_small_not_mem_lattice hτ (sub_ne_zero.2 hne)
        (by simpa [dist_eq_norm] using hw) (j' - j) (k' - kk) ?_
      rw [hjk, hωjk]; push_cast; ring
    have hlat : ∀ w, h w = h (w - ω) ∧ g w = g (w - ω) := by
      intro w
      have e : w = (w - ω) + (j + kk * τ) := by rw [hωjk]; ring
      constructor
      · conv_lhs => rw [e]
        exact faltingsElliptic_periodic_lattice h1 h2 _ j kk
      · conv_lhs => rw [e]
        exact faltingsElliptic_periodic_lattice hg1 hg2 _ j kk
    have hgs : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z = Real.log ‖z‖ + kg z :=
      faltingsEllipticTorusGreen_eq_log_add_reg hτ
    have hUK : U =ᶠ[𝓝 ω] K := by
      filter_upwards [hsmall, hpunct hsing, hpunct hgs]
        with w hwO hwh hwg
      by_cases hne : w = ω
      · subst hne; simp [hU, hω, hKdef]
      · have hw := hwO hne
        simp only [hU, hw, if_true, hKdef]
        rw [(hlat w).1, (hlat w).2, hwh hne, hwg hne]
        ring
    rw [harmonicAt_congr_nhds hUK]
    refine ⟨hKc, ?_⟩
    -- `Δ K = 0` on a punctured neighbourhood, hence at `ω` by continuity
    have hpunct0 : ∀ᶠ w in 𝓝 ω, w ≠ ω → Δ K w = 0 := by
      filter_upwards [hsmall, hUK.eventuallyEq_nhds] with w hwO hwe hne
      have := (hharmO w (hwO hne)).2.self_of_nhds
      rw [← (laplacian_congr_nhds hwe).eq_of_nhds]
      exact this
    have hcont : ContinuousAt (Δ K) ω := by
      have hit := hKc.continuousAt_iteratedFDeriv (k := 2) le_rfl
      rw [laplacian_eq_iteratedFDeriv_complexPlane]
      exact ((continuous_eval_const _).continuousAt.comp hit).add
        ((continuous_eval_const _).continuousAt.comp hit)
    have hω0 : Δ K ω = 0 := by
      have h1' : Tendsto (Δ K) (𝓝[≠] ω) (𝓝 (Δ K ω)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
      have h2' : Tendsto (Δ K) (𝓝[≠] ω) (𝓝 0) := by
        refine tendsto_nhds_of_eventually_eq ?_
        rw [eventually_nhdsWithin_iff]
        exact hpunct0
      exact tendsto_nhds_unique h1' h2'
    filter_upwards [hpunct0] with w hw
    by_cases hne : w = ω
    · rw [hne, hω0]; rfl
    · exact hw hne
  have hharm : ∀ z, HarmonicAt U z := fun z => by
    by_cases hz : z ∈ O
    · exact hharmO z hz
    · exact hharmL z hz
  refine ⟨U 0, fun z hz => ?_⟩
  have := faltingsElliptic_harmonic_periodic_eq_const hτ hharm hU1 hUτ z
  have hz' : z ∈ O := hz
  simp only [hU, hz', if_true] at this
  linarith

/-! ### The normalized Green function -/

theorem faltingsElliptic_cube_ae_offLattice {τ : ℂ} (hτ : 0 < τ.im) :
    ∀ᵐ x ∂(ArithCoh.Theta.cubeMeasure (Fin 2)),
      ∀ j k : ℤ, ((x 0 : ℂ) + (x 1 : ℂ) * τ) ≠ j + k * τ := by
  have hne : ∀ᵐ x ∂(ArithCoh.Theta.cubeMeasure (Fin 2)), x 1 ≠ 1 := by
    unfold ArithCoh.Theta.cubeMeasure
    exact Measure.ae_eval_ne (μ := fun _ : Fin 2 => volume.restrict (Set.Ioc (0 : ℝ) 1)) 1 1
  have hmem : ∀ᵐ x ∂(ArithCoh.Theta.cubeMeasure (Fin 2)), x 1 ∈ Set.Ioc (0 : ℝ) 1 := by
    unfold ArithCoh.Theta.cubeMeasure
    rw [← Measure.restrict_pi_pi]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with x hx
    exact hx 1 (Set.mem_univ _)
  filter_upwards [hne, hmem] with x hx1 hx2 j k h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_add,
    Complex.intCast_im, Complex.intCast_re, zero_mul, add_zero] at him
  have htk : x 1 = k := mul_right_cancel₀ hτ.ne' him
  have h0 : (0 : ℤ) < k := by exact_mod_cast htk ▸ hx2.1
  have h1 : k ≤ (1 : ℤ) := by exact_mod_cast htk ▸ hx2.2
  have : k = 1 := by omega
  exact hx1 (by rw [htk, this]; simp)

theorem faltingsEllipticTorusGreen_integrable_cube {τ : ℂ} (hτ : 0 < τ.im) :
    Integrable (fun x : Fin 2 → ℝ => faltingsEllipticTorusGreen τ ((x 0 : ℂ) + (x 1 : ℂ) * τ))
      (ArithCoh.Theta.cubeMeasure (Fin 2)) := by
  have hmp := MeasureTheory.measurePreserving_finTwoArrow faltingsEllipticUnitMeasure
  exact (hmp.integrable_comp_emb MeasurableEquiv.finTwoArrow.measurableEmbedding).2
    (faltingsEllipticTorusGreen_integrable_prod hτ)

/-- **The normalized Green function is `g_τ`**: a doubly periodic `h` with the curvature and
logarithmic singularity of `g_τ` and with `∫ h dμ = 0` (in the coordinates `s + tτ`) equals `g_τ`
off the lattice. -/
theorem faltingsEllipticTorusGreen_eq_of_isGreen {τ : ℂ} (hτ : 0 < τ.im) {h k : ℂ → ℝ}
    (h1 : Function.Periodic h 1) (h2 : Function.Periodic h τ)
    (hreg : ∀ z, (∀ j k : ℤ, z ≠ j + k * τ) → ContDiffAt ℝ 2 h z ∧ Δ h z = -2 * π / τ.im)
    (hk : ContDiffAt ℝ 2 k 0) (hsing : ∀ᶠ z in 𝓝[≠] (0 : ℂ), h z = Real.log ‖z‖ + k z)
    (hmean : ∫ x, h ((x 0 : ℂ) + (x 1 : ℂ) * τ) ∂(ArithCoh.Theta.cubeMeasure (Fin 2)) = 0) :
    ∀ z, (∀ j k : ℤ, z ≠ j + k * τ) → h z = faltingsEllipticTorusGreen τ z := by
  obtain ⟨c, hc⟩ := faltingsEllipticTorusGreen_unique hτ h1 h2 hreg hk hsing
  haveI := ArithCoh.Theta.isProbabilityMeasure_cubeMeasure (ι := Fin 2)
  have hae : (fun x : Fin 2 → ℝ => h ((x 0 : ℂ) + (x 1 : ℂ) * τ)) =ᵐ[ArithCoh.Theta.cubeMeasure (Fin 2)]
      fun x => faltingsEllipticTorusGreen τ ((x 0 : ℂ) + (x 1 : ℂ) * τ) + c := by
    filter_upwards [faltingsElliptic_cube_ae_offLattice hτ] with x hx
    exact hc _ hx
  rw [integral_congr_ae hae, integral_add (faltingsEllipticTorusGreen_integrable_cube hτ)
    (integrable_const c), faltingsEllipticTorusGreen_integral_cube hτ, integral_const] at hmean
  simp at hmean
  intro z hz
  rw [hc z hz, hmean, add_zero]

end ArithCoh.Faltings.Elliptic
