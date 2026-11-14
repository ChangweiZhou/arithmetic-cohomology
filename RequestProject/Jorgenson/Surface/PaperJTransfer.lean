module

public import RequestProject.Jorgenson.Surface.PaperJ
public import RequestProject.Archimedean.HeatConstructedZetaHolomorphy
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Transferring explicit spectra to the AtlasPort determinant

The normalization tests compare `paperLogDet` (AtlasPort, rescaled by 4) with determinants that
the branch computes from *explicit* spectra (P¹: `sphereZetaContinued`, `sphereSpinorZeta`;
flat torus: `originalEllipticScalarZeta`, `originalSpinZeta`). The only input needed from the
geometry is the **eigenspace identification**, stated as the Prop `PositiveSpectrumMatch`: a
bijection between the AtlasPort positive eigenbasis indices and the explicit index set under
which `c • λ_i` is the explicit eigenvalue.

From it this file proves, with no further input:
* `scaledSpectralZeta_eq_of_match`: on `Re s > 1` the Dirichlet series of `c • Δ` is the explicit
  one (`summable_of_match` transports summability from the AtlasPort side);
* `eqOn_puncturedHalfPlane`: uniqueness of continuation from `Re s > 1` to `{Re s > −ε} \ {1}`
  (identity theorem on a slit, star-convex domain);
* `transfer_logDet`, `transfer_zetaZero`, `transfer_vol`: log det(cΔ) = −Re ζ_E'(0),
  ζ_Δ(0) = ζ_E(0), and — from AtlasPort's Weyl pole `Res_{s=1} ζ_Δ = vol/π` — vol = π c Res ζ_E.
-/

@[expose] public noncomputable section

open Complex Filter Topology Set

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ

/-! ### Uniqueness of continuation from `Re s > 1` -/

/-- The punctured half-plane `{Re s > −ε} \ {1}`. -/
def puncturedHalfPlane (ε : ℝ) : Set ℂ := {s : ℂ | -ε < s.re} \ {1}

theorem isOpen_puncturedHalfPlane (ε : ℝ) : IsOpen (puncturedHalfPlane ε) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isClosed_singleton : IsClosed ({(1 : ℂ)} : Set ℂ)).isOpen_compl

theorem zero_mem_puncturedHalfPlane {ε : ℝ} (hε : 0 < ε) : (0 : ℂ) ∈ puncturedHalfPlane ε :=
  ⟨by simpa using hε, by simp⟩

theorem puncturedHalfPlane_mono {ε ε' : ℝ} (h : ε' ≤ ε) :
    puncturedHalfPlane ε' ⊆ puncturedHalfPlane ε :=
  fun _ hs => ⟨lt_of_le_of_lt (neg_le_neg h) hs.1, hs.2⟩

/-- The half-plane with the ray `[1, ∞)` removed: star-convex about `0`. -/
def slitHalfPlane (ε : ℝ) : Set ℂ := {s : ℂ | -ε < s.re ∧ (s.im ≠ 0 ∨ s.re < 1)}

theorem isOpen_slitHalfPlane (ε : ℝ) : IsOpen (slitHalfPlane ε) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_ne_fun Complex.continuous_im continuous_const).union
      (isOpen_lt Complex.continuous_re continuous_const))

theorem slitHalfPlane_subset (ε : ℝ) : slitHalfPlane ε ⊆ puncturedHalfPlane ε := by
  rintro s ⟨h1, h2⟩
  refine ⟨h1, fun hs => ?_⟩
  rw [mem_singleton_iff] at hs
  subst hs
  simp at h2

theorem slitHalfPlane_starConvex {ε : ℝ} (hε : 0 < ε) : StarConvex ℝ 0 (slitHalfPlane ε) := by
  intro y hy a b ha hb hab
  obtain ⟨h1, h2⟩ := hy
  have hre : (a • (0 : ℂ) + b • y).re = b * y.re := by simp
  have him : (a • (0 : ℂ) + b • y).im = b * y.im := by simp
  have hb1 : b ≤ 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [hre]
    rcases le_or_gt 0 y.re with h | h
    · nlinarith
    · nlinarith
  · rw [hre, him]
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · subst hb0; right; simp
    · rcases h2 with h2 | h2
      · left; exact mul_ne_zero hb0.ne' h2
      · right
        rcases le_or_gt 0 y.re with h | h
        · nlinarith
        · nlinarith

theorem zero_mem_slitHalfPlane {ε : ℝ} (hε : 0 < ε) : (0 : ℂ) ∈ slitHalfPlane ε :=
  ⟨by simpa using hε, Or.inr (by simp)⟩

/-- Two functions holomorphic on `{Re s > −ε} \ {1}` that agree on `Re s > 1` agree there. -/
theorem eqOn_puncturedHalfPlane {f g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (puncturedHalfPlane ε))
    (hg : DifferentiableOn ℂ g (puncturedHalfPlane ε))
    (hfg : ∀ s : ℂ, 1 < s.re → f s = g s) : EqOn f g (puncturedHalfPlane ε) := by
  have hU := isOpen_slitHalfPlane ε
  have hfa := (hf.mono (slitHalfPlane_subset ε)).analyticOnNhd hU
  have hga := (hg.mono (slitHalfPlane_subset ε)).analyticOnNhd hU
  have hpc : IsPreconnected (slitHalfPlane ε) :=
    ((slitHalfPlane_starConvex hε).isPathConnected (zero_mem_slitHalfPlane hε)).isConnected
      |>.isPreconnected
  have hz : (2 + I : ℂ) ∈ slitHalfPlane ε := ⟨by simp; linarith, Or.inl (by simp)⟩
  have hev : f =ᶠ[𝓝 (2 + I)] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 + I : ℂ).re by norm_num)] with s hs
    exact hfg s hs
  have heq := hfa.eqOn_of_preconnected_of_eventuallyEq hga hpc hz hev
  intro s hs
  by_cases hsl : s ∈ slitHalfPlane ε
  · exact heq hsl
  · apply hfg
    simp only [slitHalfPlane, mem_setOf_eq, not_and, not_or, not_not, not_lt] at hsl
    obtain ⟨him, hre⟩ := hsl hs.1
    rcases eq_or_lt_of_le hre with h | h
    · exact absurd (Complex.ext (by simpa using h.symm) (by simpa using him)) hs.2
    · exact h

theorem eventuallyEq_zero_of_eqOn {f g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : EqOn f g (puncturedHalfPlane ε)) : f =ᶠ[𝓝 0] g :=
  Filter.eventually_of_mem ((isOpen_puncturedHalfPlane ε).mem_nhds
    (zero_mem_puncturedHalfPlane hε)) h

theorem eventuallyEq_one_of_eqOn {f g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : EqOn f g (puncturedHalfPlane ε)) : f =ᶠ[𝓝[≠] 1] g := by
  have hm : puncturedHalfPlane ε ∈ 𝓝[≠] (1 : ℂ) :=
    mem_nhdsWithin.mpr ⟨{s : ℂ | -ε < s.re}, isOpen_lt continuous_const Complex.continuous_re,
      by simp; linarith, fun s hs => ⟨hs.1, hs.2⟩⟩
  exact Filter.eventually_of_mem hm h

/-! ### The AtlasPort zeta is holomorphic on a punctured half-plane -/

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The remainder exponent of the AtlasPort two-term heat expansion (`> 0`). -/
def heatExponent : ℝ := (complexFibreIntegratedHeatTwoTermExpansion 𝔛 P A H).exponent

theorem heatExponent_pos : 0 < heatExponent 𝔛 P A H :=
  (complexFibreIntegratedHeatTwoTermExpansion 𝔛 P A H).exponent_pos

theorem complexFibreIntegratedSpectralZeta_differentiableOn :
    DifferentiableOn ℂ (complexFibreIntegratedSpectralZeta 𝔛 P A H)
      (puncturedHalfPlane (heatExponent 𝔛 P A H)) :=
  (HeatZetaBridge.constructedZetaContinuation_analyticOnNhd
    (complexFibreIntegratedHeatSpectralControl 𝔛 P A H)
    (complexFibreIntegratedHeatTwoTermExpansion 𝔛 P A H)).differentiableOn

theorem scaledSpectralZeta_differentiableOn {c : ℝ} (hc : 0 < c) :
    DifferentiableOn ℂ (scaledSpectralZeta 𝔛 P A H c)
      (puncturedHalfPlane (heatExponent 𝔛 P A H)) := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  intro s hs
  have hp : DifferentiableAt ℂ (fun s : ℂ => (c : ℂ) ^ (-s)) s :=
    differentiableAt_neg_iff.mpr differentiableAt_id |>.const_cpow (Or.inl hc0)
  exact (hp.mul ((complexFibreIntegratedSpectralZeta_differentiableOn 𝔛 P A H).differentiableAt
    ((isOpen_puncturedHalfPlane _).mem_nhds hs))).differentiableWithinAt

/-- `ζ_Δ(s) = c^s · ζ_{cΔ}(s)`. -/
theorem spectralZeta_eq_cpow_mul_scaled {c : ℝ} (hc : 0 < c) (s : ℂ) :
    complexFibreIntegratedSpectralZeta 𝔛 P A H s =
      (c : ℂ) ^ s * scaledSpectralZeta 𝔛 P A H c s := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hne : (c : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hc0]; exact Complex.exp_ne_zero _
  rw [scaledSpectralZeta, rescaledZeta, ← mul_assoc, Complex.cpow_neg,
    mul_inv_cancel₀ hne, one_mul]

/-! ### Transfer from an explicit continuation -/

section Transfer

variable {c : ℝ} (hc : 0 < c) {ζE : ℂ → ℂ} {εE : ℝ} (hεE : 0 < εE)
  (hζE : DifferentiableOn ℂ ζE (puncturedHalfPlane εE))
  (hmatch : ∀ s : ℂ, 1 < s.re → scaledSpectralZeta 𝔛 P A H c s = ζE s)

include hc hεE hζE hmatch

theorem transfer_eqOn :
    EqOn (scaledSpectralZeta 𝔛 P A H c) ζE
      (puncturedHalfPlane (min (heatExponent 𝔛 P A H) εE)) :=
  eqOn_puncturedHalfPlane (lt_min (heatExponent_pos 𝔛 P A H) hεE)
    ((scaledSpectralZeta_differentiableOn 𝔛 P A H hc).mono
      (puncturedHalfPlane_mono (min_le_left _ _)))
    (hζE.mono (puncturedHalfPlane_mono (min_le_right _ _))) hmatch

theorem transfer_eventuallyEq : scaledSpectralZeta 𝔛 P A H c =ᶠ[𝓝 0] ζE :=
  eventuallyEq_zero_of_eqOn (lt_min (heatExponent_pos 𝔛 P A H) hεE)
    (transfer_eqOn 𝔛 P A H hc hεE hζE hmatch)

/-- `log det (c • Δ) = −Re ζ_E'(0)`. -/
theorem transfer_logDet :
    Real.log (scaledZetaDeterminant 𝔛 P A H c) = -(deriv ζE 0).re := by
  rw [scaledZetaDeterminant, Real.log_exp,
    (transfer_eventuallyEq 𝔛 P A H hc hεE hζE hmatch).deriv_eq]

/-- `ζ_Δ(0) = ζ_E(0)`. -/
theorem transfer_zetaZero : (Lemma62Surface.zetaZero 𝔛 P A H : ℂ) = ζE 0 := by
  rw [← scaledSpectralZeta_zero 𝔛 P A H c]
  exact (transfer_eventuallyEq 𝔛 P A H hc hεE hζE hmatch).eq_of_nhds

/-- The volume from the Weyl pole: `vol/π = Res_{s=1} ζ_Δ = c · Res_{s=1} ζ_E`. -/
theorem transfer_vol {r : ℂ} (hr : Tendsto (fun s => (s - 1) * ζE s) (𝓝[≠] 1) (𝓝 r)) :
    (Lemma62Surface.vol 𝔛 P A : ℂ) = Real.pi * c * r := by
  have hpole := complexFibreIntegratedSpectralZeta_pole_one 𝔛 P A H
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hev := eventuallyEq_one_of_eqOn (lt_min (heatExponent_pos 𝔛 P A H) hεE)
    (transfer_eqOn 𝔛 P A H hc hεE hζE hmatch)
  have hcont : Tendsto (fun s : ℂ => (c : ℂ) ^ s) (𝓝[≠] 1) (𝓝 ((c : ℂ) ^ (1 : ℂ))) :=
    (continuousAt_const_cpow hc0).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℂ => (s - 1) * complexFibreIntegratedSpectralZeta 𝔛 P A H s)
      (𝓝[≠] 1) (𝓝 ((c : ℂ) ^ (1 : ℂ) * r)) := by
    refine (hcont.mul hr).congr' ?_
    filter_upwards [hev] with s hs
    rw [spectralZeta_eq_cpow_mul_scaled 𝔛 P A H hc, hs]
    ring
  have huniq := tendsto_nhds_unique hpole h2
  rw [Complex.cpow_one] at huniq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Lemma62Surface.vol]
  have : ((complexFibrePartitionHeatAreaIntegral 𝔛 P A).re / Real.pi : ℝ) = (c : ℂ) * r := huniq
  push_cast at this
  rw [div_eq_iff hpi] at this
  rw [this]
  ring

end Transfer

/-! ### Eigenspace identification -/

/-- **Eigenspace identification** (the named spectral input of the normalization tests): the
positive AtlasPort eigenbasis indices correspond bijectively to an explicit index set `κ`, under
which `c • λ_i` is the explicit eigenvalue `ν`. -/
def PositiveSpectrumMatch {κ : Type*} (ν : κ → ℝ) (c : ℝ) : Prop :=
  ∃ e : HeatZetaBridge.PositiveIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H) ≃ κ,
    ∀ i, c * complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H i.val = ν (e i)

theorem summable_of_match {κ : Type*} {ν : κ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : PositiveSpectrumMatch 𝔛 P A H ν c) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k => (ν k : ℂ) ^ (-s)) := by
  obtain ⟨e, he⟩ := h
  have hsum := ((complexFibreIntegratedHeatZetaContinuation 𝔛 P A H).dirichlet_summable s
    hs).mul_left ((c : ℂ) ^ (-s))
  rw [← e.summable_iff]
  refine hsum.congr fun i => ?_
  simp only [Function.comp_apply, ← he i]
  rw [rescaled_term hc.le
    (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg 𝔛 P A H i.val)]

/-- Under the identification, the Dirichlet series of `c • Δ` is the explicit one. -/
theorem scaledSpectralZeta_eq_of_match {κ : Type*} {ν : κ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : PositiveSpectrumMatch 𝔛 P A H ν c) {s : ℂ} (hs : 1 < s.re) :
    scaledSpectralZeta 𝔛 P A H c s = ∑' k, (ν k : ℂ) ^ (-s) := by
  obtain ⟨e, he⟩ := h
  rw [scaledSpectralZeta_eq_tsum 𝔛 P A H hc hs]
  simp only [he]
  exact e.tsum_eq (fun k => (ν k : ℂ) ^ (-s))

end ArithCoh.Archimedean.AtlasPort.PaperJ
