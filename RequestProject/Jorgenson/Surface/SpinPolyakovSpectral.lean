module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedPositiveDegreeComparison
public import RequestProject.Jorgenson.Surface.AtlasPort.ForwardJorgensonLemma62Surface
public import RequestProject.Archimedean.HeatConstructedZetaHolomorphy
public import RequestProject.Jorgenson.ForwardDeligneQuillenSpectralCore

/-!
# `ζ` and `det'` on a `LineAtlas` are determined by the positive multiplicities

Port to an arbitrary `LineAtlas` of the X_σ files `ComplexFibreIntegratedHeatZetaHolomorphy`
and the multiplicity part of `ForwardDeligneSerreDualSpectral`, strengthened from `det'` to the
whole continued zeta function on a neighbourhood of `0` (so also `ζ(0)`):

* `spinPolyakov_spectralZeta_analyticOnNhd`: the continued spectral zeta is analytic on
  `Re s > -1/2`, `s ≠ 1`;
* `spinPolyakov_card_fiber_positiveIndex`: the multiplicity of `r` in the positive spectrum is
  `finrank E₀(r)` (`∂̄*∂̄` eigenspace) for `r > 0` and `0` otherwise;
* `spinPolyakov_zeta_eqOn_of_finrank_eq`: equal positive multiplicities (two data, possibly on two
  different atlases) give continued zeta functions that agree on a convex open set containing
  `0`; hence `spinPolyakov_logDet_eq_of_finrank_eq` and `spinPolyakov_zetaZero_eq_of_finrank_eq`;
* `…_of_finrank_one_eq`: the same with the degree-one (`∂̄∂̄*` on `(0,1)`-forms) eigenspaces of
  the first datum (equal nonzero spectra, `complexFibreIntegratedNonzeroDegreeEigenspace_finrank`).
-/

@[expose] public noncomputable section

open Filter Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.SpinPolyakov

open ArithCoh.Jorgenson.DeligneQuillen

section One

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem spinPolyakov_spectralZeta_analyticOnNhd :
    AnalyticOnNhd ℂ (complexFibreIntegratedSpectralZeta 𝔛 P A H)
      ({s : ℂ | -(1 / (2 : ℝ)) < s.re} \ {1}) := by
  simpa only [HeatZetaBridge.twoTermZetaHolomorphyRegion,
    complexFibreIntegratedHeatTwoTermExpansion_exponent] using
    HeatZetaBridge.constructedZetaContinuation_analyticOnNhd
      (complexFibreIntegratedHeatSpectralControl 𝔛 P A H)
      (complexFibreIntegratedHeatTwoTermExpansion 𝔛 P A H)

local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H
local notation "V" => complexFibreIntegratedResolventEigenspace 𝔛 P A H
local notation "E0" => complexFibreIntegratedWeakLaplacianEigenspace 𝔛 P A H
local notation "PI" => HeatZetaBridge.PositiveIndex ev

theorem spinPolyakov_resolventIndex_real
    (i : ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H) : ((i.1.re : ℝ) : ℂ) = i.1 := by
  have hne : V i.1 ≠ ⊥ := by
    intro h
    have hk := i.2.isLt
    have h0 : Module.finrank ℂ (V i.1) = 0 := by rw [h]; exact finrank_bot ℂ _
    omega
  exact complexFibreIntegratedResolventEigenvalue_real 𝔛 P A H
    (Module.End.hasEigenvalue_iff.mpr hne)

/-- The fibre of the positive eigenvalue family over `r > 0`. -/
def spinPolyakovFiberEquiv (r : ℝ) (hr : 0 < r) :
    {i : PI // ev i.val = r} ≃ Fin (Module.finrank ℂ (V ((((1 + r)⁻¹ : ℝ)) : ℂ))) where
  toFun x := Fin.cast (by
      have hμ : x.1.1.1 = ((((1 + r)⁻¹ : ℝ)) : ℂ) := by
        have h1 := x.2
        change x.1.1.1.re⁻¹ - 1 = r at h1
        rw [← spinPolyakov_resolventIndex_real 𝔛 P A H x.1.1]
        congr 1
        have : x.1.1.1.re⁻¹ = 1 + r := by linarith
        rw [← this, inv_inv]
      rw [hμ]) x.1.1.2
  invFun k := ⟨⟨⟨((((1 + r)⁻¹ : ℝ)) : ℂ), k⟩, by
      change (((((1 + r)⁻¹ : ℝ)) : ℂ)).re⁻¹ - 1 ≠ 0
      rw [Complex.ofReal_re, inv_inv]
      linarith⟩, by
      change (((((1 + r)⁻¹ : ℝ)) : ℂ)).re⁻¹ - 1 = r
      rw [Complex.ofReal_re, inv_inv]
      ring⟩
  left_inv x := by
    obtain ⟨⟨⟨μ, k⟩, hne⟩, heq⟩ := x
    have hμ : μ = ((((1 + r)⁻¹ : ℝ)) : ℂ) := by
      have h1 := heq
      change μ.re⁻¹ - 1 = r at h1
      have hreal : ((μ.re : ℝ) : ℂ) = μ := spinPolyakov_resolventIndex_real 𝔛 P A H ⟨μ, k⟩
      rw [← hreal]
      congr 1
      have : μ.re⁻¹ = 1 + r := by linarith
      rw [← this, inv_inv]
    subst hμ
    rfl
  right_inv k := by
    ext
    rfl

theorem spinPolyakov_card_fiber_positiveIndex (r : ℝ) :
    Nat.card {i : PI // ev i.val = r} =
      if 0 < r then Module.finrank ℂ (E0 (r : ℂ)) else 0 := by
  split_ifs with hr
  · rw [Nat.card_congr (spinPolyakovFiberEquiv 𝔛 P A H r hr), Nat.card_eq_fintype_card,
      Fintype.card_fin,
      complexFibreIntegratedWeakLaplacianEigenspace_eq_resolvent 𝔛 P A H (r : ℂ)
        (by
          intro h
          have := congrArg Complex.re h
          simp at this
          linarith)]
    rw [show (((1 + r)⁻¹ : ℝ) : ℂ) = (1 + (r : ℂ))⁻¹ by push_cast; ring]
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun x => ?_⟩
    have h0 := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg 𝔛 P A H x.1.1
    have h1 := x.1.2
    have h2 := x.2
    exact h1 (by linarith [lt_of_le_of_ne h0 (Ne.symm h1)])

instance spinPolyakov_fiber_finite (r : ℝ) : Finite {i : PI // ev i.val = r} := by
  by_cases hr : 0 < r
  · exact Finite.of_equiv _ (spinPolyakovFiberEquiv 𝔛 P A H r hr).symm
  · have hE : IsEmpty {i : PI // ev i.val = r} := ⟨fun x => by
      have h0 := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg 𝔛 P A H x.1.1
      exact x.1.2 (by linarith [lt_of_le_of_ne h0 (Ne.symm x.1.2), x.2])⟩
    exact Finite.of_injective (fun x => (hE.false x).elim : _ → Fin 0)
      (fun x => (hE.false x).elim)

end One

/-! ### The comparison domain -/

/-- A convex open set containing `0` and `2 + 2i`, avoiding the pole `1`, inside `Re s > -1/2`. -/
def spinZetaDomain : Set ℂ := {s | -(1 / 2 : ℝ) < s.re} ∩ {s | -(1 / 4 : ℝ) < s.im - s.re / 2}

theorem spinZetaDomain_isOpen : IsOpen spinZetaDomain :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const (Complex.continuous_im.sub (Complex.continuous_re.div_const 2)))

theorem spinZetaDomain_convex : Convex ℝ spinZetaDomain := by
  refine Convex.inter ?_ ?_
  · exact convex_halfSpace_gt Complex.reLm.isLinear _
  · have hl : IsLinearMap ℝ (fun s : ℂ => s.im - s.re / 2) :=
      ⟨fun x y => by simp only [Complex.add_im, Complex.add_re]; ring,
       fun c x => by simp only [Complex.smul_im, Complex.smul_re, smul_eq_mul]; ring⟩
    exact convex_halfSpace_gt hl _

theorem spinZetaDomain_subset : spinZetaDomain ⊆ {s : ℂ | -(1 / (2 : ℝ)) < s.re} \ {1} := by
  intro s hs
  refine ⟨hs.1, fun h1 => ?_⟩
  have h := hs.2
  rw [Set.mem_singleton_iff.mp h1] at h
  simp at h
  linarith

theorem zero_mem_spinZetaDomain : (0 : ℂ) ∈ spinZetaDomain := by
  refine ⟨?_, ?_⟩ <;> simp

theorem point_mem_spinZetaDomain : (2 + 2 * Complex.I : ℂ) ∈ spinZetaDomain := by
  refine ⟨?_, ?_⟩ <;> simp <;> norm_num

/-! ### Comparison of two data -/

section Compare

variable {𝔐₁ 𝔐₂ : Type} [TopologicalSpace 𝔐₁] [CompactSpace 𝔐₁] [T2Space 𝔐₁]
  [TopologicalSpace 𝔐₂] [CompactSpace 𝔐₂] [T2Space 𝔐₂]
  (𝔛₁ : LineAtlas 𝔐₁) (P₁ : ComplexFibreFiniteFramePartition 𝔛₁)
  (A₁ : ComplexFibreSmoothAreaDensity 𝔛₁) (H₁ : ComplexFibreSmoothLineCoefficientMetric 𝔛₁)
  (𝔛₂ : LineAtlas 𝔐₂) (P₂ : ComplexFibreFiniteFramePartition 𝔛₂)
  (A₂ : ComplexFibreSmoothAreaDensity 𝔛₂) (H₂ : ComplexFibreSmoothLineCoefficientMetric 𝔛₂)

/-- **Equal positive multiplicities ⇒ equal continued zeta functions near `0`.** -/
theorem spinPolyakov_zeta_eqOn_of_finrank_eq
    (h : ∀ r : ℝ, 0 < r →
      Module.finrank ℂ (complexFibreIntegratedWeakLaplacianEigenspace 𝔛₁ P₁ A₁ H₁ r) =
        Module.finrank ℂ (complexFibreIntegratedWeakLaplacianEigenspace 𝔛₂ P₂ A₂ H₂ r)) :
    Set.EqOn (complexFibreIntegratedSpectralZeta 𝔛₁ P₁ A₁ H₁)
      (complexFibreIntegratedSpectralZeta 𝔛₂ P₂ A₂ H₂) spinZetaDomain := by
  let ev₁ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁
  let ev₂ := complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₂ P₂ A₂ H₂
  let lam₁ : HeatZetaBridge.PositiveIndex ev₁ → ℝ := fun i => ev₁ i.val
  let lam₂ : HeatZetaBridge.PositiveIndex ev₂ → ℝ := fun i => ev₂ i.val
  haveI : ∀ r, Finite {i // lam₁ i = r} := spinPolyakov_fiber_finite 𝔛₁ P₁ A₁ H₁
  haveI : ∀ r, Finite {i // lam₂ i = r} := spinPolyakov_fiber_finite 𝔛₂ P₂ A₂ H₂
  have hcard : ∀ r, Nat.card {i // lam₁ i = r} = Nat.card {i // lam₂ i = r} := by
    intro r
    rw [spinPolyakov_card_fiber_positiveIndex 𝔛₁ P₁ A₁ H₁ r,
      spinPolyakov_card_fiber_positiveIndex 𝔛₂ P₂ A₂ H₂ r]
    split_ifs with hr
    · exact h r hr
    · rfl
  refine continuation_eqOn_of_dirichlet
    ((spinPolyakov_spectralZeta_analyticOnNhd 𝔛₁ P₁ A₁ H₁).mono spinZetaDomain_subset)
    ((spinPolyakov_spectralZeta_analyticOnNhd 𝔛₂ P₂ A₂ H₂).mono spinZetaDomain_subset)
    spinZetaDomain_convex.isPreconnected spinZetaDomain_isOpen point_mem_spinZetaDomain
    (by simp) (D := fun s => ∑' i, ((lam₂ i : ℂ) ^ (-s))) ?_ ?_
  · intro s _ hs
    rw [complexFibreIntegratedSpectralZeta_eq_tsum 𝔛₁ P₁ A₁ H₁ hs]
    exact dirichlet_eq_of_fiber_card lam₁ lam₂ hcard s
  · intro s _ hs
    exact complexFibreIntegratedSpectralZeta_eq_tsum 𝔛₂ P₂ A₂ H₂ hs

theorem spinPolyakov_logDet_eq_of_zeta_eqOn
    (h : Set.EqOn (complexFibreIntegratedSpectralZeta 𝔛₁ P₁ A₁ H₁)
      (complexFibreIntegratedSpectralZeta 𝔛₂ P₂ A₂ H₂) spinZetaDomain) :
    Lemma62Surface.logDet 𝔛₁ P₁ A₁ H₁ = Lemma62Surface.logDet 𝔛₂ P₂ A₂ H₂ := by
  have hev : complexFibreIntegratedSpectralZeta 𝔛₁ P₁ A₁ H₁ =ᶠ[𝓝 0]
      complexFibreIntegratedSpectralZeta 𝔛₂ P₂ A₂ H₂ :=
    Filter.eventually_of_mem (spinZetaDomain_isOpen.mem_nhds zero_mem_spinZetaDomain) h
  unfold Lemma62Surface.logDet
  rw [complexFibreIntegratedZetaDeterminant_log, complexFibreIntegratedZetaDeterminant_log,
    hev.deriv_eq]

theorem spinPolyakov_zetaZero_eq_of_zeta_eqOn
    (h : Set.EqOn (complexFibreIntegratedSpectralZeta 𝔛₁ P₁ A₁ H₁)
      (complexFibreIntegratedSpectralZeta 𝔛₂ P₂ A₂ H₂) spinZetaDomain) :
    Lemma62Surface.zetaZero 𝔛₁ P₁ A₁ H₁ = Lemma62Surface.zetaZero 𝔛₂ P₂ A₂ H₂ := by
  have h0 := h zero_mem_spinZetaDomain
  rw [Lemma62Surface.zetaZero_eq, Lemma62Surface.zetaZero_eq] at h0
  exact_mod_cast h0

/-- The degree-one eigenspaces of the first datum have the same nonzero multiplicities as its
degree-zero ones, so the hypothesis may be stated in degree one (Hodge-star form). -/
theorem spinPolyakov_zeta_eqOn_of_finrank_one_eq
    (h : ∀ r : ℝ, 0 < r →
      Module.finrank ℂ (complexFibreIntegratedWeakOneLaplacianEigenspace 𝔛₁ P₁ A₁ H₁ r) =
        Module.finrank ℂ (complexFibreIntegratedWeakLaplacianEigenspace 𝔛₂ P₂ A₂ H₂ r)) :
    Set.EqOn (complexFibreIntegratedSpectralZeta 𝔛₁ P₁ A₁ H₁)
      (complexFibreIntegratedSpectralZeta 𝔛₂ P₂ A₂ H₂) spinZetaDomain := by
  refine spinPolyakov_zeta_eqOn_of_finrank_eq 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ fun r hr => ?_
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [complexFibreIntegratedNonzeroDegreeEigenspace_finrank 𝔛₁ P₁ A₁ H₁ r hr0]
  exact h r hr

end Compare

end ArithCoh.Archimedean.AtlasPort.SpinPolyakov
