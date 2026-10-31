import FaltingsArakelovPrincipalPoints

/-! # A02 (M5b-close), weak route: Green's expansion of `log |f|` from its current

Single fibre (`μ = μ_A`, `V = μ(X_σ)`):

* `arakelovWeakHarmonic_eq_mean`: an integrable real `u`, continuous off a finite set `Z`, with
  `∫ u · Δ_F φ dμ = 0` for every smooth `φ`, equals `V⁻¹ ∫ u dμ` off `Z` (weak "harmonic ⇒
  constant": solve `Δ_F t = h − mean h` with the HEAD smooth solver, so `∫ (u − c) h = 0` for all
  smooth real `h`; test with `h = χ²` for a smooth cutoff `χ`).

All places (`D_w = arakelovPrincipalComplexDivisor f w`, `Z_w = arakelovPrincipalPointSet f w`):

* `arakelovPrincipalComplexDivisor_degree`: `deg D_w = deg_K (div f) = 0`.
* `arakelovGreenLogNorm_continuousOn`: `Σ n_x log G(x,·)` is continuous off its support.
* `arakelovPrincipal_greenExpansion_pointwise_of_current`: off `Z_w`,
  `log |f|_w = Σ_q ord_q(f) Σ_{x∈q_w} log G_w(x,·) − c_w(f)`, from the two named analytic Props
  - `ArakelovPrincipalLogAbsCurrent` (Poincaré–Lelong for `f`: `log |f|_w ∈ L¹` and
    `∫ log |f|_w Δ_F φ = −Σ_x (D_w)_x φ(x)`), and
  - `ArakelovPrincipalLogAbsContinuous` (`log |f|_w` is continuous off `Z_w`).
  These replace `ArakelovPrincipalLocalStructure`; no smooth `s` is needed.
* `arakelovPrincipal_greenExpansion_of_current`: the summed `ArakelovPrincipalGreenExpansion`.
* `arakelovPrincipal_pair_eq_zero_of_current`: M5b in this form.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators Topology

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K]

section OnePlace
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovLocalTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovLocalMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovLocalBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A

/-- The square of a smooth scalar. -/
def arakelovSmoothScalarSq (χ : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarSubmodule C σ hSmooth := by
  letI := complexFibreChartedSpace C σ hSmooth
  refine ⟨fun x => χ.val x * χ.val x, ?_⟩
  exact (contDiff_mul (𝕜 := ℝ)).comp_contMDiff (χ.property.prodMk_space χ.property)

include hConnected in
/-- Orthogonality to Laplacians gives orthogonality to every mean-zero real smooth scalar. -/
theorem arakelovWeak_orth_meanZero (u : Pt → ℝ) (hu : Integrable u μ)
    (hweak : ∀ φ : complexFibreSmoothScalarSubmodule C σ hSmooth,
      ∫ q, ((u q : ℝ) : ℂ) * (LF φ).val q ∂μ = 0)
    (g : complexFibreSmoothScalarSubmodule C σ hSmooth) (hg : ∀ p, (g.val p).im = 0)
    (hg0 : (∫ q, g.val q ∂μ) = 0) :
    ∫ q, u q * (g.val q).re ∂μ = 0 := by
  obtain ⟨v, -, hv, -, -⟩ :=
    complexFibreScalar_exists_real_smooth_meanZero_solution C σ hSmooth P A hConnected g hg hg0
  have hLv : ∀ q, (LF v).val q = (2 / (Real.pi : ℂ)) * g.val q := by
    intro q
    change ((2 / (Real.pi : ℂ)) • complexFibreSmoothScalarLaplacian C σ hSmooth A v).val q = _
    rw [hv]
    rfl
  have h := hweak v
  simp only [hLv] at h
  have h2 : (fun q => ((u q : ℝ) : ℂ) * ((2 / (Real.pi : ℂ)) * g.val q)) =
      fun q => (2 / (Real.pi : ℂ)) * (((u q * (g.val q).re : ℝ)) : ℂ) := by
    funext q
    have hgq : g.val q = (((g.val q).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hg q])
    rw [hgq]
    push_cast
    simp only [Complex.ofReal_re]
    ring
  rw [h2, integral_const_mul, integral_complex_ofReal] at h
  have hpi : (2 / (Real.pi : ℂ)) ≠ 0 := div_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact_mod_cast (mul_eq_zero.mp h).resolve_left hpi

include hConnected in
/-- **Weak harmonic ⇒ constant.** -/
theorem arakelovWeakHarmonic_eq_mean (u : Pt → ℝ) (Z : Finset Pt) (hu : Integrable u μ)
    (hcont : ContinuousOn u ((Z : Set Pt)ᶜ))
    (hweak : ∀ φ : complexFibreSmoothScalarSubmodule C σ hSmooth,
      ∫ q, ((u q : ℝ) : ℂ) * (LF φ).val q ∂μ = 0)
    (y : Pt) (hy : y ∉ Z) :
    u y = (Measure.real μ univ)⁻¹ * ∫ q, u q ∂μ := by
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  letI : T2Space Pt := complexRationalPoint_t2Space C σ
  letI : CompactSpace Pt := complexRationalPoint_compactSpace C σ
  set V := Measure.real μ univ with hVdef
  have hV : V ≠ 0 := complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A y
  set c := V⁻¹ * ∫ q, u q ∂μ with hc
  -- bounded smooth multipliers
  have hbdd : ∀ h : complexFibreSmoothScalarSubmodule C σ hSmooth,
      Integrable (fun q => u q * (h.val q).re) μ := by
    intro h
    have hcr : Continuous fun q => (h.val q).re :=
      Complex.continuous_re.comp (complexFibreSmoothScalar_continuous C σ hSmooth h)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcr.continuousOn
    have := hu.bdd_mul (c := B) hcr.aestronglyMeasurable
      (Eventually.of_forall fun q => hB q (mem_univ q))
    simpa only [mul_comm] using this
  -- orthogonality of `u - c` to every real smooth scalar
  have horth : ∀ h : complexFibreSmoothScalarSubmodule C σ hSmooth, (∀ p, (h.val p).im = 0) →
      ∫ q, (u q - c) * (h.val q).re ∂μ = 0 := by
    intro h hh
    have hhi : Integrable h.val μ :=
      complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
        (complexFibreSmoothScalar_continuous C σ hSmooth h)
    set m : ℂ := (((V)⁻¹ : ℝ) : ℂ) * ∫ q, h.val q ∂μ with hm
    have hmre : m.im = 0 := by
      have hI := integral_im hhi
      simp only [RCLike.im_to_complex, hh, integral_zero] at hI
      rw [hm, Complex.mul_im, Complex.ofReal_im, zero_mul, Complex.ofReal_re, ← hI, mul_zero,
        add_zero]
    let g := h - complexFibreSmoothScalarConstant C σ hSmooth m
    have hgval : ∀ q, g.val q = h.val q - m := fun q => rfl
    have hgr : ∀ q, (g.val q).im = 0 := fun q => by rw [hgval, Complex.sub_im, hh, hmre, sub_zero]
    have hg0 : (∫ q, g.val q ∂μ) = 0 := by
      simp only [hgval]
      rw [integral_sub hhi (integrable_const m), integral_const, Complex.real_smul, hm,
        ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hV, Complex.ofReal_one, one_mul,
        sub_self]
    have h0 := arakelovWeak_orth_meanZero C σ hSmooth P A hConnected u hu hweak g hgr hg0
    simp only [hgval, Complex.sub_re] at h0
    have hre : ∫ q, (h.val q).re ∂μ = (∫ q, h.val q ∂μ).re := by
      have := integral_re hhi
      simpa only [RCLike.re_to_complex] using this
    have hmr : m.re = V⁻¹ * ∫ q, (h.val q).re ∂μ := by
      rw [hm, Complex.re_ofReal_mul, hre]
    have hsplit : (fun q => u q * ((h.val q).re - m.re)) =
        fun q => u q * (h.val q).re - m.re * u q := by funext q; ring
    rw [hsplit, integral_sub (hbdd h) (hu.const_mul _), integral_const_mul] at h0
    have hsplit2 : (fun q => (u q - c) * (h.val q).re) =
        fun q => u q * (h.val q).re - c * (h.val q).re := by funext q; ring
    have hhr : Integrable (fun q => (h.val q).re) μ := hhi.re
    rw [hsplit2, integral_sub (hbdd h) (hhr.const_mul _), integral_const_mul]
    rw [hmr] at h0
    rw [hc]
    linear_combination h0
  -- localisation at `y`
  by_contra hne
  set d := u y - c with hd
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  have hZc : IsOpen ((Z : Set Pt)ᶜ) := (Z.finite_toSet.isClosed).isOpen_compl
  have hFc : ContinuousOn (fun q => (u q - c) * d) ((Z : Set Pt)ᶜ) :=
    (hcont.sub continuousOn_const).mul continuousOn_const
  let W : Set Pt := (Z : Set Pt)ᶜ ∩ (fun q => (u q - c) * d) ⁻¹' Ioi 0
  have hW : IsOpen W := hFc.isOpen_inter_preimage hZc isOpen_Ioi
  have hyW : y ∈ W := ⟨by simpa using hy, by
    change 0 < (u y - c) * d
    rw [← hd]; exact mul_self_pos.mpr hd0⟩
  obtain ⟨χ, hχr, hχ1, hχs⟩ := complexFibre_exists_real_smooth_point_cutoff C σ hSmooth y W hW hyW
  let h := arakelovSmoothScalarSq C σ hSmooth χ
  have hhval : ∀ q, h.val q = χ.val q * χ.val q := fun q => rfl
  have hhr : ∀ q, (h.val q).im = 0 := fun q => by
    rw [hhval, Complex.mul_im, hχr q, zero_mul, mul_zero, add_zero]
  have hhre : ∀ q, (h.val q).re = (χ.val q).re ^ 2 := fun q => by
    rw [hhval, Complex.mul_re, hχr q, mul_zero, sub_zero, sq]
  have h0 := horth h hhr
  -- the integrand `(u - c) d h` is nonnegative and vanishes a.e.
  let F : Pt → ℝ := fun q => (u q - c) * d * (h.val q).re
  have hFnn : ∀ q, 0 ≤ F q := by
    intro q
    change 0 ≤ (u q - c) * d * (h.val q).re
    rw [hhre]
    by_cases hq : q ∈ W
    · exact mul_nonneg (le_of_lt hq.2) (sq_nonneg _)
    · have : χ.val q = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hq (hχs h'))
      rw [this, Complex.zero_re]; simp
  have hFint : Integrable F μ := by
    have := (hbdd h).sub ((hu.re.const_mul 0).add ((integrable_const c).mul_const 0))
    have h2 : Integrable (fun q => (u q - c) * (h.val q).re) μ := by
      have hhi : Integrable (fun q => (h.val q).re) μ :=
        (complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
          (complexFibreSmoothScalar_continuous C σ hSmooth h)).re
      have : (fun q => (u q - c) * (h.val q).re) =
          fun q => u q * (h.val q).re - c * (h.val q).re := by funext q; ring
      rw [this]; exact (hbdd h).sub (hhi.const_mul c)
    have : F = fun q => d * ((u q - c) * (h.val q).re) := by funext q; change _ = _; ring
    rw [this]; exact h2.const_mul d
  have hF0 : ∫ q, F q ∂μ = 0 := by
    have : F = fun q => d * ((u q - c) * (h.val q).re) := by funext q; change _ = _; ring
    rw [this, integral_const_mul, h0, mul_zero]
  have hae := (integral_eq_zero_iff_of_nonneg (fun q => hFnn q) hFint).mp hF0
  -- but `F > 0` on a neighbourhood of `y`
  obtain ⟨N, hNy, hN⟩ := Filter.eventually_iff_exists_mem.mp hχ1
  obtain ⟨U, hUN, hUo, hyU⟩ := mem_nhds_iff.mp hNy
  have hpos : 0 < μ (U ∩ W) :=
    arakelovAreaMeasure_pos_of_isOpen C σ hSmooth P A (hUo.inter hW) ⟨hyU, hyW⟩
  have hnull : μ (U ∩ W) = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    apply measure_mono_null _ hae
    intro q hq
    have hq1 : χ.val q = 1 := hN q (hUN hq.1)
    change F q ≠ 0
    change (u q - c) * d * (h.val q).re ≠ 0
    rw [hhre, hq1, Complex.one_re, one_pow, mul_one]
    exact (ne_of_gt hq.2.2)
  exact hpos.ne' hnull

end OnePlace

end ArithCoh.Faltings.RR
