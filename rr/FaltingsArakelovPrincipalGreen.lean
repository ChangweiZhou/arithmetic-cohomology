import FaltingsArakelovPrincipal
import RequestProject.Archimedean.ComplexFibreScalarRealMeanZeroCorrection
import RequestProject.Archimedean.ComplexFibreSmoothScalarBilinearGreen
import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacianGerm
import RequestProject.Archimedean.ComplexFibreGlobalAreaPositive

/-! # A02 (M5b), part 1: Green's expansion of `log |f|` — the constant step

Single complex fibre `X_σ`, any smooth area density `A`, `μ = μ_A`, `V = μ(X_σ)`.

* `arakelovAreaMeasure_pos_of_isOpen`: `μ` charges every nonempty open set.
* `arakelovSmoothScalar_eq_mean_of_laplacian_zero`: a real smooth scalar `s` with `Δ_F s = 0`
  is the constant `V⁻¹ ∫ s dμ` (solve `Δ_F t = s − mean` with the HEAD mean-zero solver, then
  `∫ (s − mean)² = ∫ (s − mean) Δ_F t = ∫ Δ_F(s − mean) t = 0`).
* `arakelovGreenLogNorm_integral`: `∫ Σ_P n_P log G(P, ·) dμ = 0` (mean-zero Green potential).
* `arakelovLogExpansion_of_local`: if `F = Σ_P n_P log G(P,·) + s` off a finite set, with `s`
  real smooth and `Δ_F s = 0`, then off that set `F = Σ_P n_P log G(P,·) + V⁻¹ ∫ F dμ`.

Multi-place consequence (`arakelovPrincipal_greenExpansion_pointwise`): Green's expansion
`log |f|_w = Σ_q ord_q(f) Σ_{x ∈ q_w} log G_w(x,·) − c_w(f)` off the points of `div f`, from the
named local Prop `ArakelovPrincipalLocalStructure` (the difference
`log |f|_w − Σ_q ord_q(f) Σ_x log G_w(x,·)` is a real smooth `Δ_F`-harmonic scalar off those
points). That Prop is the local analysis (`f = z^n u` in a chart, `n` the stalk order) and is not
proved here.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K]

section OnePlace
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovPrincipalGreenTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovPrincipalGreenMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovPrincipalGreenBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A

/-- `μ_A` charges every nonempty open set. -/
theorem arakelovAreaMeasure_pos_of_isOpen {U : Set Pt} (hU : IsOpen U) {p : Pt} (hpU : p ∈ U) :
    0 < μ U := by
  classical
  have hweight : ∃ i : P.frames, 0 < P.weight i p := by
    by_contra! h
    have hz : ∀ i, P.weight i p = 0 := fun i => le_antisymm (h i) (P.nonneg i p)
    have hone := P.sum_one p
    simp only [hz, Finset.sum_const_zero] at hone
    exact zero_ne_one hone
  obtain ⟨i, hi⟩ := hweight
  let φ := complexFibreLineFrameChart C σ hSmooth O i.val
  let d := complexFibreSupportedAreaDensity C σ hSmooth O P A i
  have hd : Continuous d := complexFibreSupportedAreaDensity_continuous C σ hSmooth O P A i
  have hp : p ∈ φ.source :=
    P.support i (subset_tsupport _ (Function.mem_support.mpr hi.ne'))
  have ht : φ p ∈ φ.target := φ.map_source hp
  have hchart : 0 < complexFibrePartitionChartWeight C σ hSmooth O P i (φ p) := by
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth O P i ht]
    change 0 < P.weight i (φ.symm (φ p))
    rw [φ.left_inv hp]
    exact hi
  have hdensity : 0 < d (φ p) := mul_pos hchart (A.positive i.val (φ p) ht)
  let W : Set ℂ := (φ.target ∩ φ.symm ⁻¹' U) ∩ {z | 0 < d z}
  have hWo : IsOpen W :=
    (φ.symm.continuousOn.isOpen_inter_preimage φ.open_target hU).inter
      (isOpen_lt continuous_const hd)
  have hzW : φ p ∈ W := ⟨⟨ht, by change φ.symm (φ p) ∈ U; rw [φ.left_inv hp]; exact hpU⟩,
    hdensity⟩
  have hvol : 0 < volume W := hWo.measure_pos volume ⟨_, hzW⟩
  have hWt : W ⊆ φ.target := fun z hz => hz.1.1
  have hmeas : Measurable fun z => ENNReal.ofReal (d z) := hd.measurable.ennreal_ofReal
  have hν : 0 < complexFibreChartAreaMeasure C σ hSmooth O P A i W := by
    unfold complexFibreChartAreaMeasure
    rw [withDensity_apply _ hWo.measurableSet, Measure.restrict_restrict hWo.measurableSet,
      Set.inter_eq_left.mpr hWt, lintegral_pos_iff_support hmeas,
      Measure.restrict_apply (measurableSet_support hmeas)]
    refine hvol.trans_le (measure_mono fun z hz => ⟨?_, hz⟩)
    exact (ENNReal.ofReal_pos.mpr hz.2).ne'
  have hsub : W ⊆ φ.symm ⁻¹' U := fun z hz => hz.1.2
  have hmap : 0 < Measure.map φ.symm (complexFibreChartAreaMeasure C σ hSmooth O P A i) U := by
    rw [Measure.map_apply_of_aemeasurable
      (complexFibreChartAreaInverse_aemeasurable C σ hSmooth O P A i) hU.measurableSet]
    exact hν.trans_le (measure_mono hsub)
  unfold complexFibreGlobalAreaMeasure
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  exact hmap.trans_le (Finset.single_le_sum
    (f := fun j : P.frames => Measure.map (complexFibreLineFrameChart C σ hSmooth O j.val).symm
      (complexFibreChartAreaMeasure C σ hSmooth O P A j) U)
    (fun j _ => zero_le _) (Finset.mem_univ i))

/-- A continuous function vanishing `μ`-a.e. vanishes everywhere. -/
theorem arakelov_eq_zero_of_ae {g : Pt → ℂ} (hg : Continuous g) (h : g =ᵐ[μ] 0) (p : Pt) :
    g p = 0 := by
  by_contra hp
  have hU : IsOpen {q | g q ≠ 0} := isOpen_ne_fun hg continuous_const
  have hpos := arakelovAreaMeasure_pos_of_isOpen C σ hSmooth P A hU (p := p) hp
  rw [Filter.EventuallyEq, ae_iff] at h
  exact hpos.ne' (by simpa using h)

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

include hConnected in
/-- **Harmonic ⇒ constant.** A real smooth scalar with `Δ_F s = 0` is the constant
`V⁻¹ ∫ s dμ`. -/
theorem arakelovSmoothScalar_eq_mean_of_laplacian_zero
    (s : complexFibreSmoothScalarSubmodule C σ hSmooth) (hs : ∀ p, (s.val p).im = 0)
    (hΔ : LF s = 0) (p : Pt) :
    s.val p = (((Measure.real μ univ)⁻¹ : ℝ) : ℂ) * ∫ q, s.val q ∂μ := by
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  have hsi : Integrable s.val μ :=
    complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
      (complexFibreSmoothScalar_continuous C σ hSmooth s)
  set m : ℂ := (((Measure.real μ univ)⁻¹ : ℝ) : ℂ) * ∫ q, s.val q ∂μ with hm
  have hV : (Measure.real μ univ) ≠ 0 :=
    complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A p
  have hmim : m.im = 0 := by
    have hI : (∫ q, s.val q ∂μ).im = 0 := by
      have h := integral_im hsi
      simp only [RCLike.im_to_complex, hs, integral_zero] at h
      exact h.symm
    rw [hm, Complex.mul_im, Complex.ofReal_im, zero_mul, Complex.ofReal_re, hI, mul_zero,
      add_zero]
  let g := s - complexFibreSmoothScalarConstant C σ hSmooth m
  have hgval : ∀ q, g.val q = s.val q - m := fun q => rfl
  have hgr : ∀ q, (g.val q).im = 0 := fun q => by
    rw [hgval, Complex.sub_im, hs, hmim, sub_zero]
  have hg0 : (∫ q, g.val q ∂μ) = 0 := by
    simp only [hgval]
    rw [integral_sub hsi (integrable_const m), integral_const, Complex.real_smul, hm,
      ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hV, Complex.ofReal_one, one_mul,
      sub_self]
  obtain ⟨v, hvr, hv, -, -⟩ :=
    complexFibreScalar_exists_real_smooth_meanZero_solution C σ hSmooth P A hConnected g hgr hg0
  have hLv : ∀ q, (LF v).val q = (2 / (Real.pi : ℂ)) * g.val q := by
    intro q
    change ((2 / (Real.pi : ℂ)) • complexFibreSmoothScalarLaplacian C σ hSmooth A v).val q = _
    rw [hv]
    rfl
  have hLg : LF g = 0 := by
    rw [complexFibreSmoothScalarFaltingsLaplacian_sub_constant, hΔ]
  have hbil := complexFibreSmoothScalarFaltingsLaplacian_real_bilinear C σ hSmooth P A g v hgr
    (by intro q; rw [hLg]; rfl)
  rw [hLg] at hbil
  simp only [Submodule.coe_zero, Pi.zero_apply, zero_mul, integral_zero, hLv] at hbil
  have hpi : (2 / (Real.pi : ℂ)) ≠ 0 := div_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hbil' : (∫ q, g.val q * g.val q ∂μ) = 0 := by
    have h2 : (fun q => g.val q * ((2 / (Real.pi : ℂ)) * g.val q)) =
        fun q => (2 / (Real.pi : ℂ)) * (g.val q * g.val q) := by
      funext q; ring
    rw [h2, integral_const_mul] at hbil
    exact (mul_eq_zero.mp hbil).resolve_left hpi
  -- `∫ g² = 0`
  have hgc : Continuous g.val := complexFibreSmoothScalar_continuous C σ hSmooth g
  have hsq : ∀ q, g.val q * g.val q = (((g.val q).re ^ 2 : ℝ) : ℂ) := by
    intro q
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hgr q, sq]
  simp only [hsq, integral_complex_ofReal, Complex.ofReal_eq_zero] at hbil'
  have hbil := hbil'
  have hnn : 0 ≤ᵐ[μ] fun q => (g.val q).re ^ 2 := Filter.Eventually.of_forall fun q => sq_nonneg _
  have hint : Integrable (fun q => (g.val q).re ^ 2) μ :=
    ((Complex.continuous_re.comp hgc).pow 2).integrable_of_hasCompactSupport (by
      letI := complexRationalPoint_compactSpace C σ
      exact HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hbil
  have hz : g.val =ᵐ[μ] 0 := by
    filter_upwards [hae] with q hq
    have hre : (g.val q).re = 0 := by simpa using hq
    exact Complex.ext hre (hgr q)
  have h0 := arakelov_eq_zero_of_ae C σ hSmooth P A hgc hz p
  rw [hgval, sub_eq_zero] at h0
  exact h0

local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected

/-- `∫ log G(x, ·) dμ = 0`. -/
theorem arakelovLogGreen_integrable_and_integral (x : Pt) :
    Integrable (fun q => Real.log (GA x q)) μ ∧ ∫ q, Real.log (GA x q) ∂μ = 0 := by
  have hnull : ∀ᵐ q ∂μ, q ≠ x := by
    rw [ae_iff]
    simpa using arakelovGlobalAreaMeasure_singleton C σ hSmooth P A x
  have hae : (fun q => Real.log (GA x q)) =ᵐ[μ]
      fun q => -(complexFibreNormalizedLogPotential C σ hSmooth P A hConnected x q).re := by
    filter_upwards [hnull] with q hq
    rw [complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected x q hq, Real.log_exp]
  have hi := complexFibreNormalizedLogPotential_integrable C σ hSmooth P A hConnected x
  refine ⟨(hi.re.neg).congr hae.symm, ?_⟩
  have hre := integral_re hi
  simp only [RCLike.re_to_complex] at hre
  rw [integral_congr_ae hae, integral_neg, hre,
    complexFibreNormalizedLogPotential_integral C σ hSmooth P A hConnected x, Complex.zero_re,
    neg_zero]

/-- `∫ Σ_P n_P log G(P,·) dμ = 0`. -/
theorem arakelovGreenLogNorm_integrable_and_integral (D : Pt →₀ ℤ) :
    Integrable (arakelovGreenLogNorm C σ hSmooth P A hConnected D) μ ∧
      ∫ q, arakelovGreenLogNorm C σ hSmooth P A hConnected D q ∂μ = 0 := by
  have hfun : arakelovGreenLogNorm C σ hSmooth P A hConnected D =
      fun q => ∑ x ∈ D.support, (D x : ℝ) * Real.log (GA x q) := by
    funext q; rfl
  have hint : ∀ x ∈ D.support, Integrable (fun q => (D x : ℝ) * Real.log (GA x q)) μ :=
    fun x _ => (arakelovLogGreen_integrable_and_integral C σ hSmooth P A hConnected x).1.const_mul _
  rw [hfun]
  refine ⟨integrable_finset_sum _ hint, ?_⟩
  rw [integral_finset_sum _ hint]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [integral_const_mul, (arakelovLogGreen_integrable_and_integral C σ hSmooth P A hConnected x).2,
    mul_zero]

/-- **Green's expansion from the local structure.** If `F = Σ_P n_P log G(P,·) + s` off a finite
set `Z`, with `s` real smooth and `Δ_F s = 0`, then `F = Σ_P n_P log G(P,·) + V⁻¹ ∫ F dμ` off `Z`. -/
theorem arakelovLogExpansion_of_local (F : Pt → ℝ) (D : Pt →₀ ℤ) (Z : Finset Pt)
    (s : complexFibreSmoothScalarSubmodule C σ hSmooth) (hs : ∀ p, (s.val p).im = 0)
    (hΔ : LF s = 0)
    (hF : ∀ y ∉ Z, F y = arakelovGreenLogNorm C σ hSmooth P A hConnected D y + (s.val y).re)
    (y : Pt) (hy : y ∉ Z) :
    F y = arakelovGreenLogNorm C σ hSmooth P A hConnected D y +
      (Measure.real μ univ)⁻¹ * ∫ q, F q ∂μ := by
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  have hsi : Integrable s.val μ :=
    complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
      (complexFibreSmoothScalar_continuous C σ hSmooth s)
  haveI : NoAtoms μ := ⟨arakelovGlobalAreaMeasure_singleton C σ hSmooth P A⟩
  have hZ : ∀ᵐ q ∂μ, q ∉ Z := by
    rw [ae_iff]
    simp only [not_not]
    exact Z.finite_toSet.measure_zero μ
  have hFae : F =ᵐ[μ] fun q =>
      arakelovGreenLogNorm C σ hSmooth P A hConnected D q + (s.val q).re := by
    filter_upwards [hZ] with q hq
    exact hF q hq
  have hGL := arakelovGreenLogNorm_integrable_and_integral C σ hSmooth P A hConnected D
  have hint : (∫ q, F q ∂μ) = (∫ q, s.val q ∂μ).re := by
    have hre := integral_re hsi
    simp only [RCLike.re_to_complex] at hre
    have hsr : Integrable (fun q => (s.val q).re) μ := hsi.re
    rw [integral_congr_ae hFae, integral_add hGL.1 hsr, hGL.2, zero_add, hre]
  rw [hF y hy, hint, arakelovSmoothScalar_eq_mean_of_laplacian_zero C σ hSmooth P A hConnected
    s hs hΔ y, Complex.re_ofReal_mul]

end OnePlace

end ArithCoh.Faltings.RR
