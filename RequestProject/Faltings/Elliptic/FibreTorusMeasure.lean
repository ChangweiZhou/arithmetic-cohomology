module

public import RequestProject.Faltings.Elliptic.FibreGreenChartLaplacian
public import RequestProject.Faltings.Elliptic.ModularEigenMeasure
public import RequestProject.Archimedean.ComplexFibreLineL2SmoothReconstruction
public import RequestProject.Analysis.LaplacianHolomorphicComp
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Uniformization data of an elliptic fibre and the area measure (item 6 of M20b/M20d)

`FaltingsEllipticFibreUniformization` collects what M20d must construct for an elliptic complex
fibre `X_σ`: a continuous surjection `coord : ℂ → X_σ(ℂ)` with fibres the cosets of `⟨1, τ⟩`, which
is holomorphic in every frame chart (`chart_analytic`), and under which the area density `A` is
flat: `A_i(φ_i(coord u)) · |(φ_i ∘ coord)'(u)|² = c` (`flat`; `c = 1/b` is `A = μ_Ar`).

Main result (`FaltingsEllipticFibreUniformization.areaMeasure_eq`): for every translate
`D_z = z + {s + tτ : s, t ∈ (0, 1]}` of the fundamental parallelogram,

`μ_A = coord_* (c · Lebesgue|_{D_z})`,

proved chart by chart (`complexFibreGlobalAreaMeasure_lintegral`) with the holomorphic change of
variables `u ↦ φ_k(coord u)` on `D_z ∩ coord⁻¹(source_k)` (Jacobian `|T'|²`) and `Σ_k P_k = 1`.
Consequences: `V = μ_A(X) = c · b` and `∫ f dμ_A = c ∫_{D_z} f ∘ coord`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology ContDiff ENNReal

namespace ArithCoh.Faltings.Elliptic

/-! ### Torus coordinates and fundamental domains -/

/-- The coordinates `u = S(u) + T(u) τ`. -/
def faltingsEllipticCoordS (τ u : ℂ) : ℝ := u.re - u.im * τ.re / τ.im
def faltingsEllipticCoordT (τ u : ℂ) : ℝ := u.im / τ.im

theorem faltingsEllipticCoord_decomp {τ : ℂ} (hτ : τ.im ≠ 0) (u : ℂ) :
    u = (faltingsEllipticCoordS τ u : ℂ) + (faltingsEllipticCoordT τ u : ℂ) * τ := by
  apply Complex.ext <;> simp [faltingsEllipticCoordS, faltingsEllipticCoordT] <;> field_simp <;>
    ring

theorem faltingsEllipticCoordS_real_add {τ : ℂ} (hτ : τ.im ≠ 0) (s t : ℝ) :
    faltingsEllipticCoordS τ ((s : ℂ) + t * τ) = s := by
  simp [faltingsEllipticCoordS]; field_simp; ring

theorem faltingsEllipticCoordT_real_add {τ : ℂ} (hτ : τ.im ≠ 0) (s t : ℝ) :
    faltingsEllipticCoordT τ ((s : ℂ) + t * τ) = t := by
  simp [faltingsEllipticCoordT]; field_simp

theorem faltingsEllipticCoord_continuous (τ : ℂ) :
    Continuous (faltingsEllipticCoordS τ) ∧ Continuous (faltingsEllipticCoordT τ) := by
  exact ⟨by unfold faltingsEllipticCoordS; fun_prop, by unfold faltingsEllipticCoordT; fun_prop⟩

/-- The fundamental domain `D_z = z + {s + tτ : s, t ∈ (0,1]}`. -/
def faltingsEllipticFundDomain (τ z : ℂ) : Set ℂ :=
  {u | faltingsEllipticCoordS τ (u - z) ∈ Ioc (0 : ℝ) 1 ∧
    faltingsEllipticCoordT τ (u - z) ∈ Ioc (0 : ℝ) 1}

theorem faltingsEllipticFundDomain_measurableSet (τ z : ℂ) :
    MeasurableSet (faltingsEllipticFundDomain τ z) := by
  obtain ⟨hS, hT⟩ := faltingsEllipticCoord_continuous τ
  exact ((hS.comp (continuous_sub_right z)).measurable measurableSet_Ioc).inter
    ((hT.comp (continuous_sub_right z)).measurable measurableSet_Ioc)

theorem faltingsEllipticFundDomain_exists {τ : ℂ} (hτ : τ.im ≠ 0) (z w : ℂ) :
    ∃ u ∈ faltingsEllipticFundDomain τ z, ∃ j k : ℤ, w = u + (j + k * τ) := by
  set s₀ := faltingsEllipticCoordS τ (w - z)
  set t₀ := faltingsEllipticCoordT τ (w - z)
  have hs := toIocMod_mem_Ioc one_pos (0 : ℝ) s₀
  have ht := toIocMod_mem_Ioc one_pos (0 : ℝ) t₀
  have hs' := toIocMod_add_toIocDiv_zsmul one_pos (0 : ℝ) s₀
  have ht' := toIocMod_add_toIocDiv_zsmul one_pos (0 : ℝ) t₀
  set s := toIocMod one_pos (0 : ℝ) s₀
  set t := toIocMod one_pos (0 : ℝ) t₀
  set j := toIocDiv one_pos (0 : ℝ) s₀
  set k := toIocDiv one_pos (0 : ℝ) t₀
  simp only [zero_add, zsmul_eq_mul, mul_one] at hs ht hs' ht'
  refine ⟨z + ((s : ℂ) + t * τ), ?_, j, k, ?_⟩
  · simp only [faltingsEllipticFundDomain, mem_setOf_eq, add_sub_cancel_left,
      faltingsEllipticCoordS_real_add hτ, faltingsEllipticCoordT_real_add hτ]
    exact ⟨hs, ht⟩
  · have hw : w - z = (s₀ : ℂ) + (t₀ : ℂ) * τ := faltingsEllipticCoord_decomp hτ (w - z)
    rw [← hs', ← ht'] at hw
    push_cast at hw
    linear_combination hw

theorem faltingsEllipticFundDomain_unique {τ : ℂ} (hτ : τ.im ≠ 0) {z u u' : ℂ}
    (hu : u ∈ faltingsEllipticFundDomain τ z) (hu' : u' ∈ faltingsEllipticFundDomain τ z)
    {j k : ℤ} (h : u - u' = j + k * τ) : u = u' := by
  have hdu := faltingsEllipticCoord_decomp hτ (u - z)
  have hdu' := faltingsEllipticCoord_decomp hτ (u' - z)
  set s := faltingsEllipticCoordS τ (u - z)
  set t := faltingsEllipticCoordT τ (u - z)
  set s' := faltingsEllipticCoordS τ (u' - z)
  set t' := faltingsEllipticCoordT τ (u' - z)
  have hdiff : ((s - s' - j : ℝ) : ℂ) + ((t - t' - k : ℝ) : ℂ) * τ = 0 := by
    push_cast; linear_combination -hdu + hdu' + h
  have him := congrArg Complex.im hdiff
  simp at him
  have ht : t - t' - k = 0 := by
    rcases him with h1 | h1
    · exact h1
    · exact absurd h1 hτ
  rw [ht] at hdiff
  simp at hdiff
  have hs : s - s' - j = 0 := by exact_mod_cast hdiff
  have hk' : k = 0 := by
    have h1 : -1 < t - t' := by linarith [hu.2.1, hu'.2.2]
    have h2 : t - t' < 1 := by linarith [hu.2.2, hu'.2.1]
    have : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith)
    have : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega
  have hj' : j = 0 := by
    have h1 : -1 < s - s' := by linarith [hu.1.1, hu'.1.2]
    have h2 : s - s' < 1 := by linarith [hu.1.2, hu'.1.1]
    have : (-1 : ℤ) < j := by exact_mod_cast (show (-1 : ℝ) < j by linarith)
    have : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
    omega
  subst hj' hk'
  simpa [sub_eq_zero] using h

/-- `D_0` is the parallelogram of `ModularEigenMeasure.lean`. -/
theorem faltingsEllipticFundDomain_zero {τ : ℂ} (hτ : τ.im ≠ 0) :
    faltingsEllipticFundDomain τ 0 = faltingsEllipticParallelogram τ := by
  ext u
  simp only [faltingsEllipticFundDomain, sub_zero, mem_setOf_eq, faltingsEllipticParallelogram,
    faltingsEllipticUnitSquare, mem_image]
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨Complex.measurableEquivPi.symm ![faltingsEllipticCoordS τ u,
      faltingsEllipticCoordT τ u], ⟨_, ?_, rfl⟩, ?_⟩
    · intro i _
      fin_cases i
      · exact hs
      · exact ht
    · rw [faltingsEllipticPeriodMap_apply, Complex.measurableEquivPi_symm_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      conv_rhs => rw [faltingsEllipticCoord_decomp hτ u]
      simp
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    rw [faltingsEllipticPeriodMap_apply, Complex.measurableEquivPi_symm_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    rw [faltingsEllipticCoordS_real_add hτ, faltingsEllipticCoordT_real_add hτ]
    exact ⟨hx 0 (mem_univ _), hx 1 (mem_univ _)⟩

/-- Translation: `∫_{D_z} f = ∫_{D_0} f(z + ·)`. -/
theorem faltingsEllipticFundDomain_setIntegral_translate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (τ z : ℂ) (f : ℂ → E) :
    ∫ u in faltingsEllipticFundDomain τ z, f u = ∫ v in faltingsEllipticFundDomain τ 0, f (z + v) := by
  have h := (measurePreserving_add_left (volume : Measure ℂ) z).setIntegral_preimage_emb
    (measurableEmbedding_addLeft z) f (faltingsEllipticFundDomain τ z)
  rw [← h]
  congr 1
  ext v
  simp [faltingsEllipticFundDomain]

theorem faltingsEllipticFundDomain_volume {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    (volume (faltingsEllipticFundDomain τ z)).toReal = τ.im := by
  have h1 : volume (faltingsEllipticFundDomain τ z) = volume (faltingsEllipticFundDomain τ 0) := by
    have := (measurePreserving_add_left (volume : Measure ℂ) z).measure_preimage
      (faltingsEllipticFundDomain_measurableSet τ z).nullMeasurableSet
    rw [← this]
    congr 1
    ext v; simp [faltingsEllipticFundDomain]
  rw [h1, faltingsEllipticFundDomain_zero hτ.ne']
  have h := faltingsElliptic_integral_parallelogram hτ (fun _ => (1 : ℂ))
  haveI := ArithCoh.Theta.isProbabilityMeasure_cubeMeasure (ι := Fin 2)
  have hre := congrArg Complex.re h
  simp [Measure.real] at hre
  have hb : τ.im ≠ 0 := hτ.ne'
  field_simp at hre
  linarith

/-! ### The real derivative of a holomorphic map and its Jacobian -/

theorem faltingsElliptic_hasFDerivAt_real {F : ℂ → ℂ} {u : ℂ} (h : DifferentiableAt ℂ F u) :
    HasFDerivAt F (ContinuousLinearMap.mul ℝ ℂ (deriv F u)) u := by
  have h1 := h.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  convert h1 using 1
  ext v
  simp [mul_comm]

theorem faltingsElliptic_det_mul (a : ℂ) :
    (ContinuousLinearMap.mul ℝ ℂ a).det = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    Complex.sq_norm, Complex.normSq_apply]

/-! ### Uniformization data -/

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance fibreTorusMeasureTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance fibreTorusMeasureMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance fibreTorusMeasureBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- **Uniformization data of an elliptic complex fibre** (to be constructed in M20d):
`coord : ℂ → X_σ(ℂ)`, holomorphic in the frame charts, with kernel `⟨1, τ⟩`, under which the area
density `A` is the flat density `c · dx dy` (`c = 1/b` for `A = μ_Ar`). -/
structure FaltingsEllipticFibreUniformization
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)) where
  τ : ℂ
  im_pos : 0 < τ.im
  coord : ℂ → ComplexRationalPoint C σ
  coord_continuous : Continuous coord
  coord_surjective : Function.Surjective coord
  coord_eq_iff : ∀ z w, coord z = coord w ↔ ∃ j k : ℤ, z - w = j + k * τ
  chart_analytic : ∀ (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (u : ℂ), coord u ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).source →
    AnalyticAt ℂ (fun v => complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i (coord v)) u
  density : ℝ
  density_pos : 0 < density
  flat : ∀ (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (u : ℂ), coord u ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).source →
    A.weight i (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
        (coord u)) *
      ‖deriv (fun v => complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) i (coord v)) u‖ ^ 2 = density

namespace FaltingsEllipticFibreUniformization

variable {C σ hSmooth}
variable {A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)}
  (U : FaltingsEllipticFibreUniformization C σ hSmooth A)

theorem coord_measurable : Measurable U.coord := U.coord_continuous.measurable

theorem coord_lattice (z : ℂ) (j k : ℤ) : U.coord (z + (j + k * U.τ)) = U.coord z :=
  (U.coord_eq_iff _ _).2 ⟨j, k, by ring⟩

/-- Chart-wise change of variables on `D_z ∩ coord⁻¹(source_k)`. -/
theorem chart_lintegral (z : ℂ)
    (k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (g : ℂ → ℝ≥0∞) (hg : ∀ x, x ∉ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) k).target → g x = 0) :
    ∫⁻ x, g x = ∫⁻ u in faltingsEllipticFundDomain U.τ z ∩ U.coord ⁻¹'
        (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).source,
      ENNReal.ofReal (‖deriv (fun v => complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) k (U.coord v)) u‖ ^ 2) *
        g (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k
          (U.coord u)) := by
  set φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k
  set S := faltingsEllipticFundDomain U.τ z ∩ U.coord ⁻¹' φ.source
  set T : ℂ → ℂ := fun v => φ (U.coord v)
  have hτ := U.im_pos.ne'
  have hS : MeasurableSet S := (faltingsEllipticFundDomain_measurableSet _ _).inter
    (φ.open_source.preimage U.coord_continuous).measurableSet
  have hTd : ∀ u ∈ S, HasFDerivWithinAt T (ContinuousLinearMap.mul ℝ ℂ (deriv T u)) S u :=
    fun u hu => (faltingsElliptic_hasFDerivAt_real
      (U.chart_analytic k u hu.2).differentiableAt).hasFDerivWithinAt
  have hinj : InjOn T S := by
    intro u hu u' hu' h
    have h1 : U.coord u = U.coord u' := φ.injOn hu.2 hu'.2 h
    obtain ⟨j, k', hjk⟩ := (U.coord_eq_iff u u').1 h1
    exact faltingsEllipticFundDomain_unique hτ hu.1 hu'.1 hjk
  have himg : T '' S = φ.target := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩; exact φ.map_source hu.2
    · intro hx
      obtain ⟨w, hw⟩ := U.coord_surjective (φ.symm x)
      obtain ⟨u, hu, j, k', rfl⟩ := faltingsEllipticFundDomain_exists hτ z w
      have hcu : U.coord u = φ.symm x := by rw [← hw, U.coord_lattice]
      refine ⟨u, ⟨hu, ?_⟩, ?_⟩
      · show U.coord u ∈ φ.source; rw [hcu]; exact φ.map_target hx
      · show φ (U.coord u) = x; rw [hcu, φ.right_inv hx]
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hTd hinj g
  rw [himg] at hcv
  have hsupp : ∫⁻ x, g x = ∫⁻ x in φ.target, g x := by
    rw [← lintegral_indicator φ.open_target.measurableSet]
    congr 1
    funext x
    by_cases hx : x ∈ φ.target
    · simp [hx]
    · simp [hx, hg x hx]
  rw [hsupp, hcv]
  refine setLIntegral_congr_fun hS fun u _ => ?_
  rw [faltingsElliptic_det_mul, abs_of_nonneg (by positivity)]

/-- **Item 6**: `∫⁻ F dμ_A = ∫⁻_{D_z} c · F ∘ coord`. -/
theorem lintegral_areaMeasure
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (z : ℂ) (F : ComplexRationalPoint C σ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ p, F p ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
      = ∫⁻ u in faltingsEllipticFundDomain U.τ z,
          ENNReal.ofReal U.density * F (U.coord u) := by
  classical
  rw [complexFibreGlobalAreaMeasure_lintegral C σ hSmooth _ P A F hF]
  have hD := faltingsEllipticFundDomain_measurableSet U.τ z
  have hframe : ∀ k : P.frames,
      ∫⁻ x, ENNReal.ofReal (complexFibrePartitionChartWeight C σ hSmooth _ P k x * A.weight k.val x)
          * F ((complexFibreLineFrameChart C σ hSmooth _ k.val).symm x) =
        ∫⁻ u in faltingsEllipticFundDomain U.τ z,
          ENNReal.ofReal (P.weight k (U.coord u) * U.density) * F (U.coord u) := by
    intro k
    set φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k.val
    rw [U.chart_lintegral z k.val _ (fun x hx => by
      simp [complexFibrePartitionChartWeight, hx])]
    have hS : MeasurableSet (faltingsEllipticFundDomain U.τ z ∩ U.coord ⁻¹' φ.source) :=
      hD.inter (φ.open_source.preimage U.coord_continuous).measurableSet
    have hind : ∫⁻ u in faltingsEllipticFundDomain U.τ z ∩ U.coord ⁻¹' φ.source,
          ENNReal.ofReal (P.weight k (U.coord u) * U.density) * F (U.coord u) =
        ∫⁻ u in faltingsEllipticFundDomain U.τ z,
          ENNReal.ofReal (P.weight k (U.coord u) * U.density) * F (U.coord u) := by
      rw [← lintegral_indicator hS, ← lintegral_indicator hD]
      congr 1
      funext u
      by_cases hu : u ∈ faltingsEllipticFundDomain U.τ z
      · by_cases hs : U.coord u ∈ φ.source
        · simp [indicator, hu, hs]
        · have hw : P.weight k (U.coord u) = 0 := by
            by_contra hw
            exact hs (P.support k (subset_tsupport _ (Function.mem_support.mpr hw)))
          simp [indicator, hu, hs, hw]
      · simp [indicator, hu]
    rw [← hind]
    refine setLIntegral_congr_fun hS fun u hu => ?_
    have hsrc : U.coord u ∈ φ.source := hu.2
    have htg : φ (U.coord u) ∈ φ.target := φ.map_source hsrc
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth _ P k htg, φ.left_inv hsrc,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [← U.flat k.val u hsrc]
    ring
  rw [Finset.sum_congr rfl fun k _ => hframe k]
  have hmeas : ∀ k : P.frames, AEMeasurable (fun u => ENNReal.ofReal (P.weight k (U.coord u) *
      U.density) * F (U.coord u)) (volume.restrict (faltingsEllipticFundDomain U.τ z)) := by
    intro k
    exact ((((complexFibrePartitionWeight_continuous C σ hSmooth _ P k).comp
      U.coord_continuous).mul continuous_const).measurable.ennreal_ofReal.mul
        (hF.comp U.coord_measurable)).aemeasurable
  rw [← lintegral_finset_sum' _ fun k _ => hmeas k]
  congr 1
  funext u
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun k _ =>
    mul_nonneg (P.nonneg k _) U.density_pos.le, ← Finset.sum_mul, P.sum_one, one_mul]

/-- **Item 6**: `μ_A = coord_* (c · Lebesgue|_{D_z})`. -/
theorem areaMeasure_eq
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (z : ℂ) :
    complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A =
      Measure.map U.coord
        (ENNReal.ofReal U.density • volume.restrict (faltingsEllipticFundDomain U.τ z)) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [U.lintegral_areaMeasure P z F hF, lintegral_map hF U.coord_measurable,
    lintegral_smul_measure, smul_eq_mul]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- `V = μ_A(X) = c · b`. -/
theorem area_eq
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)) :
    faltingsEllipticFibreArea C σ hSmooth P A = U.density * U.τ.im := by
  unfold faltingsEllipticFibreArea
  rw [U.areaMeasure_eq P 0, Measure.real, Measure.map_apply U.coord_measurable MeasurableSet.univ,
    preimage_univ, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal U.density_pos.le,
    faltingsEllipticFundDomain_volume U.im_pos]

/-- `∫ f dμ_A = c ∫_{D_z} f ∘ coord`. -/
theorem integral_areaMeasure
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (z : ℂ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ComplexRationalPoint C σ → E)
    (hf : AEStronglyMeasurable f
      (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) :
    ∫ p, f p ∂complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
      = U.density • ∫ u in faltingsEllipticFundDomain U.τ z, f (U.coord u) := by
  rw [U.areaMeasure_eq P z] at hf ⊢
  rw [integral_map U.coord_measurable.aemeasurable hf, integral_smul_measure,
    ENNReal.toReal_ofReal U.density_pos.le]

end FaltingsEllipticFibreUniformization

end ArithCoh.Faltings.Elliptic
