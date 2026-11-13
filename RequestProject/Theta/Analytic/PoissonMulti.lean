module

public import RequestProject.Theta.Analytic.ThetaMetricIntegral
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Poisson summation on `ℤ^ι` (auxiliary for the theta inversion formula, D01)

Mathlib has multivariate Fourier series on `UnitAddTorus ι` (`hasSum_mFourier_series_apply_of_summable`)
but Poisson summation only in dimension one. We deduce the multivariate version:

* `torusProj : (ι → ℝ) → UnitAddTorus ι` (an open quotient map), `torusLift` of a continuous
  `ℤ^ι`-periodic function, `integral_torus_eq_cube` (Haar measure ↔ unit cube);
* `integral_periodize_mul_fourierChar`: the Fourier coefficients of the periodisation
  `P(x) = Σₙ f(x+n)` are the Fourier transform values `f̂(k)`;
* **`tsum_eq_tsum_fourierTransform`**: if `f` is continuous and integrable, its periodisation is
  continuous and `f̂` is summable, then `Σₙ f(n) = Σₖ f̂(k)`, where
  `f̂(k) = ∫ f(x) e^{-2πi k·x} dx`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set UnitAddTorus
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The projection `ℝ^ι → (ℝ/ℤ)^ι`. -/
def torusProj (x : ι → ℝ) : UnitAddTorus ι := fun i => ((x i : ℝ) : UnitAddCircle)

theorem isOpenQuotientMap_torusProj : IsOpenQuotientMap (torusProj (ι := ι)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

theorem continuous_torusProj : Continuous (torusProj (ι := ι)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)

/-- `torusProj` as a continuous map. -/
def torusProjC : C(ι → ℝ, UnitAddTorus ι) := ⟨torusProj, continuous_torusProj⟩

theorem isQuotientMap_torusProjC : Topology.IsQuotientMap (torusProjC (ι := ι)) :=
  isOpenQuotientMap_torusProj.isQuotientMap

theorem torusProj_eq_iff (x y : ι → ℝ) :
    torusProj x = torusProj y ↔ ∃ n : ι → ℤ, y = intRVec n + x := by
  constructor
  · intro h
    have : ∀ i, ∃ k : ℤ, y i = k + x i := fun i => by
      have hi := congrFun h i
      simp only [torusProj] at hi
      obtain ⟨k, hk⟩ := (QuotientAddGroup.eq.1 hi.symm)
      refine ⟨-k, ?_⟩
      have : (k : ℝ) • (1 : ℝ) = -y i + x i := by simpa using hk
      simp at this
      push_cast; linarith
    choose n hn using this
    exact ⟨n, funext fun i => by simp [hn i, intRVec]⟩
  · rintro ⟨n, rfl⟩
    funext i
    simp only [torusProj, Pi.add_apply, intRVec]
    rw [QuotientAddGroup.mk_add]
    simp

theorem torusProj_factors (P : (ι → ℝ) → ℂ) (hP : Continuous P)
    (hper : ∀ x (n : ι → ℤ), P (intRVec n + x) = P x) :
    Function.FactorsThrough (⇑(⟨P, hP⟩ : C(ι → ℝ, ℂ))) (⇑(torusProjC (ι := ι))) :=
  fun x y hxy => by
    obtain ⟨n, rfl⟩ := (torusProj_eq_iff x y).1 hxy
    exact (hper x n).symm

/-- A continuous `ℤ^ι`-periodic function as a continuous function on the torus. -/
def torusLift (P : (ι → ℝ) → ℂ) (hP : Continuous P)
    (hper : ∀ x (n : ι → ℤ), P (intRVec n + x) = P x) : C(UnitAddTorus ι, ℂ) :=
  isQuotientMap_torusProjC.lift ⟨P, hP⟩ (torusProj_factors P hP hper)

theorem torusLift_proj (P : (ι → ℝ) → ℂ) (hP : Continuous P)
    (hper : ∀ x (n : ι → ℤ), P (intRVec n + x) = P x) (x : ι → ℝ) :
    torusLift P hP hper (torusProj x) = P x :=
  DFunLike.congr_fun (isQuotientMap_torusProjC.lift_comp ⟨P, hP⟩
    (torusProj_factors P hP hper)) x

theorem mFourier_torusProj (k : ι → ℤ) (x : ι → ℝ) :
    mFourier k (torusProj x) = fourierChar k x := by
  simp only [mFourier, ContinuousMap.coe_mk, torusProj, fourier_coe_apply, fourierChar]
  rw [← Complex.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem map_torusProj_cube :
    (cubeMeasure ι).map torusProj = Measure.pi fun _ : ι => AddCircle.haarAddCircle (T := 1) := by
  rw [cubeMeasure]
  have hm : AEMeasurable ((↑) : ℝ → UnitAddCircle) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    AddCircle.measurable_mk'.aemeasurable
  have hpres := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add] at hpres
  haveI : ∀ _ : ι, SigmaFinite ((volume.restrict (Ioc (0 : ℝ) 1)).map
      ((↑) : ℝ → UnitAddCircle)) := fun _ => by rw [hpres.map_eq]; infer_instance
  change (Measure.pi _).map (fun x i => ((x i : ℝ) : UnitAddCircle)) = _
  rw [Measure.pi_map_pi (fun _ => hm), hpres.map_eq, AddCircle.volume_eq_smul_haarAddCircle,
    ENNReal.ofReal_one, one_smul]

theorem integral_torus_eq_cube (F : UnitAddTorus ι → ℂ) (hF : Continuous F) :
    ∫ t, F t ∂(Measure.pi fun _ : ι => AddCircle.haarAddCircle (T := 1)) =
      ∫ x, F (torusProj x) ∂(cubeMeasure ι) := by
  rw [← map_torusProj_cube, integral_map]
  · exact (measurable_pi_lambda _ fun i =>
      AddCircle.measurable_mk'.comp (measurable_pi_apply i)).aemeasurable
  · exact hF.aestronglyMeasurable

theorem fourierChar_add_intRVec (k n : ι → ℤ) (x : ι → ℝ) :
    fourierChar k (intRVec n + x) = fourierChar k x := by
  rw [fourierChar, fourierChar]
  have : 2 * π * I * ∑ i, (k i : ℂ) * (((intRVec n + x) i : ℝ) : ℂ) =
      2 * π * I * ∑ i, (k i : ℂ) * (x i : ℂ) + ((∑ i, k i * n i : ℤ) : ℂ) * (2 * π * I) := by
    simp only [Pi.add_apply, intRVec]; push_cast
    simp only [mul_add, Finset.sum_add_distrib]; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem integrable_cube_of_continuous {h : (ι → ℝ) → ℂ} (hc : Continuous h) :
    Integrable h (cubeMeasure ι) := by
  rw [cubeMeasure_eq_restrict]
  refine (hc.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1))).mono_set
    ?_
  exact pi_mono fun _ _ => Ioc_subset_Icc_self

/-- **Unfolding** for complex integrable `h`: `∫_{cube} Σₙ h(n + x) dx = ∫_{ℝ^ι} h`. -/
theorem integral_cube_tsum_translate' {h : (ι → ℝ) → ℂ} (hi : Integrable h) (hc : Continuous h) :
    ∫ x, ∑' n : ι → ℤ, h (intRVec n + x) ∂(cubeMeasure ι) = ∫ u, h u := by
  have hsum := hasSum_integral_iUnion (μ := volume) (f := h) measurableSet_cubeTranslate
    pairwise_disjoint_cubeTranslate (by rw [iUnion_cubeTranslate]; exact hi.integrableOn)
  rw [iUnion_cubeTranslate, Measure.restrict_univ] at hsum
  have hnsum := hasSum_integral_iUnion (μ := volume) (f := fun u => ‖h u‖)
    measurableSet_cubeTranslate pairwise_disjoint_cubeTranslate
    (by rw [iUnion_cubeTranslate]; exact hi.norm.integrableOn)
  have htr : ∀ (g : (ι → ℝ) → ℂ) (n : ι → ℤ), ∫ u in cubeTranslate n, g u =
      ∫ x, g (intRVec n + x) ∂(cubeMeasure ι) := fun g n => by
    rw [cubeMeasure_eq_restrict, ← preimage_cubeTranslate n]
    exact ((measurePreserving_add_left volume (intRVec n)).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft (intRVec n)).measurableEmbedding g (cubeTranslate n)).symm
  simp_rw [htr] at hsum
  beta_reduce at hnsum
  simp_rw [setIntegral_cubeTranslate] at hnsum
  have hint : ∀ n : ι → ℤ, Integrable (fun x => h (intRVec n + x)) (cubeMeasure ι) := fun n =>
    integrable_cube_of_continuous (hc.comp (continuous_const.add continuous_id))
  rw [← integral_tsum_of_summable_integral_norm hint hnsum.summable, hsum.tsum_eq]

/-- The Fourier coefficients of the periodisation are the Fourier transform values. -/
theorem integral_periodize_mul_fourierChar {f : (ι → ℝ) → ℂ} (hi : Integrable f)
    (hc : Continuous f) (k : ι → ℤ) :
    ∫ x, (∑' n : ι → ℤ, f (intRVec n + x)) * fourierChar (-k) x ∂(cubeMeasure ι) =
      ∫ x, f x * fourierChar (-k) x := by
  have hi' : Integrable fun x => f x * fourierChar (-k) x :=
    hi.mul_bdd (c := 1) (continuous_fourierChar _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => (norm_fourierChar _ x).le)
  rw [← integral_cube_tsum_translate' hi' (hc.mul (continuous_fourierChar _))]
  congr 1
  funext x
  rw [← tsum_mul_right]
  congr 1
  funext n
  rw [fourierChar_add_intRVec]

/-- **Poisson summation on `ℤ^ι`**. -/
theorem tsum_eq_tsum_fourierTransform {f : (ι → ℝ) → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hP : Continuous fun x => ∑' n : ι → ℤ, f (intRVec n + x))
    (hs : Summable fun k : ι → ℤ => ∫ x, f x * fourierChar (-k) x) :
    ∑' n : ι → ℤ, f (intRVec n) = ∑' k : ι → ℤ, ∫ x, f x * fourierChar (-k) x := by
  set P : (ι → ℝ) → ℂ := fun x => ∑' n : ι → ℤ, f (intRVec n + x)
  have hper : ∀ x (m : ι → ℤ), P (intRVec m + x) = P x := fun x m => by
    simp only [P]
    have := (Equiv.addRight m).tsum_eq (fun n => f (intRVec n + x))
    rw [← this]
    congr 1
    funext n
    have hadd : intRVec (n + m) = intRVec n + intRVec m := by
      funext i; simp [intRVec]
    rw [Equiv.coe_addRight, hadd, add_assoc]
  set F := torusLift P hP hper
  have hcoef : ∀ k, mFourierCoeff F k = ∫ x, f x * fourierChar (-k) x := fun k => by
    change ∫ t, mFourier (-k) t • F t ∂(Measure.pi fun _ : ι => AddCircle.haarAddCircle (T := 1))
      = _
    rw [integral_torus_eq_cube _ ((mFourier (-k)).continuous.smul F.continuous)]
    simp_rw [smul_eq_mul, mFourier_torusProj, F, torusLift_proj, mul_comm (fourierChar _ _)]
    exact integral_periodize_mul_fourierChar hi hc k
  have hs' : Summable (mFourierCoeff F) := by
    rw [show (mFourierCoeff F : (ι → ℤ) → ℂ) = fun k => ∫ x, f x * fourierChar (-k) x from
      funext hcoef]
    exact hs
  have h := hasSum_mFourier_series_apply_of_summable hs' (torusProj 0)
  simp only [hcoef, mFourier_torusProj, smul_eq_mul, F, torusLift_proj] at h
  have h0 : ∀ k : ι → ℤ, fourierChar k 0 = 1 := fun k => by simp [fourierChar]
  simp only [h0, mul_one] at h
  rw [h.tsum_eq]
  simp only [P, add_zero]

end ArithCoh.Theta
