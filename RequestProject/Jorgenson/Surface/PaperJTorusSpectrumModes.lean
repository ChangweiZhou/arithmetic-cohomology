module

public import RequestProject.Jorgenson.Surface.PaperJTorusSpectrumSections

/-!
# Fourier modes of the flat-torus lines

* `dbarOf_eq`: `∂̄(V ∘ C⁻¹) = ½((1 − i a/b) ∂ₓV + (i/b) ∂ᵧV)` in the lattice coordinates.
* `coeff_desc_dx`, `coeff_desc_dy`: integration by parts on `(ℝ/ℤ)²` for twisted periodic
  functions (Fourier multipliers `2πi (m + ε/2)`, `2πi (n + δ/2)`).
* `mkSection`: a smooth twisted periodic function is a smooth section; `secV_mkSection`.
* `wave ε δ k`: the twisted plane wave of frequency `(k₀ + ε/2, k₁ + δ/2)`; it descends to the
  Fourier monomial `mFourier k` (`desc_wave`), and `dbarOf (wave k) = cst k • wave k` with
  `|cst k|² = spinHalfIndexEigenvalue a b ε δ k / 4` (`normSq_cst`).
-/

@[expose] public noncomputable section

open Set Topology Filter MeasureTheory Complex
open scoped ContDiff Manifold Real InnerProductSpace ComplexConjugate
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.ForwardFlatTorus

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum

local instance torusModesCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance torusModesCircleProbability :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (a b : ℝ) (hb : 0 < b) (ε δ : Bool)

/-! ### Partial derivatives in the lattice coordinates -/

/-- `∂ₓV`. -/
def dx (V : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ := fderiv ℝ V q ((1 : ℝ), (0 : ℝ))

/-- `∂ᵧV`. -/
def dy (V : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ := fderiv ℝ V q ((0 : ℝ), (1 : ℝ))

theorem hasDerivAt_dx {V : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (hV : DifferentiableAt ℝ V q) :
    HasDerivAt (fun x : ℝ => V (x, q.2)) (dx V q) q.1 := by
  have h : HasDerivAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact hV.hasFDerivAt.comp_hasDerivAt (x := q.1) (f := fun x : ℝ => (x, q.2)) h

theorem hasDerivAt_dy {V : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (hV : DifferentiableAt ℝ V q) :
    HasDerivAt (fun y : ℝ => V (q.1, y)) (dy V q) q.2 := by
  have h : HasDerivAt (fun y : ℝ => (q.1, y)) ((0 : ℝ), (1 : ℝ)) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  exact hV.hasFDerivAt.comp_hasDerivAt (x := q.2) (f := fun y : ℝ => (q.1, y)) h

/-- `∂̄(V ∘ C⁻¹)` in the lattice coordinates. -/
theorem dbarOf_eq {V : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (hV : DifferentiableAt ℝ V q) :
    dbarOf a b hb V q =
      2⁻¹ * ((1 - I * ((a / b : ℝ) : ℂ)) * dx V q + I * ((1 / b : ℝ) : ℂ) * dy V q) := by
  let Cs := (flatPeriodCoordinateEquiv a b hb.ne').symm
  have hq : Cs (coordHomeo a b hb q) = q := (coordHomeo a b hb).symm_apply_apply q
  have hF : HasFDerivAt (fun w => V ((coordHomeo a b hb).symm w))
      ((fderiv ℝ V q).comp (Cs : ℂ →L[ℝ] ℝ × ℝ)) (coordHomeo a b hb q) := by
    have h1 := Cs.hasFDerivAt (x := coordHomeo a b hb q)
    have h2 : HasFDerivAt V (fderiv ℝ V q) (Cs (coordHomeo a b hb q)) := by
      rw [hq]; exact hV.hasFDerivAt
    exact h2.comp (coordHomeo a b hb q) h1
  unfold dbarOf localDbar
  rw [hF.fderiv, dbarCoefficient_apply]
  have hC1 : (Cs : ℂ →L[ℝ] ℝ × ℝ) 1 = ((1 : ℝ), (0 : ℝ)) := by
    change (coordHomeo a b hb).symm 1 = _
    rw [coordHomeo_symm_apply]; simp
  have hCI : (Cs : ℂ →L[ℝ] ℝ × ℝ) I =
      (-(a / b) : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / b : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
    change (coordHomeo a b hb).symm I = _
    rw [coordHomeo_symm_apply]
    apply Prod.ext <;> simp
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, hC1, hCI, map_add, map_smul,
    Complex.real_smul]
  unfold dx dy
  push_cast
  ring

theorem fderiv_twPer {V : ℝ × ℝ → ℂ} (hV : TwPer ε δ V) (hd : Differentiable ℝ V) (q : ℝ × ℝ)
    (m n : ℤ) :
    fderiv ℝ V (q + ((m : ℝ), (n : ℝ))) = charExp ε δ ((m : ℝ), (n : ℝ)) • fderiv ℝ V q := by
  rw [← fderiv_comp_add_right]
  have : (fun w => V (w + ((m : ℝ), (n : ℝ)))) = fun w => charExp ε δ ((m : ℝ), (n : ℝ)) * V w := by
    funext w; exact hV w m n
  rw [this, fderiv_const_mul (hd q)]

theorem dx_twPer {V : ℝ × ℝ → ℂ} (hV : TwPer ε δ V) (hd : Differentiable ℝ V) :
    TwPer ε δ (dx V) := by
  intro q m n
  simp only [dx, fderiv_twPer ε δ hV hd q m n, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem dy_twPer {V : ℝ × ℝ → ℂ} (hV : TwPer ε δ V) (hd : Differentiable ℝ V) :
    TwPer ε δ (dy V) := by
  intro q m n
  simp only [dy, fderiv_twPer ε δ hV hd q m n, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem dx_continuous {V : ℝ × ℝ → ℂ} (hV : ContDiff ℝ ∞ V) : Continuous (dx V) :=
  (hV.continuous_fderiv (by simp)).clm_apply continuous_const

theorem dy_continuous {V : ℝ × ℝ → ℂ} (hV : ContDiff ℝ ∞ V) : Continuous (dy V) :=
  (hV.continuous_fderiv (by simp)).clm_apply continuous_const

/-! ### Fourier coefficients -/

theorem coeff_sub_mul (F G : UnitAddTorus (Fin 2) → ℂ) (hF : Continuous F) (hG : Continuous G)
    (c : ℂ) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => F x - c * G x) k =
      UnitAddTorus.mFourierCoeff F k - c * UnitAddTorus.mFourierCoeff G k := by
  have hi : ∀ H : UnitAddTorus (Fin 2) → ℂ, Continuous H →
      Integrable (fun t => UnitAddTorus.mFourier (-k) t • H t) := fun H hH =>
    ((UnitAddTorus.mFourier (-k)).continuous.smul hH).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold UnitAddTorus.mFourierCoeff
  simp_rw [smul_eq_mul, mul_sub]
  rw [integral_sub, ← integral_const_mul]
  · congr 1
    apply integral_congr_ae
    filter_upwards with t
    ring
  · simpa [smul_eq_mul] using hi F hF
  · have := (hi G hG).const_mul c
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [smul_eq_mul]
    ring

theorem coeff_add_mul (F G : UnitAddTorus (Fin 2) → ℂ) (hF : Continuous F) (hG : Continuous G)
    (c d : ℂ) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => c * F x + d * G x) k =
      c * UnitAddTorus.mFourierCoeff F k + d * UnitAddTorus.mFourierCoeff G k := by
  have hi : ∀ H : UnitAddTorus (Fin 2) → ℂ, Continuous H →
      Integrable (fun t => UnitAddTorus.mFourier (-k) t • H t) := fun H hH =>
    ((UnitAddTorus.mFourier (-k)).continuous.smul hH).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold UnitAddTorus.mFourierCoeff
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
  · apply integral_congr_ae
    filter_upwards with t
    simp only [smul_eq_mul]
    ring
  · exact ((hi F hF).const_mul c)
  · exact ((hi G hG).const_mul d)

theorem halfTwist_eq (ε : Bool) : halfTwist ε = bit ε / 2 := by
  cases ε <;> simp [halfTwist, bit]

theorem hasDerivAt_charExp_x (y0 x : ℝ) :
    HasDerivAt (fun z : ℝ => charExp ε δ (-(z, y0)))
      (-(π * I * (bit ε : ℂ)) * charExp ε δ (-(x, y0))) x := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-(π * I * (bit ε : ℂ)))).add_const
    (-(π * I * ((bit δ * y0 : ℝ) : ℂ)))).cexp
  convert h using 1
  · funext z
    simp only [charExp, Prod.fst_neg, Prod.snd_neg, ofRealCLM_apply]
    congr 1
    push_cast
    ring
  · simp only [charExp, Prod.fst_neg, Prod.snd_neg, ofRealCLM_apply, Complex.ofReal_one, mul_one]
    rw [mul_comm]
    congr 2
    push_cast
    ring

theorem hasDerivAt_charExp_y (x0 y : ℝ) :
    HasDerivAt (fun z : ℝ => charExp ε δ (-(x0, z)))
      (-(π * I * (bit δ : ℂ)) * charExp ε δ (-(x0, y))) y := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-(π * I * (bit δ : ℂ)))).add_const
    (-(π * I * ((bit ε * x0 : ℝ) : ℂ)))).cexp
  convert h using 1
  · funext z
    simp only [charExp, Prod.fst_neg, Prod.snd_neg, ofRealCLM_apply]
    congr 1
    push_cast
    ring
  · simp only [charExp, Prod.fst_neg, Prod.snd_neg, ofRealCLM_apply, Complex.ofReal_one, mul_one]
    rw [mul_comm]
    congr 2
    push_cast
    ring

theorem tt_vec (x y : ℝ) :
    tt ![((x : ℝ) : UnitAddCircle), ((y : ℝ) : UnitAddCircle)] = mk (x, y) := rfl

/-- Integration by parts in `x`: the Fourier multiplier of `∂ₓ` is `2πi (k₀ + ε/2)`. -/
theorem coeff_desc_dx {V : ℝ × ℝ → ℂ} (hV : TwPer ε δ V) (hd : ContDiff ℝ ∞ V)
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => desc ε δ (dx V) (tt x)) k =
      (2 * π * I * ((k 0 : ℝ) + halfTwist ε : ℝ)) *
        UnitAddTorus.mFourierCoeff (fun x => desc ε δ V (tt x)) k := by
  have hdiff : Differentiable ℝ V := hd.differentiable (by simp)
  have hcU : Continuous fun x => desc ε δ V (tt x) :=
    (desc_continuous hV hd.continuous).comp continuous_tt
  have hcX : Continuous fun x => desc ε δ (dx V) (tt x) :=
    (desc_continuous (dx_twPer ε δ hV hdiff) (dx_continuous hd)).comp continuous_tt
  let f : C(UnitAddTorus (Fin 2), ℂ) := ⟨fun x => desc ε δ V (tt x), hcU⟩
  let g : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨fun x => desc ε δ (dx V) (tt x) - (π * I * (bit ε : ℂ)) * desc ε δ V (tt x),
      hcX.sub (continuous_const.mul hcU)⟩
  have hfg : ∀ y : UnitAddCircle, ∀ x : ℝ,
      HasDerivAt (fun z : ℝ => f ![(z : UnitAddCircle), y]) (g ![(x : UnitAddCircle), y]) x := by
    intro y x
    obtain ⟨y0, rfl⟩ := QuotientAddGroup.mk_surjective y
    have e1 : (fun z : ℝ => f ![(z : UnitAddCircle), ((y0 : ℝ) : UnitAddCircle)]) =
        fun z => charExp ε δ (-(z, y0)) * V (z, y0) := by
      funext z
      change desc ε δ V (tt ![((z : ℝ) : UnitAddCircle), ((y0 : ℝ) : UnitAddCircle)]) = _
      rw [tt_vec, desc_mk hV]
    have e2 : g ![(x : UnitAddCircle), ((y0 : ℝ) : UnitAddCircle)] =
        charExp ε δ (-(x, y0)) * dx V (x, y0) -
          (π * I * (bit ε : ℂ)) * (charExp ε δ (-(x, y0)) * V (x, y0)) := by
      change desc ε δ (dx V) (tt ![((x : ℝ) : UnitAddCircle), ((y0 : ℝ) : UnitAddCircle)]) -
        _ * desc ε δ V (tt ![((x : ℝ) : UnitAddCircle), ((y0 : ℝ) : UnitAddCircle)]) = _
      rw [tt_vec, desc_mk hV, desc_mk (dx_twPer ε δ hV hdiff)]
    rw [e1, e2]
    have h := (hasDerivAt_charExp_x ε δ y0 x).mul (hasDerivAt_dx (q := (x, y0)) (hdiff _))
    convert h using 1
    ring
  have h := flatTorus_fourierCoeff_partial0 f g hfg k
  have hg : UnitAddTorus.mFourierCoeff (⇑g) k =
      UnitAddTorus.mFourierCoeff (fun x => desc ε δ (dx V) (tt x)) k -
        (π * I * (bit ε : ℂ)) * UnitAddTorus.mFourierCoeff (fun x => desc ε δ V (tt x)) k :=
    coeff_sub_mul _ _ hcX hcU _ k
  change UnitAddTorus.mFourierCoeff (⇑g) k = _ * UnitAddTorus.mFourierCoeff (fun x => desc ε δ V (tt x)) k at h
  rw [hg] at h
  rw [halfTwist_eq]
  push_cast
  linear_combination h

/-- Integration by parts in `y`: the Fourier multiplier of `∂ᵧ` is `2πi (k₁ + δ/2)`. -/
theorem coeff_desc_dy {V : ℝ × ℝ → ℂ} (hV : TwPer ε δ V) (hd : ContDiff ℝ ∞ V)
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => desc ε δ (dy V) (tt x)) k =
      (2 * π * I * ((k 1 : ℝ) + halfTwist δ : ℝ)) *
        UnitAddTorus.mFourierCoeff (fun x => desc ε δ V (tt x)) k := by
  have hdiff : Differentiable ℝ V := hd.differentiable (by simp)
  have hcU : Continuous fun x => desc ε δ V (tt x) :=
    (desc_continuous hV hd.continuous).comp continuous_tt
  have hcY : Continuous fun x => desc ε δ (dy V) (tt x) :=
    (desc_continuous (dy_twPer ε δ hV hdiff) (dy_continuous hd)).comp continuous_tt
  let f : C(UnitAddTorus (Fin 2), ℂ) := ⟨fun x => desc ε δ V (tt x), hcU⟩
  let g : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨fun x => desc ε δ (dy V) (tt x) - (π * I * (bit δ : ℂ)) * desc ε δ V (tt x),
      hcY.sub (continuous_const.mul hcU)⟩
  have hfg : ∀ x : UnitAddCircle, ∀ y : ℝ,
      HasDerivAt (fun z : ℝ => f ![x, (z : UnitAddCircle)]) (g ![x, (y : UnitAddCircle)]) y := by
    intro x y
    obtain ⟨x0, rfl⟩ := QuotientAddGroup.mk_surjective x
    have e1 : (fun z : ℝ => f ![((x0 : ℝ) : UnitAddCircle), (z : UnitAddCircle)]) =
        fun z => charExp ε δ (-(x0, z)) * V (x0, z) := by
      funext z
      change desc ε δ V (tt ![((x0 : ℝ) : UnitAddCircle), ((z : ℝ) : UnitAddCircle)]) = _
      rw [tt_vec, desc_mk hV]
    have e2 : g ![((x0 : ℝ) : UnitAddCircle), (y : UnitAddCircle)] =
        charExp ε δ (-(x0, y)) * dy V (x0, y) -
          (π * I * (bit δ : ℂ)) * (charExp ε δ (-(x0, y)) * V (x0, y)) := by
      change desc ε δ (dy V) (tt ![((x0 : ℝ) : UnitAddCircle), ((y : ℝ) : UnitAddCircle)]) -
        _ * desc ε δ V (tt ![((x0 : ℝ) : UnitAddCircle), ((y : ℝ) : UnitAddCircle)]) = _
      rw [tt_vec, desc_mk hV, desc_mk (dy_twPer ε δ hV hdiff)]
    rw [e1, e2]
    have h := (hasDerivAt_charExp_y ε δ x0 y).mul (hasDerivAt_dy (q := (x0, y)) (hdiff _))
    convert h using 1
    ring
  have h := flatTorus_fourierCoeff_partial1 f g hfg k
  have hg : UnitAddTorus.mFourierCoeff (⇑g) k =
      UnitAddTorus.mFourierCoeff (fun x => desc ε δ (dy V) (tt x)) k -
        (π * I * (bit δ : ℂ)) * UnitAddTorus.mFourierCoeff (fun x => desc ε δ V (tt x)) k :=
    coeff_sub_mul _ _ hcY hcU _ k
  change UnitAddTorus.mFourierCoeff (⇑g) k = _ * UnitAddTorus.mFourierCoeff (fun x => desc ε δ V (tt x)) k at h
  rw [hg] at h
  rw [halfTwist_eq]
  push_cast
  linear_combination h

/-- The `∂̄` multiplier of the mode `k`. -/
def cst (k : Fin 2 → ℤ) : ℂ :=
  2⁻¹ * ((1 - I * ((a / b : ℝ) : ℂ)) * (2 * π * I * ((k 0 : ℝ) + halfTwist ε : ℝ)) +
    I * ((1 / b : ℝ) : ℂ) * (2 * π * I * ((k 1 : ℝ) + halfTwist δ : ℝ)))

/-- Integration by parts: the Fourier coefficients of `∂̄V` are `cst k` times those of `V`. -/
theorem coeff_desc_dbarOf {V : ℝ × ℝ → ℂ} (hV : TwPer ε δ V) (hd : ContDiff ℝ ∞ V)
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => desc ε δ (dbarOf a b hb V) (tt x)) k =
      cst a b ε δ k * UnitAddTorus.mFourierCoeff (fun x => desc ε δ V (tt x)) k := by
  have hdiff : Differentiable ℝ V := hd.differentiable (by simp)
  have hcX : Continuous fun x => desc ε δ (dx V) (tt x) :=
    (desc_continuous (dx_twPer ε δ hV hdiff) (dx_continuous hd)).comp continuous_tt
  have hcY : Continuous fun x => desc ε δ (dy V) (tt x) :=
    (desc_continuous (dy_twPer ε δ hV hdiff) (dy_continuous hd)).comp continuous_tt
  have hpt : (fun x => desc ε δ (dbarOf a b hb V) (tt x)) = fun x =>
      (2⁻¹ * (1 - I * ((a / b : ℝ) : ℂ))) * desc ε δ (dx V) (tt x) +
        (2⁻¹ * (I * ((1 / b : ℝ) : ℂ))) * desc ε δ (dy V) (tt x) := by
    funext x
    simp only [desc, dbarOf_eq a b hb (hdiff _)]
    ring
  rw [hpt, coeff_add_mul _ _ hcX hcY, coeff_desc_dx ε δ hV hd, coeff_desc_dy ε δ hV hd, cst]
  ring

/-! ### Twisted plane waves -/

/-- The twisted plane wave of frequency `(k₀ + ε/2, k₁ + δ/2)`. -/
def wave (k : Fin 2 → ℤ) (q : ℝ × ℝ) : ℂ :=
  flatPlaneWave ((k 0 : ℝ) + halfTwist ε) ((k 1 : ℝ) + halfTwist δ) q.1 q.2

theorem wave_contDiff (k : Fin 2 → ℤ) : ContDiff ℝ ∞ (wave ε δ k) := by
  unfold wave flatPlaneWave
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ((q.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact Complex.contDiff_exp.comp (contDiff_const.mul ((contDiff_const.mul h1).add
    (contDiff_const.mul h2)))

theorem wave_twPer (k : Fin 2 → ℤ) : TwPer ε δ (wave ε δ k) := by
  intro q m n
  simp only [wave, flatPlaneWave, Prod.fst_add, Prod.snd_add, charExp, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k 0 * m + k 1 * n, ?_⟩
  rw [halfTwist_eq, halfTwist_eq]
  push_cast
  ring

theorem desc_wave (k : Fin 2 → ℤ) (x : UnitAddTorus (Fin 2)) :
    desc ε δ (wave ε δ k) (tt x) = UnitAddTorus.mFourier k x := by
  have hs : ∀ i, ∃ r : ℝ, ((r : ℝ) : UnitAddCircle) = x i :=
    fun i => QuotientAddGroup.mk_surjective (x i)
  choose y hy using hs
  have htt : tt x = mk (y 0, y 1) := by
    simp only [tt, mk, hy]
  have hx : x = fun i => if i = 0 then ((y 0 : ℝ) : UnitAddCircle) else ((y 1 : ℝ) : UnitAddCircle) := by
    funext i
    fin_cases i <;> simp [hy]
  rw [htt, desc_mk (wave_twPer ε δ k)]
  have h := flatTorusFourier_pullback k (y 0) (y 1)
  rw [flatTorusPullback, ← hx] at h
  rw [h]
  simp only [wave, flatPlaneWave, charExp, Prod.fst_neg, Prod.snd_neg, ← Complex.exp_add]
  congr 1
  rw [halfTwist_eq, halfTwist_eq]
  push_cast
  ring

theorem dx_wave (k : Fin 2 → ℤ) (q : ℝ × ℝ) :
    dx (wave ε δ k) q = (2 * π * I * ((k 0 : ℝ) + halfTwist ε : ℝ)) * wave ε δ k q := by
  have h1 := hasDerivAt_dx (q := q) ((wave_contDiff ε δ k).differentiable (by simp) q)
  have h2 := hasDerivAt_flatPlaneWave_x ((k 0 : ℝ) + halfTwist ε) ((k 1 : ℝ) + halfTwist δ) q.1 q.2
  rw [h1.unique h2, flatFrequency]
  rfl

theorem dy_wave (k : Fin 2 → ℤ) (q : ℝ × ℝ) :
    dy (wave ε δ k) q = (2 * π * I * ((k 1 : ℝ) + halfTwist δ : ℝ)) * wave ε δ k q := by
  have h1 := hasDerivAt_dy (q := q) ((wave_contDiff ε δ k).differentiable (by simp) q)
  have h2 := hasDerivAt_flatPlaneWave_y ((k 0 : ℝ) + halfTwist ε) ((k 1 : ℝ) + halfTwist δ) q.1 q.2
  rw [h1.unique h2, flatFrequency]
  rfl

theorem dbarOf_wave (k : Fin 2 → ℤ) (q : ℝ × ℝ) :
    dbarOf a b hb (wave ε δ k) q = cst a b ε δ k * wave ε δ k q := by
  rw [dbarOf_eq a b hb ((wave_contDiff ε δ k).differentiable (by simp) q), dx_wave, dy_wave, cst]
  ring

include hb in
theorem normSq_cst (k : Fin 2 → ℤ) :
    Complex.normSq (cst a b ε δ k) = spinHalfIndexEigenvalue a b ε δ k / 4 := by
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hc : cst a b ε δ k =
      ((π * (a * ((k 0 : ℝ) + halfTwist ε) - ((k 1 : ℝ) + halfTwist δ)) / b : ℝ) : ℂ) +
        ((π * ((k 0 : ℝ) + halfTwist ε) : ℝ) : ℂ) * I := by
    unfold cst
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hc, Complex.normSq_add_mul_I]
  simp only [spinHalfIndexEigenvalue, spinHalfEigenvalue, flatTorusEigenvalue, spinHalfFrequencyX,
    spinHalfFrequencyY]
  field_simp
  ring

end ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum
