module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1StokesReciprocity
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Green's theorem on rectangles with an area term

* `lam L = I · L 1 − L I` (`= 2i ∂_{z̄}` of a real-linear map);
* `iter_eq_setIntegral`: iterated interval integrals over a rectangle are the set integral over the
  closed rectangle in `ℂ`;
* **`rectBdry_eq_area`**: for `Φ` real `C¹` near a closed rectangle,
  `rectBdry Φ = ∫_{rect} lam (DΦ)` (Mathlib's
  `Complex.integral_boundary_rect_of_differentiableOn_real`);
* the algebra of `lam`: it kills complex-linear maps, scales by `conj c` under precomposition
  with multiplication by `c`; `lam_conj_mul`: for `Φ = conj F · G` with `F, G` holomorphic,
  `lam DΦ = 2i conj F' · G`; `lam_comp_mul`: for `Ξ(u) = Φ(φ u) φ'(u)` with `φ` holomorphic,
  `lam DΞ = |φ'|² lam DΦ ∘ φ`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric MeasureTheory intervalIntegral
open scoped Interval ComplexConjugate

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Stokes

/-- `lam L = I · L 1 − L I`, i.e. `2i ∂_{z̄}` of the real-linear map `L`. -/
def lam (L : ℂ →L[ℝ] ℂ) : ℂ := I * L 1 - L I

/-! ### Iterated integrals over rectangles -/

theorem preimage_reProdIm_symm (s t : Set ℝ) :
    measurableEquivRealProd.symm ⁻¹' (s ×ℂ t) = s ×ˢ t := by
  ext p
  simp [mem_reProdIm, measurableEquivRealProd_symm_apply]

/-- Iterated interval integrals over a rectangle are the set integral over the closed rectangle. -/
theorem iter_eq_setIntegral {g : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hg : IntegrableOn g (Icc x₀ x₁ ×ℂ Icc y₀ y₁)) :
    (∫ x : ℝ in x₀..x₁, ∫ y : ℝ in y₀..y₁, g (x + y * I)) = ∫ z in Icc x₀ x₁ ×ℂ Icc y₀ y₁, g z := by
  have hmp := volume_preserving_equiv_real_prod.symm
  have hme := measurableEquivRealProd.symm.measurableEmbedding
  have e1 := hmp.setIntegral_preimage_emb hme g (Icc x₀ x₁ ×ℂ Icc y₀ y₁)
  rw [preimage_reProdIm_symm] at e1
  rw [← e1]
  have hint : IntegrableOn (fun p : ℝ × ℝ => g (measurableEquivRealProd.symm p))
      (Icc x₀ x₁ ×ˢ Icc y₀ y₁) := by
    have := (hmp.integrableOn_comp_preimage hme (f := g) (s := Icc x₀ x₁ ×ℂ Icc y₀ y₁)).mpr hg
    rwa [preimage_reProdIm_symm] at this
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint, intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  rw [intervalIntegral.integral_of_le hy, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  simp [measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]

theorem isCompact_rect (x₀ x₁ y₀ y₁ : ℝ) : IsCompact (Icc x₀ x₁ ×ℂ Icc y₀ y₁) :=
  isCompact_Icc.reProdIm isCompact_Icc

/-- **Green's theorem on a rectangle.** For `Φ` real `C¹` on an open set containing the closed
rectangle, the boundary integral is the area integral of `lam (DΦ) = 2i ∂_{z̄} Φ`. -/
theorem rectBdry_eq_area {Φ : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 1 Φ U)
    {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (hsub : Icc x₀ x₁ ×ℂ Icc y₀ y₁ ⊆ U) :
    rectBdry Φ x₀ x₁ y₀ y₁ = ∫ z in Icc x₀ x₁ ×ℂ Icc y₀ y₁, lam (fderiv ℝ Φ z) := by
  have hR : [[((x₀ : ℂ) + y₀ * I).re, ((x₁ : ℂ) + y₁ * I).re]] ×ℂ
      [[((x₀ : ℂ) + y₀ * I).im, ((x₁ : ℂ) + y₁ * I).im]] = Icc x₀ x₁ ×ℂ Icc y₀ y₁ := by
    simp [uIcc_of_le hx, uIcc_of_le hy]
  have hfd := hΦ.continuousOn_fderiv_of_isOpen hU le_rfl
  have hcont : ContinuousOn (fun z => lam (fderiv ℝ Φ z)) U := by
    unfold lam
    exact (continuousOn_const.mul (hfd.clm_apply continuousOn_const)).sub
      (hfd.clm_apply continuousOn_const)
  have hint : IntegrableOn (fun z => lam (fderiv ℝ Φ z)) (Icc x₀ x₁ ×ℂ Icc y₀ y₁) :=
    (hcont.mono hsub).integrableOn_compact (isCompact_rect _ _ _ _)
  have h := Complex.integral_boundary_rect_of_differentiableOn_real Φ ((x₀ : ℂ) + y₀ * I)
    ((x₁ : ℂ) + y₁ * I) (by rw [hR]; exact (hΦ.differentiableOn one_ne_zero).mono hsub)
    (by rw [hR]; simpa [lam, smul_eq_mul] using hint)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at h
  rw [rectBdry, h, ← iter_eq_setIntegral hx hy hint]
  rfl

/-! ### The algebra of `lam` -/

theorem lam_add (L₁ L₂ : ℂ →L[ℝ] ℂ) : lam (L₁ + L₂) = lam L₁ + lam L₂ := by
  simp only [lam, ContinuousLinearMap.add_apply]; ring

/-- `lam` kills complex-linear maps `v ↦ k v`. -/
theorem lam_smulRight (k : ℂ) :
    lam ((ContinuousLinearMap.toSpanSingleton ℂ k).restrictScalars ℝ) = 0 := by
  simp [lam, ContinuousLinearMap.toSpanSingleton_apply]

/-- Precomposition with multiplication by `c` scales `lam` by `conj c`. -/
theorem lam_apply_mul (L : ℂ →L[ℝ] ℂ) (c : ℂ) : I * L c - L (c * I) = conj c * lam L := by
  have h1 : L c = c.re • L 1 + c.im • L I := by
    rw [← L.map_smul, ← L.map_smul, ← L.map_add]
    congr 1
    apply Complex.ext <;> simp
  have h2 : L (c * I) = (-c.im) • L 1 + c.re • L I := by
    rw [← L.map_smul, ← L.map_smul, ← L.map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [h1, h2, lam]
  simp only [Complex.real_smul, ofReal_neg]
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination (L 1 * (c.im : ℂ)) * Complex.I_sq

/-- **`lam` of `conj F · G`** for holomorphic `F, G`: `2i conj F' · G`. -/
theorem lam_conj_mul {F G : ℂ → ℂ} {z f g : ℂ} (hF : HasDerivAt F f z) (hG : HasDerivAt G g z) :
    lam (fderiv ℝ (fun w => conj (F w) * G w) z) = 2 * I * conj f * G z := by
  have hF' : HasFDerivAt (fun w => conj (F w))
      (((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ f).restrictScalars ℝ)) z :=
    HasFDerivAt.star (hF.hasFDerivAt.restrictScalars ℝ)
  have hG' := hG.hasFDerivAt.restrictScalars ℝ
  have h := hF'.mul hG'
  rw [show (fun w => conj (F w) * G w) = (fun w => conj (F w)) * G from rfl, h.fderiv]
  simp only [lam, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
    starL'_apply, star_def]
  simp only [map_mul, map_one, Complex.conj_I]
  ring

/-- **`lam` under a holomorphic substitution**: for `Ξ(u) = Φ(φ u) ψ(u)` with `φ` holomorphic
(`φ' = c`) and `ψ` holomorphic, `lam DΞ = ψ(u) conj c · lam DΦ(φ u)`. -/
theorem lam_comp_mul {Φ φ ψ : ℂ → ℂ} {u c d : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hΦ : HasFDerivAt Φ L (φ u)) (hφ : HasDerivAt φ c u) (hψ : HasDerivAt ψ d u) :
    lam (fderiv ℝ (fun v => Φ (φ v) * ψ v) u) = ψ u * conj c * lam L := by
  have h1 : HasFDerivAt (fun v => Φ (φ v))
      (L.comp ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ)) u :=
    hΦ.comp u (hφ.hasFDerivAt.restrictScalars ℝ)
  have h := h1.mul (hψ.hasFDerivAt.restrictScalars ℝ)
  rw [show (fun v => Φ (φ v) * ψ v) = (fun v => Φ (φ v)) * ψ from rfl, h.fderiv]
  have e : lam ((Φ (φ u)) • ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) +
      ψ u • (L.comp ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ))) =
      ψ u * (I * L c - L (c * I)) := by
    simp only [lam, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring_nf
  rw [e, lam_apply_mul]
  ring

/-! ### Boundary integrals: congruence, scaling and constants -/

/-- The boundary integral only sees the values on the four edges. -/
theorem rectBdry_congr {Φ₁ Φ₂ : ℂ → ℂ} {K : Set ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hK : BdryIn K x₀ x₁ y₀ y₁) (h : ∀ z ∈ K, Φ₁ z = Φ₂ z) :
    rectBdry Φ₁ x₀ x₁ y₀ y₁ = rectBdry Φ₂ x₀ x₁ y₀ y₁ := by
  unfold rectBdry
  rw [integral_congr fun x hx => h _ (hK.1 x hx).1, integral_congr fun x hx => h _ (hK.1 x hx).2,
    integral_congr fun y hy => h _ (hK.2 y hy).2, integral_congr fun y hy => h _ (hK.2 y hy).1]

theorem rectBdry_const_mul (Φ : ℂ → ℂ) (k : ℂ) (x₀ x₁ y₀ y₁ : ℝ) :
    rectBdry (fun z => k * Φ z) x₀ x₁ y₀ y₁ = k * rectBdry Φ x₀ x₁ y₀ y₁ := by
  unfold rectBdry
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- **Affine change of variables** `W = p + s z` in boundary integrals. -/
theorem rectBdry_affine (Φ : ℂ → ℂ) (p : ℂ) (s x₀ x₁ y₀ y₁ : ℝ) :
    rectBdry Φ (p.re + s * x₀) (p.re + s * x₁) (p.im + s * y₀) (p.im + s * y₁) =
      (s : ℂ) * rectBdry (fun z => Φ (p + s * z)) x₀ x₁ y₀ y₁ := by
  have hh : ∀ y : ℝ, (∫ x : ℝ in p.re + s * x₀..p.re + s * x₁, Φ (x + (p.im + s * y) * I)) =
      (s : ℂ) * ∫ t : ℝ in x₀..x₁, Φ (p + s * (t + y * I)) := by
    intro y
    rw [← intervalIntegral.smul_integral_comp_add_mul (fun x : ℝ => Φ (x + (p.im + s * y) * I)),
      Complex.real_smul]
    congr 1
    refine integral_congr fun t _ => ?_
    congr 1
    conv_rhs => rw [← Complex.re_add_im p]
    push_cast
    ring
  have hv : ∀ x : ℝ, (∫ y : ℝ in p.im + s * y₀..p.im + s * y₁, Φ ((p.re + s * x : ℝ) + y * I)) =
      (s : ℂ) * ∫ t : ℝ in y₀..y₁, Φ (p + s * (x + t * I)) := by
    intro x
    rw [← intervalIntegral.smul_integral_comp_add_mul
      (fun y : ℝ => Φ ((p.re + s * x : ℝ) + y * I)), Complex.real_smul]
    congr 1
    refine integral_congr fun t _ => ?_
    congr 1
    conv_rhs => rw [← Complex.re_add_im p]
    push_cast
    ring
  unfold rectBdry
  have e0 : ((p.im + s * y₀ : ℝ) : ℂ) = (p.im : ℂ) + s * y₀ := by push_cast; ring
  have e1 : ((p.im + s * y₁ : ℝ) : ℂ) = (p.im : ℂ) + s * y₁ := by push_cast; ring
  simp only [e0, e1]
  have hh0 := hh y₀
  have hh1 := hh y₁
  have hv0 := hv x₀
  have hv1 := hv x₁
  push_cast at hh0 hh1
  rw [hh0, hh1, hv0, hv1]
  ring

/-- The `lam` integrand of a `C¹` function is integrable on a compact subset of its domain. -/
theorem integrableOn_lam {Φ : ℂ → ℂ} {U K : Set ℂ} (hU : IsOpen U) (hΦ : ContDiffOn ℝ 1 Φ U)
    (hK : IsCompact K) (hKU : K ⊆ U) : IntegrableOn (fun z => lam (fderiv ℝ Φ z)) K := by
  have hfd := hΦ.continuousOn_fderiv_of_isOpen hU le_rfl
  have hcont : ContinuousOn (fun z => lam (fderiv ℝ Φ z)) U := by
    unfold lam
    exact (continuousOn_const.mul (hfd.clm_apply continuousOn_const)).sub
      (hfd.clm_apply continuousOn_const)
  exact (hcont.mono hKU).integrableOn_compact hK

end ArithCoh.Jorgenson.Degeneration.PairZero.Stokes
