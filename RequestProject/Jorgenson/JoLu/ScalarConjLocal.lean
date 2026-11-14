module

public import RequestProject.Archimedean.ChartWirtingerCovariance
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Chart-level Stokes for the conjugation of the scalar form

* `wDel G z = conj (∂̄ (conj ∘ G) z)`: the holomorphic Wirtinger derivative
  `∂G = (G_x − i G_y)/2` (`wDel_eq`), with `∂̄ (conj ∘ G) = conj (∂G)` and
  `∂ (conj ∘ G) = conj (∂̄ G)`;
* `wDel_comp`: `∂(G ∘ T) = (∂G)(T) · T'` for complex-differentiable `T`;
* **`integral_wedge_eq_zero`**: for `a` smooth and compactly supported in an open `U` and `c`
  smooth on `U`, `∫ (∂a · ∂̄c − ∂̄a · ∂c) = 0` (the integrand is `(i/2)(a_x c_y − a_y c_x)`,
  an exact form: `∂ₓ(a c_y) − ∂_y(a c_x)`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped ContDiff

namespace ArithCoh.Jorgenson.JoLu.ScalarConj

open ArithCoh.Archimedean

/-- The holomorphic Wirtinger derivative `∂G`, as the conjugate of `∂̄ (conj ∘ G)`. -/
def wDel (G : ℂ → ℂ) (z : ℂ) : ℂ := star (localDbar (star ∘ G) z)

theorem fderiv_star_comp (G : ℂ → ℂ) (z : ℂ) (v : ℂ) :
    fderiv ℝ (star ∘ G) z v = star (fderiv ℝ G z v) := by
  have h : (star ∘ G : ℂ → ℂ) = (Complex.conjCLE : ℂ → ℂ) ∘ G := rfl
  rw [h, Complex.conjCLE.comp_fderiv]
  rfl

theorem localDbar_eq' (G : ℂ → ℂ) (z : ℂ) :
    localDbar G z = (2 : ℂ)⁻¹ * (fderiv ℝ G z 1 + I * fderiv ℝ G z I) := by
  simp only [localDbar, dbarCoefficient_apply]

theorem wDel_eq (G : ℂ → ℂ) (z : ℂ) :
    wDel G z = (2 : ℂ)⁻¹ * (fderiv ℝ G z 1 - I * fderiv ℝ G z I) := by
  rw [wDel, localDbar_eq', fderiv_star_comp, fderiv_star_comp]
  simp only [star_mul', star_add, star_star]
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [star_inv₀]; congr 1; exact Complex.conj_ofNat 2
  have hI : star I = -I := Complex.conj_I
  rw [h2, hI]; ring

theorem localDbar_star_comp (G : ℂ → ℂ) (z : ℂ) :
    localDbar (star ∘ G) z = star (wDel G z) := by
  rw [wDel, star_star]

theorem wDel_star_comp (G : ℂ → ℂ) (z : ℂ) :
    wDel (star ∘ G) z = star (localDbar G z) := by
  have h : (star ∘ (star ∘ G) : ℂ → ℂ) = G := by funext w; simp
  rw [wDel, h]

theorem wDel_eq_of_eventuallyEq {F G : ℂ → ℂ} {z : ℂ} (h : F =ᶠ[𝓝 z] G) :
    wDel F z = wDel G z := by
  rw [wDel_eq, wDel_eq, h.fderiv_eq]

/-- `∂(G ∘ T) = (∂G)(T) · T'`. -/
theorem wDel_comp {G T : ℂ → ℂ} {z a : ℂ} (hG : DifferentiableAt ℝ G (T z))
    (hT : HasDerivAt T a z) : wDel (G ∘ T) z = wDel G (T z) * a := by
  have hs : DifferentiableAt ℝ (star ∘ G) (T z) :=
    (Complex.conjCLE.differentiableAt).comp (T z) hG
  have h := localDbar_comp_of_hasDerivAt hs hT
  rw [wDel, show (star ∘ (G ∘ T) : ℂ → ℂ) = (star ∘ G) ∘ T from rfl, h, star_mul', star_star]
  rfl

theorem wDel_sum {ι : Type*} (s : Finset ι) {A : ι → ℂ → ℂ} {z : ℂ}
    (h : ∀ k ∈ s, DifferentiableAt ℝ (A k) z) :
    wDel (fun w => ∑ k ∈ s, A k w) z = ∑ k ∈ s, wDel (A k) z := by
  simp only [wDel_eq, fderiv_fun_sum h, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]

theorem localDbar_sum {ι : Type*} (s : Finset ι) {A : ι → ℂ → ℂ} {z : ℂ}
    (h : ∀ k ∈ s, DifferentiableAt ℝ (A k) z) :
    localDbar (fun w => ∑ k ∈ s, A k w) z = ∑ k ∈ s, localDbar (A k) z := by
  simp only [localDbar_eq', fderiv_fun_sum h, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib, mul_add]

/-! ### Chart integration by parts -/

/-- A function smooth on an open set containing its topological support is smooth. -/
theorem contDiff_of_contDiffOn_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {U : Set ℂ} (hU : IsOpen U) {g : ℂ → E} (hg : ContDiffOn ℝ n g U)
    (hs : tsupport g ⊆ U) : ContDiff ℝ n g := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact hg.contDiffAt (hU.mem_nhds hz)
  · have h0 : g =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hs h))
    exact contDiffAt_const.congr_of_eventuallyEq h0

theorem integral_fderiv_eq_zero {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (v : ℂ) : (∫ z, fderiv ℝ g z v) = 0 := by
  have hint : Integrable (fun z => fderiv ℝ g z v) :=
    ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hgc.fderiv_apply (𝕜 := ℝ) v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : ℂ => (1 : ℂ)) (g := g) (v := v)
    (by simp)
    (by simpa only [one_mul] using hint)
    (by simpa only [one_mul] using hg.continuous.integrable_of_hasCompactSupport hgc)
    (differentiable_const (1 : ℂ)) (hg.differentiable (by norm_num))
  simpa using h

/-- **Chart Stokes**: `∫ (a_x c_y − a_y c_x) = 0` for `a` smooth with compact support inside
an open `U` on which `c` is smooth. -/
theorem integral_jac_eq_zero {U : Set ℂ} (hU : IsOpen U) {a c : ℂ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (hsupp : tsupport a ⊆ U) (hc : ContDiffOn ℝ ∞ c U) :
    (∫ z, (fderiv ℝ a z 1 * fderiv ℝ c z I - fderiv ℝ a z I * fderiv ℝ c z 1)) = 0 := by
  set b₁ : ℂ → ℂ := fun w => fderiv ℝ c w I
  set b₂ : ℂ → ℂ := fun w => fderiv ℝ c w 1
  set g₁ : ℂ → ℂ := fun w => a w * b₁ w
  set g₂ : ℂ → ℂ := fun w => a w * b₂ w
  have hdc : ContDiffOn ℝ ∞ (fderiv ℝ c) U := hc.fderiv_of_isOpen hU (by simp)
  have hb₁ : ContDiffOn ℝ ∞ b₁ U := hdc.clm_apply contDiffOn_const
  have hb₂ : ContDiffOn ℝ ∞ b₂ U := hdc.clm_apply contDiffOn_const
  have hg₁ : ContDiff ℝ 1 g₁ :=
    contDiff_of_contDiffOn_tsupport hU ((ha.contDiffOn.mul hb₁).of_le (by simp))
      (tsupport_mul_subset_left.trans hsupp)
  have hg₂ : ContDiff ℝ 1 g₂ :=
    contDiff_of_contDiffOn_tsupport hU ((ha.contDiffOn.mul hb₂).of_le (by simp))
      (tsupport_mul_subset_left.trans hsupp)
  have hpt : ∀ z, fderiv ℝ a z 1 * fderiv ℝ c z I - fderiv ℝ a z I * fderiv ℝ c z 1 =
      fderiv ℝ g₁ z 1 - fderiv ℝ g₂ z I := by
    intro z
    by_cases hz : z ∈ tsupport a
    · have hzU : z ∈ U := hsupp hz
      have hcz : ContDiffAt ℝ ∞ c z := hc.contDiffAt (hU.mem_nhds hzU)
      have hda : DifferentiableAt ℝ a z := (ha.differentiable (by simp)) z
      have hdfc : DifferentiableAt ℝ (fderiv ℝ c) z :=
        (hdc.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
      have hb₁' : DifferentiableAt ℝ b₁ z := hdfc.clm_apply (differentiableAt_const _)
      have hb₂' : DifferentiableAt ℝ b₂ z := hdfc.clm_apply (differentiableAt_const _)
      have e₁ : fderiv ℝ g₁ z 1 = a z * fderiv ℝ (fderiv ℝ c) z 1 I + fderiv ℝ a z 1 * b₁ z := by
        have hb : fderiv ℝ b₁ z 1 = fderiv ℝ (fderiv ℝ c) z 1 I := by
          have h := fderiv_clm_apply (u := fun _ : ℂ => (I : ℂ)) hdfc (differentiableAt_const _)
          simp only [b₁]
          rw [h]
          simp
        rw [show g₁ = a * b₁ from rfl, fderiv_mul hda hb₁']
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
          smul_eq_mul]
        rw [hb]
        ring
      have e₂ : fderiv ℝ g₂ z I = a z * fderiv ℝ (fderiv ℝ c) z I 1 + fderiv ℝ a z I * b₂ z := by
        have hb : fderiv ℝ b₂ z I = fderiv ℝ (fderiv ℝ c) z I 1 := by
          have h := fderiv_clm_apply (u := fun _ : ℂ => (1 : ℂ)) hdfc (differentiableAt_const _)
          simp only [b₂]
          rw [h]
          simp
        rw [show g₂ = a * b₂ from rfl, fderiv_mul hda hb₂']
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
          smul_eq_mul]
        rw [hb]
        ring
      have hsym := (hcz.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)) 1 I
      rw [e₁, e₂, hsym]
      simp only [b₁, b₂]
      ring
    · have h0 : a =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hz
      have ha0 : fderiv ℝ a z = 0 := by rw [h0.fderiv_eq]; simp
      have h1 : g₁ =ᶠ[𝓝 z] fun _ => 0 := h0.mono fun w hw => by simp [g₁, hw]
      have h2 : g₂ =ᶠ[𝓝 z] fun _ => 0 := h0.mono fun w hw => by simp [g₂, hw]
      rw [h1.fderiv_eq, h2.fderiv_eq, ha0]
      simp
  simp_rw [hpt]
  have hi : ∀ (g : ℂ → ℂ), ContDiff ℝ 1 g → HasCompactSupport g → ∀ v,
      Integrable (fun z => fderiv ℝ g z v) := fun g hg hgc v =>
    ((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hgc.fderiv_apply (𝕜 := ℝ) v)
  rw [integral_sub (hi g₁ hg₁ hac.mul_right 1) (hi g₂ hg₂ hac.mul_right I),
    integral_fderiv_eq_zero hg₁ hac.mul_right, integral_fderiv_eq_zero hg₂ hac.mul_right, sub_zero]

/-- The Wirtinger form of the integrand: `∂a · ∂̄c − ∂̄a · ∂c = (i/2)(a_x c_y − a_y c_x)`. -/
theorem wDel_mul_localDbar_sub (a c : ℂ → ℂ) (z : ℂ) :
    wDel a z * localDbar c z - localDbar a z * wDel c z =
      (I / 2) * (fderiv ℝ a z 1 * fderiv ℝ c z I - fderiv ℝ a z I * fderiv ℝ c z 1) := by
  rw [wDel_eq, wDel_eq, localDbar_eq', localDbar_eq']
  ring

/-- **Chart Stokes, Wirtinger form**: `∫ (∂a · ∂̄c − ∂̄a · ∂c) = 0`. -/
theorem integral_wedge_eq_zero {U : Set ℂ} (hU : IsOpen U) {a c : ℂ → ℂ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) (hsupp : tsupport a ⊆ U) (hc : ContDiffOn ℝ ∞ c U) :
    (∫ z, (wDel a z * localDbar c z - localDbar a z * wDel c z)) = 0 := by
  simp_rw [wDel_mul_localDbar_sub]
  rw [integral_const_mul, integral_jac_eq_zero hU ha hac hsupp hc, mul_zero]

end ArithCoh.Jorgenson.JoLu.ScalarConj
