module

public import RequestProject.Jorgenson.ForwardSphereSpectrumComplete
public import RequestProject.Jorgenson.ForwardJorgensonGenusZero
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The round sphere Laplacian in the stereographic coordinate of P¹

`stereoInv z = (2 Re z, 2 Im z, |z|² − 1)/(1 + |z|²)` is the inverse stereographic projection
`ℂ → S² \ {(0,0,1)}` (`stereo_stereoInv`: left inverse of `stereo`).

* `stereoInv_conformal` (with `hasDerivAt_stereoInv_re/_im`): `σ⁻¹` is conformal with factor
  `4/(1+|z|²)²`. So the round unit-sphere metric pulls back to `µ_ah = 4|dz|²/(1+|z|²)²`.
* `laplacian_comp_stereoInv`: `Δ_ℂ (f ∘ σ⁻¹)(z) = 4/(1+|z|²)² · (Δ_S f)(σ⁻¹ z)` for every `C²`
  function `f` on `S²`.
* `roundDensity d z = e^d · 4/(1+|z|²)²` is the area density of `µ_d = e^d µ_ah`, and
  `p1Laplacian d F = −ρ_d⁻¹ Δ_ℂ F` is its positive Laplace–Beltrami operator (`d*d`).
  `p1Laplacian_stereoInv`: `Δ_{µ_d}(f ∘ σ⁻¹) = e^{-d} (−Δ_S f) ∘ σ⁻¹`.
  `p1Laplacian_harmonic`: `H n ∘ σ⁻¹` are eigenfunctions with eigenvalue `e^{-d} n(n+1)`. This is
  exactly the rescaling in `metricScaledZeta` / `rescaled_mode_eq`.
* `roundDensity_metrics`: `dAh, dCa, dAr` give `µ_ah = 4|dz|²/(1+|z|²)²`,
  `µ_ca = |dz|²/(π(1+|z|²)²)` and `µ_Ar = e|dz|²/(1+|z|²)²`.
* `integral_roundDensity`: `∫_ℂ ρ_d = 4π e^d = volP1 d`.
-/

@[expose] public noncomputable section

open MvPolynomial Filter Topology Laplacian InnerProductSpace MeasureTheory Metric

namespace ArithCoh.Jorgenson.ForwardSphere.Spectrum

/-! ### Calculus lemmas -/

/-- Diagonal second derivative along a line, in a general real normed space. -/
theorem iteratedFDeriv_two_diag_eq_deriv_deriv_gen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) (v : E) :
    iteratedFDeriv ℝ 2 g x ![v, v] = deriv (deriv fun t : ℝ => g (x + t • v)) 0 := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hcont : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using this.tendsto 0
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (x + t • v) :=
    hcont.eventually ((hg.eventually (by simp)).mono fun y hy =>
      hy.differentiableAt (by norm_num))
  have h1 : (deriv fun t : ℝ => g (x + t • v)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ g (x + t • v) v := by
    filter_upwards [hdiff] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [h1.deriv_eq]
  have hD : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hF : HasFDerivAt (fun y => fderiv ℝ g y v) ((fderiv ℝ g x).comp 0 +
      (fderiv ℝ (fderiv ℝ g) x).flip v) x :=
    hD.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hx0 : x + (0 : ℝ) • v = x := by simp
  have := (hx0 ▸ hF).comp_hasDerivAt (0 : ℝ) (hline 0)
  rw [show (fun t : ℝ => fderiv ℝ g (x + t • v) v) =
    ((fun y => fderiv ℝ g y v) ∘ fun t : ℝ => x + t • v) from rfl, this.deriv]
  simp

/-- Second derivative of `u ∘ γ` for a `C²` function `u` and a `C²` curve `γ`. -/
theorem deriv_deriv_comp_curve {u : E3 → ℝ} {γ γ' : ℝ → E3} {γ'' : E3}
    (hu : ContDiffAt ℝ 2 u (γ 0)) (hγ : ∀ t, HasDerivAt γ (γ' t) t)
    (hγ' : HasDerivAt γ' γ'' 0) :
    deriv (deriv (u ∘ γ)) 0 = fderiv ℝ (fderiv ℝ u) (γ 0) (γ' 0) (γ' 0) +
      fderiv ℝ u (γ 0) γ'' := by
  have hcont : Tendsto γ (𝓝 0) (𝓝 (γ 0)) := (hγ 0).continuousAt.tendsto
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ u (γ t) :=
    hcont.eventually ((hu.eventually (by simp)).mono fun y hy =>
      hy.differentiableAt (by norm_num))
  have h1 : deriv (u ∘ γ) =ᶠ[𝓝 0] fun t => fderiv ℝ u (γ t) (γ' t) := by
    filter_upwards [hdiff] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ t)).deriv
  rw [h1.deriv_eq]
  have hD : DifferentiableAt ℝ (fderiv ℝ u) (γ 0) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc : HasDerivAt (fun t => fderiv ℝ u (γ t)) (fderiv ℝ (fderiv ℝ u) (γ 0) (γ' 0)) 0 :=
    hD.hasFDerivAt.comp_hasDerivAt 0 (hγ 0)
  exact (hc.clm_apply hγ').deriv

/-! ### Second-order radial identities for degree-zero extensions -/

theorem ext0_sym {f : S2 → ℝ} (hf : SphereSmooth f) {p : E3} (hp : p ≠ 0) (v w : E3) :
    fderiv ℝ (fderiv ℝ (ext0 f)) p v w = fderiv ℝ (fderiv ℝ (ext0 f)) p w v :=
  ((hf p hp).isSymmSndFDerivAt (by simp)) v w

/-- Differentiating `∂_r (ext0 f) = 0`: `D²u(p)(w, p) = -Du(p)(w)`. -/
theorem ext0_second_radial {f : S2 → ℝ} (hf : SphereSmooth f) {p : E3} (hp : p ≠ 0)
    (w : E3) : fderiv ℝ (fderiv ℝ (ext0 f)) p w p = -fderiv ℝ (ext0 f) p w := by
  have hD : DifferentiableAt ℝ (fderiv ℝ (ext0 f)) p :=
    ((hf p hp).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hF : HasFDerivAt (fun q => fderiv ℝ (ext0 f) q q)
      ((fderiv ℝ (ext0 f) p).comp (ContinuousLinearMap.id ℝ E3) +
        (fderiv ℝ (fderiv ℝ (ext0 f)) p).flip p) p :=
    hD.hasFDerivAt.clm_apply (hasFDerivAt_id p)
  have hzero : (fun q => fderiv ℝ (ext0 f) q q) =ᶠ[𝓝 p] fun _ => 0 := by
    have hev := (hf p hp).eventually (by simp)
    filter_upwards [hev, eventually_ne_nhds hp] with q hq hq0
    exact fderiv_ext0_radial f (hq.differentiableAt (by norm_num))
  have h0 : HasFDerivAt (fun q => fderiv ℝ (ext0 f) q q) (0 : E3 →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hzero
  have := congrArg (fun L : E3 →L[ℝ] ℝ => L w) (hF.unique h0)
  simp at this
  linarith

/-- The Laplacian computed in an arbitrary orthonormal frame. -/
theorem laplacian_eq_frame (u : E3 → ℝ) (p : E3) (b : Fin 3 → E3) (hb : Orthonormal ℝ b) :
    Δ u p = ∑ i, fderiv ℝ (fderiv ℝ u) p (b i) (b i) := by
  let B := (basisOfOrthonormalOfCardEqFinrank hb (by simp)).toOrthonormalBasis
    (by simpa using hb)
  have hB : ⇑B = b := by simp [B]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u B, hB]
  simp [iteratedFDeriv_two_apply]

/-! ### Inverse stereographic projection -/

/-- A vector of ℝ³ given by coordinates. -/
def vec3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

@[simp] theorem vec3_apply0 (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] theorem vec3_apply1 (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] theorem vec3_apply2 (a b c : ℝ) : vec3 a b c 2 = c := rfl

theorem inner_vec3 (a b c a' b' c' : ℝ) :
    inner ℝ (vec3 a b c) (vec3 a' b' c') = a * a' + b * b' + c * c' := by
  simp [vec3, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem vec3_ext {v : E3} : v = vec3 (v 0) (v 1) (v 2) := by
  ext i; fin_cases i <;> rfl

/-- The unnormalized inverse stereographic map `z ↦ (2x, 2y, |z|² − 1)`, never zero. -/
def phiT (z : ℂ) : E3 := vec3 (2 * z.re) (2 * z.im) (z.re ^ 2 + z.im ^ 2 - 1)

/-- `N(z) = 1 + |z|²`. -/
def Nz (z : ℂ) : ℝ := 1 + z.re ^ 2 + z.im ^ 2

theorem Nz_pos (z : ℂ) : 0 < Nz z := by unfold Nz; positivity

theorem Nz_eq (z : ℂ) : Nz z = 1 + ‖z‖ ^ 2 := by
  rw [Nz, Complex.sq_norm, Complex.normSq_apply]; ring

theorem norm_sq_phiT (z : ℂ) : ‖phiT z‖ ^ 2 = Nz z ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [phiT, Fin.sum_univ_three, Nz, Real.norm_eq_abs, sq_abs]
  ring

theorem phiT_ne_zero (z : ℂ) : phiT z ≠ 0 := by
  intro h
  have := norm_sq_phiT z
  rw [h, norm_zero] at this
  have := Nz_pos z
  nlinarith

/-- **Inverse stereographic projection** `ℂ → S²` from the north pole `(0,0,1)`:
`z ↦ (2 Re z, 2 Im z, |z|² − 1)/(|z|² + 1)`. -/
def stereoInv (z : ℂ) : S2 := sphProj (phiT z)

theorem stereoInv_coe (z : ℂ) : (stereoInv z : E3) =
    vec3 (2 * z.re / Nz z) (2 * z.im / Nz z) ((z.re ^ 2 + z.im ^ 2 - 1) / Nz z) := by
  have hn : ‖phiT z‖ = Nz z := by
    have h := norm_sq_phiT z
    have := Nz_pos z
    nlinarith [norm_nonneg (phiT z), sq_nonneg (‖phiT z‖ - Nz z), sq_nonneg (‖phiT z‖ + Nz z)]
  rw [stereoInv, coe_sphProj (phiT_ne_zero z), hn]
  ext i; fin_cases i <;> simp [phiT] <;> field_simp

/-- Stereographic projection `S² \ {N} → ℂ`, `ω ↦ (ω₀ + i ω₁)/(1 − ω₂)`. -/
def stereo (ω : S2) : ℂ := ⟨(ω : E3) 0 / (1 - (ω : E3) 2), (ω : E3) 1 / (1 - (ω : E3) 2)⟩

theorem stereo_stereoInv (z : ℂ) : stereo (stereoInv z) = z := by
  have hN := Nz_pos z
  have h1 : 1 - (z.re ^ 2 + z.im ^ 2 - 1) / Nz z = 2 / Nz z := by
    unfold Nz at *; field_simp; ring
  apply Complex.ext <;> simp only [stereo, stereoInv_coe, vec3_apply0, vec3_apply1,
    vec3_apply2, h1] <;> field_simp

/-- The orthonormal frame at `stereoInv z`: two tangent vectors and the normal. -/
def frame (z : ℂ) : Fin 3 → E3 :=
  ![vec3 ((1 - z.re ^ 2 + z.im ^ 2) / Nz z) (-2 * z.re * z.im / Nz z) (2 * z.re / Nz z),
    vec3 (-2 * z.re * z.im / Nz z) ((1 + z.re ^ 2 - z.im ^ 2) / Nz z) (2 * z.im / Nz z),
    vec3 (2 * z.re / Nz z) (2 * z.im / Nz z) ((z.re ^ 2 + z.im ^ 2 - 1) / Nz z)]

theorem frame_orthonormal (z : ℂ) : Orthonormal ℝ (frame z) := by
  have hN := (Nz_pos z).ne'
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    (show inner ℝ (vec3 _ _ _) (vec3 _ _ _) = _
     rw [inner_vec3]; simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       if_true, Fin.reduceEq, if_false]
     field_simp; unfold Nz; ring)

theorem curve_re (z : ℂ) (t : ℝ) :
    phiT (z + t • (1 : ℂ)) = phiT z + t • vec3 2 0 (2 * z.re) + t ^ 2 • vec3 0 0 1 := by
  ext i; fin_cases i <;> simp [phiT] <;> ring

theorem curve_im (z : ℂ) (t : ℝ) :
    phiT (z + t • Complex.I) = phiT z + t • vec3 0 2 (2 * z.im) + t ^ 2 • vec3 0 0 1 := by
  ext i; fin_cases i <;> simp [phiT] <;> ring

theorem decomp_re (z : ℂ) :
    vec3 2 0 (2 * z.re) = (2 * z.re / Nz z) • phiT z + (2 : ℝ) • frame z 0 := by
  have hN := (Nz_pos z).ne'
  ext i; fin_cases i <;> simp [phiT, frame] <;> field_simp <;> unfold Nz <;> ring

theorem decomp_im (z : ℂ) :
    vec3 0 2 (2 * z.im) = (2 * z.im / Nz z) • phiT z + (2 : ℝ) • frame z 1 := by
  have hN := (Nz_pos z).ne'
  ext i; fin_cases i <;> simp [phiT, frame] <;> field_simp <;> unfold Nz <;> ring

theorem decomp_normal (z : ℂ) : frame z 2 = (Nz z)⁻¹ • phiT z := by
  have hN := (Nz_pos z).ne'
  ext i; fin_cases i <;> simp [phiT, frame] <;> field_simp

theorem decomp_e3 (z : ℂ) :
    (4 : ℝ) • vec3 0 0 1 = (8 * z.re / Nz z) • frame z 0 + (8 * z.im / Nz z) • frame z 1 -
      (4 * (1 - z.re ^ 2 - z.im ^ 2) / Nz z ^ 2) • phiT z := by
  have hN := (Nz_pos z).ne'
  ext i; fin_cases i <;> simp [phiT, frame] <;> field_simp <;> unfold Nz <;> ring

theorem contDiff_phiT : ContDiff ℝ 2 phiT := by
  rw [contDiff_piLp]
  intro i
  have hre : ContDiff ℝ 2 (fun x : ℂ => x.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 2 (fun x : ℂ => x.im) := Complex.imCLM.contDiff
  fin_cases i
  · exact contDiff_const.mul hre
  · exact contDiff_const.mul him
  · exact ((hre.pow 2).add (him.pow 2)).sub contDiff_const

theorem curve_hasDerivAt (p A e : E3) (t : ℝ) :
    HasDerivAt (fun t : ℝ => p + t • A + t ^ 2 • e) (A + (2 * t) • e) t := by
  have h1 := ((hasDerivAt_id t).smul_const A).const_add p
  have h2 := (hasDerivAt_pow 2 t).smul_const e
  convert h1.add h2 using 1; simp

theorem curve_deriv_hasDerivAt (A e : E3) :
    HasDerivAt (fun t : ℝ => A + (2 * t) • e) ((2 : ℝ) • e) 0 := by
  have := (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const e).const_add A
  simpa using this

/-- Second derivative of the degree-zero extension along a parabola through `p`. -/
theorem deriv_deriv_ext0_parabola {f : S2 → ℝ} (hf : SphereSmooth f) {p : E3} (hp : p ≠ 0)
    (A e : E3) :
    deriv (deriv fun t : ℝ => ext0 f (p + t • A + t ^ 2 • e)) 0 =
      fderiv ℝ (fderiv ℝ (ext0 f)) p A A + fderiv ℝ (ext0 f) p ((2 : ℝ) • e) := by
  have h := deriv_deriv_comp_curve (u := ext0 f) (γ := fun t : ℝ => p + t • A + t ^ 2 • e)
    (γ' := fun t => A + (2 * t) • e) (γ'' := (2 : ℝ) • e) (by simpa using hf p hp)
    (curve_hasDerivAt p A e) (curve_deriv_hasDerivAt A e)
  simpa using h

/-- **The spherical Laplacian in the stereographic chart**: for `f ∈ C²(S²)`,
`Δ_ℂ (f ∘ σ⁻¹)(z) = 4/(1+|z|²)² · (Δ_S f)(σ⁻¹ z)`. -/
theorem laplacian_comp_stereoInv {f : S2 → ℝ} (hf : SphereSmooth f) (z : ℂ) :
    Δ (fun w => f (stereoInv w)) z =
      4 / (1 + ‖z‖ ^ 2) ^ 2 * sphericalLaplacian f (stereoInv z) := by
  have hp : phiT z ≠ 0 := phiT_ne_zero z
  have hN := (Nz_pos z).ne'
  have hfun : (fun w => f (stereoInv w)) = ext0 f ∘ phiT := rfl
  have hcd : ContDiffAt ℝ 2 (ext0 f ∘ phiT) z :=
    (hf (phiT z) hp).comp z contDiff_phiT.contDiffAt
  rw [hfun, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only
  rw [iteratedFDeriv_two_diag_eq_deriv_deriv_gen hcd,
    iteratedFDeriv_two_diag_eq_deriv_deriv_gen hcd]
  have hre : (fun t : ℝ => (ext0 f ∘ phiT) (z + t • (1 : ℂ))) =
      fun t => ext0 f (phiT z + t • vec3 2 0 (2 * z.re) + t ^ 2 • vec3 0 0 1) := by
    funext t; simp only [Function.comp_apply, curve_re]
  have him : (fun t : ℝ => (ext0 f ∘ phiT) (z + t • Complex.I)) =
      fun t => ext0 f (phiT z + t • vec3 0 2 (2 * z.im) + t ^ 2 • vec3 0 0 1) := by
    funext t; simp only [Function.comp_apply, curve_im]
  rw [hre, him, deriv_deriv_ext0_parabola hf hp, deriv_deriv_ext0_parabola hf hp,
    decomp_re, decomp_im]
  have hDp : fderiv ℝ (ext0 f) (phiT z) (phiT z) = 0 :=
    fderiv_ext0_radial f ((hf _ hp).differentiableAt (by norm_num))
  have hBp : ∀ w, fderiv ℝ (fderiv ℝ (ext0 f)) (phiT z) w (phiT z) =
      -fderiv ℝ (ext0 f) (phiT z) w := ext0_second_radial hf hp
  have hBp' : ∀ w, fderiv ℝ (fderiv ℝ (ext0 f)) (phiT z) (phiT z) w =
      -fderiv ℝ (ext0 f) (phiT z) w := fun w => by rw [ext0_sym hf hp, hBp]
  have hlap := laplacian_eq_frame (ext0 f) (phiT z) (frame z) (frame_orthonormal z)
  rw [Fin.sum_univ_three, decomp_normal, laplacian_ext0 f hp, inv_pow, norm_sq_phiT] at hlap
  have he3 := congrArg (fderiv ℝ (ext0 f) (phiT z)) (decomp_e3 z)
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hDp, mul_zero, sub_zero] at he3
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, hBp, hBp', hDp, neg_zero, mul_zero, zero_add, add_zero] at hlap ⊢
  have hst : stereoInv z = sphProj (phiT z) := rfl
  rw [hst, ← Nz_eq]
  have hB : fderiv ℝ (fderiv ℝ (ext0 f)) (phiT z) (frame z 0) (frame z 0) +
      fderiv ℝ (fderiv ℝ (ext0 f)) (phiT z) (frame z 1) (frame z 1) =
        sphericalLaplacian f (sphProj (phiT z)) / Nz z ^ 2 := by
    rw [← hlap, div_eq_inv_mul]
  linear_combination he3 + 4 * hB

/-! ### The pulled-back metric is `4|dz|²/(1+|z|²)²` -/

theorem norm_phiT (z : ℂ) : ‖phiT z‖ = Nz z := by
  have h := norm_sq_phiT z
  have := Nz_pos z
  nlinarith [norm_nonneg (phiT z), sq_nonneg (‖phiT z‖ - Nz z), sq_nonneg (‖phiT z‖ + Nz z)]

theorem stereoInv_eq_smul (w : ℂ) : (stereoInv w : E3) = (Nz w)⁻¹ • phiT w := by
  rw [stereoInv, coe_sphProj (phiT_ne_zero w), norm_phiT]

/-- The real partial derivative of `σ⁻¹` is `(2/(1+|z|²)) b₁`. -/
theorem hasDerivAt_stereoInv_re (z : ℂ) :
    HasDerivAt (fun t : ℝ => (stereoInv (z + t • (1 : ℂ)) : E3))
      ((2 / Nz z) • frame z 0) 0 := by
  have hN := (Nz_pos z).ne'
  have hfun : (fun t : ℝ => (stereoInv (z + t • (1 : ℂ)) : E3)) = fun t =>
      (Nz z + 2 * z.re * t + t ^ 2)⁻¹ • (phiT z + t • vec3 2 0 (2 * z.re) + t ^ 2 • vec3 0 0 1) := by
    funext t
    rw [stereoInv_eq_smul, curve_re]
    congr 2
    simp [Nz]; ring
  rw [hfun]
  have hq : HasDerivAt (fun t : ℝ => Nz z + 2 * z.re * t + t ^ 2) (2 * z.re) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * z.re)).const_add (Nz z)).add
      (hasDerivAt_pow 2 (0 : ℝ))
    simpa using this
  have hinv := hq.inv (by simpa using hN)
  have h := hinv.smul (curve_hasDerivAt (phiT z) (vec3 2 0 (2 * z.re)) (vec3 0 0 1) 0)
  convert h using 1
  rw [show (2 / Nz z) • frame z 0 = (Nz z)⁻¹ • ((2 : ℝ) • frame z 0) by
    rw [smul_smul]; congr 1; field_simp]
  have hd := decomp_re z
  rw [show (2 : ℝ) • frame z 0 = vec3 2 0 (2 * z.re) - (2 * z.re / Nz z) • phiT z by
    rw [hd]; abel]
  simp only [mul_zero, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  simp only [Pi.inv_apply, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  congr 2
  field_simp

/-- The imaginary partial derivative of `σ⁻¹` is `(2/(1+|z|²)) b₂`. -/
theorem hasDerivAt_stereoInv_im (z : ℂ) :
    HasDerivAt (fun t : ℝ => (stereoInv (z + t • Complex.I) : E3))
      ((2 / Nz z) • frame z 1) 0 := by
  have hN := (Nz_pos z).ne'
  have hfun : (fun t : ℝ => (stereoInv (z + t • Complex.I) : E3)) = fun t =>
      (Nz z + 2 * z.im * t + t ^ 2)⁻¹ • (phiT z + t • vec3 0 2 (2 * z.im) + t ^ 2 • vec3 0 0 1) := by
    funext t
    rw [stereoInv_eq_smul, curve_im]
    congr 2
    simp [Nz]; ring
  rw [hfun]
  have hq : HasDerivAt (fun t : ℝ => Nz z + 2 * z.im * t + t ^ 2) (2 * z.im) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * z.im)).const_add (Nz z)).add
      (hasDerivAt_pow 2 (0 : ℝ))
    simpa using this
  have hinv := hq.inv (by simpa using hN)
  have h := hinv.smul (curve_hasDerivAt (phiT z) (vec3 0 2 (2 * z.im)) (vec3 0 0 1) 0)
  convert h using 1
  rw [show (2 / Nz z) • frame z 1 = (Nz z)⁻¹ • ((2 : ℝ) • frame z 1) by
    rw [smul_smul]; congr 1; field_simp]
  have hd := decomp_im z
  rw [show (2 : ℝ) • frame z 1 = vec3 0 2 (2 * z.im) - (2 * z.im / Nz z) • phiT z by
    rw [hd]; abel]
  simp only [mul_zero, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
  simp only [Pi.inv_apply, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  congr 2
  field_simp

/-- **σ⁻¹ is conformal with factor `4/(1+|z|²)²`**: its two partial derivatives are orthogonal
with squared length `4/(1+|z|²)²`; i.e. the round metric of `S²` pulls back to
`4|dz|²/(1+|z|²)²`, the metric `µ_ah` of area `4π`. -/
theorem stereoInv_conformal (z : ℂ) :
    ‖(2 / Nz z) • frame z 0‖ ^ 2 = 4 / (1 + ‖z‖ ^ 2) ^ 2 ∧
      ‖(2 / Nz z) • frame z 1‖ ^ 2 = 4 / (1 + ‖z‖ ^ 2) ^ 2 ∧
      inner ℝ ((2 / Nz z) • frame z 0) ((2 / Nz z) • frame z 1) = 0 := by
  have ho := frame_orthonormal z
  have hN := Nz_pos z
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, mul_pow, ho.1 0, ← Nz_eq, Real.norm_of_nonneg (by positivity)]; ring
  · rw [norm_smul, mul_pow, ho.1 1, ← Nz_eq, Real.norm_of_nonneg (by positivity)]; ring
  · rw [real_inner_smul_left, real_inner_smul_right, ho.2 (by decide : (0 : Fin 3) ≠ 1)]
    ring

/-! ### The Laplacian of the metrics `µ_d = e^d µ_ah` on P¹ -/

/-- Area density, in the coordinate `z` of `P¹ = ℂ ∪ {∞}`, of the metric `µ_d = e^d µ_ah`:
`µ_d = e^d · 4|dz|²/(1+|z|²)²`. `d = 0` is the round metric `µ_ah` (the pull-back of the unit
sphere by `σ⁻¹`, area `4π`). -/
def roundDensity (d : ℝ) (z : ℂ) : ℝ := Real.exp d * (4 / (1 + ‖z‖ ^ 2) ^ 2)

/-- The (positive) Laplace–Beltrami operator `Δ_d = d*d` of the conformal metric
`roundDensity d · |dz|²` on functions in the chart `ℂ`: `Δ_d F = -(ρ_d)⁻¹ (∂ₓ² + ∂ᵧ²) F`. -/
def p1Laplacian (d : ℝ) (F : ℂ → ℝ) (z : ℂ) : ℝ := -(roundDensity d z)⁻¹ * Δ F z

/-- **Identification of the operator**: in the stereographic chart, `Δ_{µ_d}` of `f ∘ σ⁻¹` is
`e^{-d}` times `-Δ_S f`, for every `C²` function `f` on `S²`. -/
theorem p1Laplacian_stereoInv {f : S2 → ℝ} (hf : SphereSmooth f) (d : ℝ) (z : ℂ) :
    p1Laplacian d (fun w => f (stereoInv w)) z =
      Real.exp (-d) * -sphericalLaplacian f (stereoInv z) := by
  rw [p1Laplacian, laplacian_comp_stereoInv hf, roundDensity, Real.exp_neg]
  have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  field_simp

/-- **Spectrum of `Δ_{µ_d}`**: `Y ∘ σ⁻¹` for `Y ∈ H n` is an eigenfunction of the P¹ Laplacian of
`µ_d` with eigenvalue `e^{-d} n(n+1)`, the rescaled spectrum used by `metricScaledZeta`
(see `rescaled_mode_eq`). -/
theorem p1Laplacian_harmonic (d : ℝ) {n : ℕ} {Y : Poly3} (hY : Y ∈ H n) (z : ℂ) :
    p1Laplacian d (fun w => restr Y (stereoInv w)) z =
      (Real.exp (-d) * originalSphereScalarEigenvalue n) * restr Y (stereoInv z) := by
  rw [p1Laplacian_stereoInv (sphereSmooth_restr (mem_H.mp hY).1),
    sphericalLaplacian_harmonic hY]
  unfold originalSphereScalarEigenvalue; ring

/-- For the round metric `µ_ah` (`d = dAh = 0`) the eigenvalues are exactly `n(n+1)`. -/
theorem p1Laplacian_harmonic_ah {n : ℕ} {Y : Poly3} (hY : Y ∈ H n) (z : ℂ) :
    p1Laplacian dAh (fun w => restr Y (stereoInv w)) z =
      originalSphereScalarEigenvalue n * restr Y (stereoInv z) := by
  rw [p1Laplacian_harmonic dAh hY, dAh, neg_zero, Real.exp_zero, one_mul]

/-- The three metrics of the paper in the chart: `µ_ah = 4|dz|²/(1+|z|²)²`,
`µ_ca = µ_ah/(4π) = |dz|²/(π(1+|z|²)²)`, `µ_Ar = (e/4) µ_ah = e|dz|²/(1+|z|²)²`. -/
theorem roundDensity_metrics (z : ℂ) :
    roundDensity dAh z = 4 / (1 + ‖z‖ ^ 2) ^ 2 ∧
      roundDensity dCa z = 1 / (Real.pi * (1 + ‖z‖ ^ 2) ^ 2) ∧
      roundDensity dAr z = Real.exp 1 / (1 + ‖z‖ ^ 2) ^ 2 := by
  have h1 : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp [roundDensity, dAh]
  · rw [roundDensity, dCa_metric]; field_simp
  · rw [roundDensity, dAr_metric]; field_simp

theorem integral_radial_density (d : ℝ) :
    ∫ r in Set.Ioi (0 : ℝ), r * (Real.exp d * (4 / (1 + r ^ 2) ^ 2)) = 2 * Real.exp d := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun r : ℝ => -(2 * Real.exp d) / (1 + r ^ 2))
      (x * (Real.exp d * (4 / (1 + x ^ 2) ^ 2))) x := by
    intro x _
    have hx : (1 + x ^ 2) ≠ 0 := by positivity
    have := ((hasDerivAt_pow 2 x).const_add 1).inv hx |>.const_mul (-(2 * Real.exp d))
    convert this using 1
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    field_simp
    try ring
  have hcont : ContinuousWithinAt (fun r : ℝ => -(2 * Real.exp d) / (1 + r ^ 2)) (Set.Ici 0) 0 :=
    (continuous_const.div (by fun_prop) fun r => by positivity).continuousWithinAt
  have hlim : Tendsto (fun r : ℝ => -(2 * Real.exp d) / (1 + r ^ 2)) atTop (𝓝 0) := by
    apply Tendsto.div_atTop tendsto_const_nhds
    exact tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun x hx => by have : (0 : ℝ) < x := hx; positivity) hlim]
  simp

/-- **Total area**: `∫_ℂ ρ_d = 4π e^d = volP1 d`, the volume used in `ForwardJorgensonGenusZero`. -/
theorem integral_roundDensity (d : ℝ) : ∫ z : ℂ, roundDensity d z = volP1 d := by
  rw [← Complex.integral_comp_polarCoord_symm]
  have hset : ∫ p in polarCoord.target, p.1 • roundDensity d (Complex.polarCoord.symm p) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (p.1 * (Real.exp d * (4 / (1 + p.1 ^ 2) ^ 2))) * (fun _ : ℝ => (1 : ℝ)) p.2 := by
    rw [polarCoord_target]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have : 0 < p.1 := hp.1
    simp [roundDensity, abs_of_pos this]
  rw [hset, Measure.volume_eq_prod, setIntegral_prod_mul
    (fun r : ℝ => r * (Real.exp d * (4 / (1 + r ^ 2) ^ 2))) (fun _ : ℝ => (1 : ℝ)),
    integral_radial_density]
  simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
    Real.volume_real_Ioo, smul_eq_mul, mul_one]
  rw [volP1]
  have : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [max_eq_left (by linarith [Real.pi_pos]), this]
  ring

end ArithCoh.Jorgenson.ForwardSphere.Spectrum
