module

public import RequestProject.Jorgenson.ForwardSphereSpectrum
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Completeness of the sphere spectrum: symmetry of Δ_S and classification of eigenfunctions

`SphereSmooth f` means that the degree-zero extension `ext0 f = f ∘ (y ↦ y/|y|)` is `C²` on
`ℝ³ \ {0}` (equivalently, `f` is a `C²` function on `S²`).

* `integral_laplacian_mul_sub`: Green's identity `∫ (ΔF·G − F·ΔG) = 0` on ℝ³ for compactly
  supported `C²` functions (two integrations by parts per coordinate).
* `sphericalLaplacian_symm`: `∫_{S²} (Δ_S f · h − f · Δ_S h) dσ = 0` for `C²` `f, h`. Proof:
  apply Green to `F = ext0 f · ψ`, `G = ext0 h · ψ` with a radial cutoff `ψ = bump(|x|²)`
  supported in an annulus. The cross terms vanish (`∂_r ext0 = 0`), the `Δψ` terms cancel,
  and `Δ ext0 f = |x|⁻² (Δ_S f)(x/|x|)` (`laplacian_ext0`). Polar coordinates
  (`integral_polar`) then factor out the positive radial integral `radial_bump_pos`.
* `smooth_eigenfunction_classification`: a `C²` eigenfunction of `-Δ_S` is `0` or the
  restriction of some `Y ∈ H n` with eigenvalue `n(n+1)`. This uses symmetry, orthogonality,
  `L²` completeness (`eq_zero_of_orthogonal_harmonics`) and the orthogonal projection onto the
  finite-dimensional `H n`.
* `sphere_spectrum_eq`, `sphere_eigenspace_eq`: the spectrum is exactly `{n(n+1)}`, and the
  eigenspace of `n(n+1)` is `sphericalHarmonics n`, of dimension `2n+1`.
-/

@[expose] public noncomputable section

open MvPolynomial Filter Topology Laplacian InnerProductSpace MeasureTheory Metric

namespace ArithCoh.Jorgenson.ForwardSphere.Spectrum

/-! ### Second derivatives along lines -/

theorem line_hasDerivAt (x e : E3) (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • e) e t := by
  simpa using ((hasDerivAt_id t).smul_const e).const_add x

/-- First and second derivative of a `C²` function along a line. -/
theorem line_data {F : E3 → ℝ} {x : E3} (hF : ContDiffAt ℝ 2 F x) (e : E3) :
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => F (x + t • e)) (fderiv ℝ F (x + t • e) e) t) ∧
      HasDerivAt (fun t : ℝ => fderiv ℝ F (x + t • e) e) (iteratedFDeriv ℝ 2 F x ![e, e]) 0 := by
  have hcont : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
    have : Continuous (fun t : ℝ => x + t • e) := by fun_prop
    simpa using this.tendsto 0
  refine ⟨?_, ?_⟩
  · filter_upwards [hcont.eventually ((hF.eventually (by simp)).mono fun y hy =>
      hy.differentiableAt (by norm_num))] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (line_hasDerivAt x e t)
  · have hD : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hFd : HasFDerivAt (fun y => fderiv ℝ F y e) ((fderiv ℝ F x).comp 0 +
        (fderiv ℝ (fderiv ℝ F) x).flip e) x :=
      hD.hasFDerivAt.clm_apply (hasFDerivAt_const e x)
    have hx0 : x + (0 : ℝ) • e = x := by simp
    have := (hx0 ▸ hFd).comp_hasDerivAt (0 : ℝ) (line_hasDerivAt x e 0)
    rw [iteratedFDeriv_two_apply]
    convert this using 1
    simp

/-- **Product rule for the second derivative along a line.** -/
theorem iteratedFDeriv_two_mul_diag {F G : E3 → ℝ} {x : E3} (hF : ContDiffAt ℝ 2 F x)
    (hG : ContDiffAt ℝ 2 G x) (e : E3) :
    iteratedFDeriv ℝ 2 (fun y => F y * G y) x ![e, e] =
      iteratedFDeriv ℝ 2 F x ![e, e] * G x + 2 * (fderiv ℝ F x e * fderiv ℝ G x e) +
        F x * iteratedFDeriv ℝ 2 G x ![e, e] := by
  rw [iteratedFDeriv_two_diag_eq_deriv_deriv (hF.mul hG)]
  obtain ⟨hF1, hF2⟩ := line_data hF e
  obtain ⟨hG1, hG2⟩ := line_data hG e
  have hd : (deriv fun t : ℝ => F (x + t • e) * G (x + t • e)) =ᶠ[𝓝 0]
      fun t => fderiv ℝ F (x + t • e) e * G (x + t • e) +
        F (x + t • e) * fderiv ℝ G (x + t • e) e := by
    filter_upwards [hF1, hG1] with t h1 h2
    exact (h1.mul h2).deriv
  rw [hd.deriv_eq]
  have h0F := hF1.self_of_nhds
  have h0G := hG1.self_of_nhds
  have := (hF2.mul h0G).add (h0F.mul hG2)
  have h' : deriv (fun t : ℝ => fderiv ℝ F (x + t • e) e * G (x + t • e) +
      F (x + t • e) * fderiv ℝ G (x + t • e) e) 0 = _ := this.deriv
  rw [h']
  simp only [zero_smul, add_zero]
  ring

/-- **Product rule for the Laplacian.** -/
theorem laplacian_mul {F G : E3 → ℝ} {x : E3} (hF : ContDiffAt ℝ 2 F x)
    (hG : ContDiffAt ℝ 2 G x) :
    Δ (fun y => F y * G y) x = Δ F x * G x +
      2 * ∑ i : Fin 3, fderiv ℝ F x (unitVec i) * fderiv ℝ G x (unitVec i) + F x * Δ G x := by
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
    EuclideanSpace.basisFun_apply]
  simp only [iteratedFDeriv_two_mul_diag hF hG, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul]

/-! ### Scaling of the Laplacian -/

theorem laplacian_comp_smul (g : E3 → ℝ) {t : ℝ} (ht : t ≠ 0) (y : E3) :
    Δ (fun z => g (t • z)) y = t ^ 2 * Δ g (t • y) := by
  let L : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.smulLeft (Units.mk0 t ht)
  have hL : ∀ z, L z = t • z := fun z => rfl
  have hcomp : (fun z => g (t • z)) = g ∘ L := by funext z; simp [hL]
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
    EuclideanSpace.basisFun_apply, hcomp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := L.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (Set.mem_univ (L y)) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply, hL]
  have hv : (fun j : Fin 2 => (L : E3 →L[ℝ] E3) (![unitVec i, unitVec i] j)) =
      fun j => t • ![unitVec i, unitVec i] j := by
    funext j; fin_cases j <;> rfl
  rw [hv, ContinuousMultilinearMap.map_smul_univ]
  simp [smul_eq_mul, sq]

/-! ### Green's identity on ℝ³ -/

/-- The partial derivative `∂ᵢ H`. -/
def pd (i : Fin 3) (H : E3 → ℝ) : E3 → ℝ := fun y => fderiv ℝ H y (unitVec i)

theorem laplacian_eq_sum_pd {F : E3 → ℝ} {x : E3} (hF : ContDiffAt ℝ 2 F x) :
    Δ F x = ∑ i : Fin 3, fderiv ℝ (pd i F) x (unitVec i) := by
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ),
    EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hD : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hFd : HasFDerivAt (pd i F) ((fderiv ℝ F x).comp 0 +
      (fderiv ℝ (fderiv ℝ F) x).flip (unitVec i)) x :=
    hD.hasFDerivAt.clm_apply (hasFDerivAt_const (unitVec i) x)
  rw [hFd.fderiv, iteratedFDeriv_two_apply]
  simp

theorem contDiff_pd {H : E3 → ℝ} (hH : ContDiff ℝ 2 H) (i : Fin 3) : ContDiff ℝ 1 (pd i H) :=
  (hH.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem continuous_fderiv_pd {H : E3 → ℝ} (hH : ContDiff ℝ 2 H) (i j : Fin 3) :
    Continuous fun y => fderiv ℝ (pd i H) y (unitVec j) :=
  ((contDiff_pd hH i).continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem hasCompactSupport_pd {H : E3 → ℝ} (hH : HasCompactSupport H) (i : Fin 3) :
    HasCompactSupport (pd i H) := hH.fderiv_apply (𝕜 := ℝ) (unitVec i)

/-- **Green's identity** on ℝ³ for compactly supported `C²` functions:
`∫ (ΔF · G − F · ΔG) = 0`. -/
theorem integral_laplacian_mul_sub {F G : E3 → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G)
    (hFc : HasCompactSupport F) (hGc : HasCompactSupport G) :
    ∫ x, (Δ F x * G x - F x * Δ G x) = 0 := by
  have hpt : ∀ x, Δ F x * G x - F x * Δ G x = ∑ i : Fin 3,
      (G x * fderiv ℝ (pd i F) x (unitVec i) - F x * fderiv ℝ (pd i G) x (unitVec i)) := by
    intro x
    rw [laplacian_eq_sum_pd hF.contDiffAt, laplacian_eq_sum_pd hG.contDiffAt, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hpt]
  have hint1 : ∀ i : Fin 3, Integrable fun x => G x * fderiv ℝ (pd i F) x (unitVec i) :=
    fun i => (hG.continuous.mul (continuous_fderiv_pd hF i i)).integrable_of_hasCompactSupport
      (hGc.mul_right)
  have hint2 : ∀ i : Fin 3, Integrable fun x => F x * fderiv ℝ (pd i G) x (unitVec i) :=
    fun i => (hF.continuous.mul (continuous_fderiv_pd hG i i)).integrable_of_hasCompactSupport
      (hFc.mul_right)
  rw [integral_finset_sum (f := fun i x => G x * fderiv ℝ (pd i F) x (unitVec i) -
    F x * fderiv ℝ (pd i G) x (unitVec i)) Finset.univ fun i _ => (hint1 i).sub (hint2 i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_sub (hint1 i) (hint2 i)]
  have hdF : Differentiable ℝ (pd i F) := (contDiff_pd hF i).differentiable (by norm_num)
  have hdG : Differentiable ℝ (pd i G) := (contDiff_pd hG i).differentiable (by norm_num)
  have hcF := (contDiff_pd hF i).continuous
  have hcG := (contDiff_pd hG i).continuous
  have hpp : Integrable fun x => pd i G x * pd i F x :=
    (hcG.mul hcF).integrable_of_hasCompactSupport (hasCompactSupport_pd hGc i).mul_right
  have e1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := G) (g := pd i F) (v := unitVec i) hpp (hint1 i)
    ((hG.continuous.mul hcF).integrable_of_hasCompactSupport hGc.mul_right)
    (hG.differentiable (by norm_num)) hdF
  have e2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := F) (g := pd i G) (v := unitVec i)
    ((hcF.mul hcG).integrable_of_hasCompactSupport (hasCompactSupport_pd hFc i).mul_right)
    (hint2 i) ((hF.continuous.mul hcG).integrable_of_hasCompactSupport hFc.mul_right)
    (hF.differentiable (by norm_num)) hdG
  have e3 : ∫ x, pd i F x * pd i G x = ∫ x, pd i G x * pd i F x := by
    congr 1; funext x; ring
  change ∫ x, G x * fderiv ℝ (pd i F) x (unitVec i) = -∫ x, pd i G x * pd i F x at e1
  change ∫ x, F x * fderiv ℝ (pd i G) x (unitVec i) = -∫ x, pd i F x * pd i G x at e2
  rw [e1, e2, e3]; ring

/-! ### Degree-zero extensions -/

/-- The degree-zero homogeneous extension `y ↦ f (y/|y|)` of a function on `S²`. -/
def ext0 (f : S2 → ℝ) : E3 → ℝ := fun y => f (sphProj y)

/-- `f` is `C²` on `S²`: its degree-zero extension is `C²` on `ℝ³ \ {0}`. -/
def SphereSmooth (f : S2 → ℝ) : Prop := ∀ y : E3, y ≠ 0 → ContDiffAt ℝ 2 (ext0 f) y

theorem sphProj_smul {t : ℝ} (ht : 0 < t) (y : E3) : sphProj (t • y) = sphProj y := by
  by_cases hy : y = 0
  · simp [hy]
  have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
  unfold sphProj
  rw [dif_neg hty, dif_neg hy]
  apply Subtype.ext
  simp only [norm_smul, Real.norm_of_nonneg ht.le, smul_smul]
  congr 1
  have : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  field_simp

theorem sphProj_coe (ω : S2) : sphProj (ω : E3) = ω := by
  have h1 : ‖(ω : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  unfold sphProj
  rw [dif_neg (ne_zero_of_S2 ω)]
  apply Subtype.ext
  simp [h1]

theorem coe_sphProj {y : E3} (hy : y ≠ 0) : (sphProj y : E3) = ‖y‖⁻¹ • y := by
  unfold sphProj; rw [dif_neg hy]

theorem ext0_smul (f : S2 → ℝ) {t : ℝ} (ht : 0 < t) (y : E3) : ext0 f (t • y) = ext0 f y := by
  simp [ext0, sphProj_smul ht]

theorem ext0_coe (f : S2 → ℝ) (ω : S2) : ext0 f ω = f ω := by simp [ext0, sphProj_coe]

/-- The Euclidean Laplacian of the degree-zero extension is `|y|⁻² (Δ_S f)(y/|y|)`. -/
theorem laplacian_ext0 (f : S2 → ℝ) {y : E3} (hy : y ≠ 0) :
    Δ (ext0 f) y = ‖y‖⁻¹ ^ 2 * sphericalLaplacian f (sphProj y) := by
  have ht : 0 < ‖y‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hy)
  have h1 : ext0 f = fun z => ext0 f (‖y‖⁻¹ • z) := by
    funext z; rw [ext0_smul f ht]
  conv_lhs => rw [h1]
  rw [laplacian_comp_smul (ext0 f) ht.ne', ← coe_sphProj hy]
  rfl

theorem fderiv_ext0_radial (f : S2 → ℝ) {y : E3} (hd : DifferentiableAt ℝ (ext0 f) y) :
    fderiv ℝ (ext0 f) y y = 0 := by
  have hd' : HasFDerivAt (ext0 f) (fderiv ℝ (ext0 f) y) (y + (0 : ℝ) • y) := by
    simpa using hd.hasFDerivAt
  have h1 := hd'.comp_hasDerivAt (0 : ℝ) (line_hasDerivAt y y 0)
  have hev : (ext0 f ∘ fun t : ℝ => y + t • y) =ᶠ[𝓝 0] fun _ => ext0 f y := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    simp only [Function.comp_apply]
    rw [show y + t • y = (1 + t) • y by rw [add_smul, one_smul],
      ext0_smul f (by simp at ht; linarith)]
  exact h1.unique ((hasDerivAt_const (0 : ℝ) (ext0 f y)).congr_of_eventuallyEq hev)

theorem sum_coord_smul (y : E3) : ∑ i : Fin 3, y i • unitVec i = y := by
  ext j
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp

/-! ### A radial cutoff supported in an annulus -/

/-- A smooth bump on ℝ supported in `(1/2, 3/2)`. -/
def bump : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The radial cutoff `ψ(y) = bump(|y|²)`. -/
def cutoff (y : E3) : ℝ := bump (‖y‖ ^ 2)

theorem bump_eq_zero {s : ℝ} (hs : 1 / 2 ≤ |s - 1|) : bump s = 0 :=
  bump.zero_of_le_dist (by simpa [Real.dist_eq, bump] using hs)

theorem contDiff_cutoff : ContDiff ℝ 2 cutoff :=
  (bump.contDiff (n := 2)).comp (contDiff_norm_sq ℝ)

theorem cutoff_eq_zero_of_small {y : E3} (hy : ‖y‖ ^ 2 ≤ 1 / 2) : cutoff y = 0 :=
  bump_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)

theorem cutoff_eq_zero_of_large {y : E3} (hy : 3 / 2 ≤ ‖y‖ ^ 2) : cutoff y = 0 :=
  bump_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith)

theorem hasCompactSupport_cutoff : HasCompactSupport cutoff := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) 2) fun y hy => ?_
  apply cutoff_eq_zero_of_large
  have : 2 < ‖y‖ := by simpa using hy
  nlinarith

theorem fderiv_cutoff (y : E3) (i : Fin 3) :
    fderiv ℝ cutoff y (unitVec i) = deriv bump (‖y‖ ^ 2) * (2 * y i) := by
  have hb : HasDerivAt bump (deriv bump (‖y‖ ^ 2)) (‖y‖ ^ 2) :=
    ((bump.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have h := hb.comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have h' : HasFDerivAt cutoff (deriv bump (‖y‖ ^ 2) • (2 • innerSL ℝ y)) y := h
  rw [h'.fderiv]
  simp [EuclideanSpace.inner_single_right]

theorem cross_term_zero (f : S2 → ℝ) {y : E3} (hd : DifferentiableAt ℝ (ext0 f) y) :
    ∑ i : Fin 3, fderiv ℝ (ext0 f) y (unitVec i) * fderiv ℝ cutoff y (unitVec i) = 0 := by
  simp only [fderiv_cutoff]
  have : ∑ i : Fin 3, fderiv ℝ (ext0 f) y (unitVec i) * (deriv bump (‖y‖ ^ 2) * (2 * y i)) =
      2 * deriv bump (‖y‖ ^ 2) * fderiv ℝ (ext0 f) y (∑ i : Fin 3, y i • unitVec i) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]; ring
  rw [this, sum_coord_smul, fderiv_ext0_radial f hd, mul_zero]

/-- The cut-off extension `F = ext0 f · ψ` is a compactly supported `C²` function on ℝ³. -/
theorem contDiff_ext0_mul_cutoff {f : S2 → ℝ} (hf : SphereSmooth f) :
    ContDiff ℝ 2 (fun y => ext0 f y * cutoff y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y‖ ^ 2 < 1 / 2
  · have hev : (fun y => ext0 f y * cutoff y) =ᶠ[𝓝 y] fun _ => 0 := by
      have hc : Continuous fun z : E3 => ‖z‖ ^ 2 := by fun_prop
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hy)] with z hz
      rw [cutoff_eq_zero_of_small hz.le, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hy0 : y ≠ 0 := by
      intro h; apply hy; simp [h]
    exact (hf y hy0).mul contDiff_cutoff.contDiffAt

theorem hasCompactSupport_ext0_mul_cutoff (f : S2 → ℝ) :
    HasCompactSupport (fun y => ext0 f y * cutoff y) :=
  hasCompactSupport_cutoff.mul_left

/-! ### Polar coordinates for general integrands -/

theorem homeomorphUnitSphereProd_fst (x : ({(0 : E3)}ᶜ : Set E3)) :
    (homeomorphUnitSphereProd E3 x).1 = sphProj x := by
  apply Subtype.ext
  rw [homeomorphUnitSphereProd_apply_fst_coe, coe_sphProj x.2]

/-- **Polar coordinates**: `∫_{ℝ³} Φ = (∫_{S²} A dσ) · ∫_0^∞ r² R(r) dr` when
`Φ(x) = A(x/|x|) R(|x|)` for `x ≠ 0`. -/
theorem integral_polar {Φ : E3 → ℝ} (A : S2 → ℝ) (R : ℝ → ℝ)
    (hΦ : ∀ x, x ≠ 0 → Φ x = A (sphProj x) * R ‖x‖) :
    ∫ x, Φ x = (∫ ω, A ω ∂sphereMeasure) * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * R r := by
  set Ψ : S2 × Set.Ioi (0 : ℝ) → ℝ := fun p => A p.1 * R p.2.1
  calc ∫ x, Φ x = ∫ x : ({(0 : E3)}ᶜ : Set E3), Φ x ∂((volume : Measure E3).comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl Φ,
          restrict_compl_singleton]
    _ = ∫ p, Ψ p ∂(sphereMeasure.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
        rw [← ((volume : Measure E3).measurePreserving_homeomorphUnitSphereProd).integral_comp
          (Homeomorph.measurableEmbedding _) Ψ]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Ψ, homeomorphUnitSphereProd_fst, homeomorphUnitSphereProd_apply_snd_coe]
        exact hΦ x x.2
    _ = (∫ ω, A ω ∂sphereMeasure) * ∫ r : Set.Ioi (0 : ℝ), R r.1
          ∂(Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)) :=
        integral_prod_mul (fun ω : S2 => A ω) (fun r : Set.Ioi (0 : ℝ) => R r.1)
    _ = _ := by
        congr 1
        rw [finrank_euclideanSpace_fin]
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul
          (measurable_subtype_coe.pow_const _).real_toNNReal,
          integral_subtype_comap measurableSet_Ioi
            (fun a => Real.toNNReal (a ^ (3 - 1)) • R a),
          setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hx) _), smul_eq_mul]

theorem radial_bump_pos :
    0 < ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (r⁻¹ ^ 2 * bump (r ^ 2) ^ 2) := by
  have hc : ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (r⁻¹ ^ 2 * bump (r ^ 2) ^ 2) =
      ∫ r in Set.Ioi (0 : ℝ), bump (r ^ 2) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have : r ≠ 0 := (Set.mem_Ioi.mp hr).ne'
    field_simp
  rw [hc]
  have hcont : Continuous fun r : ℝ => bump (r ^ 2) ^ 2 := by
    have := bump.continuous; fun_prop
  have hcs : HasCompactSupport fun r : ℝ => bump (r ^ 2) ^ 2 := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 2) fun r hr => ?_
    have : 2 < |r| := by simpa [Real.norm_eq_abs] using hr
    have h2 : 4 < r ^ 2 := by nlinarith [sq_abs r]
    rw [bump_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith)]; ring
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun r => sq_nonneg _)
    (hcont.integrable_of_hasCompactSupport hcs).integrableOn]
  have hsub : Set.Ioo (9 / 10 : ℝ) (11 / 10) ⊆ (Function.support fun r : ℝ => bump (r ^ 2) ^ 2)
      ∩ Set.Ioi 0 := by
    intro r hr
    obtain ⟨h1, h2⟩ := hr
    refine ⟨?_, show (0 : ℝ) < r by linarith⟩
    simp only [Function.mem_support]
    apply pow_ne_zero
    apply ne_of_gt
    apply bump.pos_of_mem_ball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change -(1 / 2 : ℝ) < r ^ 2 - 1 ∧ r ^ 2 - 1 < 1 / 2
    constructor <;> nlinarith
  calc (0 : ENNReal) < volume (Set.Ioo (9 / 10 : ℝ) (11 / 10)) := by simp; norm_num
    _ ≤ _ := measure_mono hsub

/-! ### Symmetry of the spherical Laplacian -/

/-- Pointwise form of the cut-off Green integrand away from the origin. -/
theorem green_integrand {f h : S2 → ℝ} (hf : SphereSmooth f) (hh : SphereSmooth h) {y : E3}
    (hy : y ≠ 0) :
    Δ (fun z => ext0 f z * cutoff z) y * (ext0 h y * cutoff y) -
        ext0 f y * cutoff y * Δ (fun z => ext0 h z * cutoff z) y =
      (sphericalLaplacian f (sphProj y) * h (sphProj y) -
          f (sphProj y) * sphericalLaplacian h (sphProj y)) *
        (‖y‖⁻¹ ^ 2 * bump (‖y‖ ^ 2) ^ 2) := by
  have hc : ContDiffAt ℝ 2 cutoff y := contDiff_cutoff.contDiffAt
  rw [laplacian_mul (hf y hy) hc, laplacian_mul (hh y hy) hc,
    cross_term_zero f ((hf y hy).differentiableAt (by norm_num)),
    cross_term_zero h ((hh y hy).differentiableAt (by norm_num)),
    laplacian_ext0 f hy, laplacian_ext0 h hy]
  simp only [ext0, cutoff]
  ring

/-- **Symmetry of `Δ_S`** on `C²` functions on the round sphere:
`∫_{S²} (Δ_S f · h − f · Δ_S h) dσ = 0`. -/
theorem sphericalLaplacian_symm {f h : S2 → ℝ} (hf : SphereSmooth f) (hh : SphereSmooth h) :
    ∫ ω, (sphericalLaplacian f ω * h ω - f ω * sphericalLaplacian h ω) ∂sphereMeasure = 0 := by
  have hG := integral_laplacian_mul_sub (contDiff_ext0_mul_cutoff hf)
    (contDiff_ext0_mul_cutoff hh) (hasCompactSupport_ext0_mul_cutoff f)
    (hasCompactSupport_ext0_mul_cutoff h)
  rw [integral_polar (fun ω => sphericalLaplacian f ω * h ω - f ω * sphericalLaplacian h ω)
    (fun r => r⁻¹ ^ 2 * bump (r ^ 2) ^ 2) fun y hy => green_integrand hf hh hy] at hG
  exact (mul_eq_zero.mp hG).resolve_right radial_bump_pos.ne'

/-! ### Classification of smooth eigenfunctions -/

theorem SphereSmooth.continuous {f : S2 → ℝ} (hf : SphereSmooth f) : Continuous f := by
  have : f = ext0 f ∘ Subtype.val := by funext ω; simp [ext0_coe]
  rw [this, continuous_iff_continuousAt]
  intro ω
  exact ((hf ω (ne_zero_of_S2 ω)).continuousAt).comp continuous_subtype_val.continuousAt

/-- Restrictions of homogeneous polynomials are `C²` on the sphere. -/
theorem sphereSmooth_restr {m : ℕ} {p : Poly3} (hp : p ∈ P m) : SphereSmooth (restr p) := by
  intro y hy
  set a : ℝ := -(m : ℝ) / 2
  have hev : (fun z => (‖z‖ ^ 2) ^ a * evalE p z) =ᶠ[𝓝 y] ext0 (restr p) := by
    filter_upwards [eventually_ne_nhds hy] with z hz
    simp only [ext0]
    rw [restr_apply, coe_sphProj hz]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [eval_smul_of_mem_P hp, inv_norm_pow_eq_rpow]
    rfl
  have h1 : ContDiffAt ℝ 2 (fun y : E3 => (‖y‖ ^ 2) ^ a) y :=
    (contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (by simpa using hy)
  exact (h1.mul (contDiff_evalE p).contDiffAt).congr_of_eventuallyEq hev.symm

/-- An eigenfunction of `-Δ_S` with eigenvalue `λ` is orthogonal to `H m` unless
`λ = m(m+1)`. -/
theorem eigen_orthogonal {f : S2 → ℝ} (hf : SphereSmooth f) {lam : ℝ}
    (heig : ∀ x, -sphericalLaplacian f x = lam * f x) {m : ℕ} {Y : Poly3} (hY : Y ∈ H m) :
    (((m : ℝ) * (m + 1)) - lam) * ∫ ω, f ω * restr Y ω ∂sphereMeasure = 0 := by
  have h := sphericalLaplacian_symm hf (sphereSmooth_restr (mem_H.mp hY).1)
  rw [← integral_const_mul, ← h]
  congr 1; funext ω
  have h1 := heig ω
  have h2 := sphericalLaplacian_harmonic hY ω
  linear_combination (restr Y ω) * h1 + (-f ω) * h2

instance : (sphereMeasure).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hb := (volume : Measure E3).toSphereBallBound_mul_measure_unitBall_le_toSphere_ball hε x
  have hpos : (0 : ENNReal) < (Measure.toSphereBallBound (Module.finrank ℝ E3) ε : ENNReal) *
      (volume : Measure E3) (Metric.ball 0 1) :=
    ENNReal.mul_pos (by simpa using (Measure.toSphereBallBound_pos _ ε).ne')
      (Metric.measure_ball_pos _ _ one_pos).ne'
  exact (lt_of_lt_of_le hpos (hb.trans (measure_mono hball))).ne'

theorem inner_toLp_restr (Y : Poly3) (g : C(S2, ℝ)) :
    inner ℝ (ContinuousMap.toLp (E := ℝ) 2 sphereMeasure ℝ (restr Y))
      (ContinuousMap.toLp (E := ℝ) 2 sphereMeasure ℝ g) = ∫ ω, g ω * restr Y ω ∂sphereMeasure := by
  rw [ContinuousMap.inner_toLp sphereMeasure (restr Y) g]
  simp

theorem natEigen_injective {m n : ℕ} (h : ((m : ℝ) * (m + 1)) = n * (n + 1)) : m = n := by
  have h' : m * (m + 1) = n * (n + 1) := by exact_mod_cast h
  rcases lt_trichotomy m n with hl | rfl | hl
  · exact absurd h' (Nat.mul_lt_mul'' hl (by omega)).ne
  · rfl
  · exact absurd h' (Nat.mul_lt_mul'' hl (by omega)).ne'

/-- **Classification of smooth eigenfunctions of `-Δ_S`**: a `C²` eigenfunction with
eigenvalue `λ` is either zero, or `λ = n(n+1)` for some `n` and it is the restriction of a
harmonic homogeneous polynomial of degree `n`. -/
theorem smooth_eigenfunction_classification {f : S2 → ℝ} (hf : SphereSmooth f) {lam : ℝ}
    (heig : ∀ x, -sphericalLaplacian f x = lam * f x) :
    (∀ x, f x = 0) ∨ ∃ n : ℕ, lam = n * (n + 1) ∧ ∃ Y ∈ H n, ∀ x, f x = restr Y x := by
  set fc : C(S2, ℝ) := ⟨f, hf.continuous⟩
  set T := (ContinuousMap.toLp (E := ℝ) 2 sphereMeasure ℝ)
  have horth : ∀ m (Y : Poly3), Y ∈ H m → ((m : ℝ) * (m + 1)) ≠ lam →
      inner ℝ (T (restr Y)) (T fc) = 0 := by
    intro m Y hY hm
    rw [inner_toLp_restr]
    exact (mul_eq_zero.mp (eigen_orthogonal hf heig hY)).resolve_left (sub_ne_zero.mpr hm)
  by_cases hlam : ∃ n : ℕ, lam = n * (n + 1)
  · obtain ⟨n, rfl⟩ := hlam
    right
    refine ⟨n, rfl, ?_⟩
    set V : Submodule ℝ (Lp ℝ 2 sphereMeasure) := (sphericalHarmonics n).map T.toLinearMap
    haveI : FiniteDimensional ℝ (sphericalHarmonics n) :=
      Module.finite_of_finrank_eq_succ (finrank_sphericalHarmonics n)
    haveI : FiniteDimensional ℝ V := inferInstance
    have hVorth : ∀ m, m ≠ n → ∀ Y ∈ H m, ∀ v ∈ V, inner ℝ (T (restr Y)) v = 0 := by
      intro m hmn Y hY v hv
      obtain ⟨w, ⟨Z, hZ, rfl⟩, rfl⟩ := hv
      exact inner_toLp_harmonic_eq_zero hmn hY hZ
    set g := T fc - V.starProjection (T fc)
    have hg : g = 0 := by
      apply eq_zero_of_orthogonal_harmonics
      intro m Y hY
      by_cases hmn : m = n
      · subst hmn
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hY))
          (Submodule.sub_starProjection_mem_orthogonal _)
      · rw [inner_sub_right, horth m Y hY (fun h => hmn (natEigen_injective h)),
          hVorth m hmn Y hY _ (Submodule.starProjection_apply_mem _ _)]
        simp
    have hmem : T fc ∈ V := by
      have : T fc = V.starProjection (T fc) := sub_eq_zero.mp hg
      rw [this]; exact Submodule.starProjection_apply_mem _ _
    obtain ⟨w, ⟨Z, hZ, rfl⟩, hw⟩ := hmem
    have := (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (E := ℝ) sphereMeasure) hw
    refine ⟨Z, hZ, fun x => ?_⟩
    have hx := congrArg (fun k : C(S2, ℝ) => k x) this
    simpa [fc] using hx.symm
  · left
    push_neg at hlam
    have h0 : T fc = 0 := eq_zero_of_orthogonal_harmonics _ fun m Y hY =>
      horth m Y hY (hlam m).symm
    have : fc = 0 := (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (E := ℝ) sphereMeasure)
      (by rw [h0, map_zero])
    intro x
    have hx := congrArg (fun k : C(S2, ℝ) => k x) this
    simpa [fc] using hx

/-- **Eigenspaces**: the `C²` eigenfunctions of `-Δ_S` with eigenvalue `n(n+1)` are exactly
the spherical harmonics of degree `n`. -/
theorem sphere_eigenspace_eq (n : ℕ) (f : C(S2, ℝ)) :
    (SphereSmooth f ∧ ∀ x, -sphericalLaplacian f x = ((n : ℝ) * (n + 1)) * f x) ↔
      f ∈ sphericalHarmonics n := by
  constructor
  · rintro ⟨hf, heig⟩
    rcases smooth_eigenfunction_classification hf heig with h | ⟨m, hm, Y, hY, hfY⟩
    · have : f = 0 := ContinuousMap.ext h
      rw [this]; exact Submodule.zero_mem _
    · have hmn := natEigen_injective hm.symm
      subst hmn
      exact ⟨Y, hY, ContinuousMap.ext fun x => (hfY x).symm⟩
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨sphereSmooth_restr (mem_H.mp hY).1, sphericalLaplacian_harmonic hY⟩

/-- **The spectrum of `-Δ_S` on `C²` functions is exactly `{n(n+1)}`.** -/
theorem sphere_spectrum_eq (lam : ℝ) :
    (∃ f : S2 → ℝ, SphereSmooth f ∧ (∃ x, f x ≠ 0) ∧
        ∀ x, -sphericalLaplacian f x = lam * f x) ↔
      ∃ n : ℕ, lam = n * (n + 1) := by
  constructor
  · rintro ⟨f, hf, ⟨x, hx⟩, heig⟩
    rcases smooth_eigenfunction_classification hf heig with h | ⟨n, hn, -⟩
    · exact absurd (h x) hx
    · exact ⟨n, hn⟩
  · rintro ⟨n, rfl⟩
    have hne : sphericalHarmonics n ≠ ⊥ := by
      intro h
      have := finrank_sphericalHarmonics n
      rw [h, finrank_bot] at this
      omega
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨hgs, hge⟩ := (sphere_eigenspace_eq n g).mpr hg
    refine ⟨g, hgs, ?_, hge⟩
    by_contra hx
    push_neg at hx
    exact hg0 (ContinuousMap.ext hx)

end ArithCoh.Jorgenson.ForwardSphere.Spectrum
