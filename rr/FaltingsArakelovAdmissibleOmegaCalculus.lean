import RequestProject.Archimedean.ChartRealLaplacian
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # M4 (G05), calculus part: second derivatives on `ℂ × ℂ` and the diagonal

Pure real-analysis lemmas used by the residue-metric admissibility proof
(rr/FaltingsArakelovAdmissibleOmega.lean). Nothing here mentions curves.

* `arakelovSecondFDeriv_comp_clm`: `D²(L ∘ f) = L ∘ D² f` for a continuous linear `L`.
* `arakelovLaplacian_comp_affine`: the Euclidean Laplacian of `ζ ↦ F (c + L ζ)` is
  `D²F(L 1, L 1) + D²F(L i, L i)`.
* `arakelovLaplacian_diagonal`: for `F` on `ℂ × ℂ`,
  `Δ_E (ζ ↦ F(ζ, ζ)) = Δ₁ F + Δ₂ F + 2 (F_{x₁x₂} + F_{y₁y₂})`.
* `arakelovMixedWirtinger F (z, w) = ∂_z ∂̄_w F` (the mixed Wirtinger derivative).
* `arakelovLaplacian_ofReal_log_norm`: `Δ_E log ‖b‖ = 0` for `b` holomorphic and nonzero.
-/
noncomputable section
set_option autoImplicit false
open Filter InnerProductSpace
open scoped Topology ContDiff
namespace ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Archimedean

section Generic
variable {E F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- Second derivatives commute with a continuous linear map on the values. -/
theorem arakelovSecondFDeriv_comp_clm (L : F₁ →L[ℝ] F₂) {f : E → F₁} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (f y))) x u v = L (fderiv ℝ (fderiv ℝ f) x u v) := by
  have heq : fderiv ℝ (fun y => L (f y)) =ᶠ[𝓝 x]
      fun y => (L.compL ℝ E F₁ F₂) (fderiv ℝ f y) := by
    filter_upwards [hf.eventually (by simp)] with y hy
    rw [fderiv_comp' y L.differentiableAt (hy.differentiableAt (by simp)),
      ContinuousLinearMap.fderiv]
    rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [heq.fderiv_eq, fderiv_comp' x (L.compL ℝ E F₁ F₂).differentiableAt hd,
    ContinuousLinearMap.fderiv]
  rfl

/-- Second derivative of a composition with an affine map. -/
theorem arakelovSecondFDeriv_comp_affine {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Fn : G → F₁) (c : G) (L : E →L[ℝ] G) {ζ : E}
    (hF : ContDiffAt ℝ 2 Fn (c + L ζ)) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun η => Fn (c + L η))) ζ u v =
      fderiv ℝ (fderiv ℝ Fn) (c + L ζ) (L u) (L v) := by
  have hg : ∀ η, HasFDerivAt (fun η : E => c + L η) L η := fun η =>
    (L.hasFDerivAt).const_add c
  have hcont : ContinuousAt (fun η : E => c + L η) ζ := (hg ζ).continuousAt
  have hev : ∀ᶠ η in 𝓝 ζ, ContDiffAt ℝ 2 Fn (c + L η) :=
    hcont.eventually (hF.eventually (by simp))
  have heq : fderiv ℝ (fun η => Fn (c + L η)) =ᶠ[𝓝 ζ]
      fun η => ((ContinuousLinearMap.compL ℝ E G F₁).flip L) (fderiv ℝ Fn (c + L η)) := by
    filter_upwards [hev] with η hη
    exact ((hη.differentiableAt (by simp)).hasFDerivAt.comp η (hg η)).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ Fn) (c + L ζ) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : HasFDerivAt (fun η => ((ContinuousLinearMap.compL ℝ E G F₁).flip L)
      (fderiv ℝ Fn (c + L η)))
      (((ContinuousLinearMap.compL ℝ E G F₁).flip L).comp
        ((fderiv ℝ (fderiv ℝ Fn) (c + L ζ)).comp L)) ζ :=
    ((ContinuousLinearMap.compL ℝ E G F₁).flip L).hasFDerivAt.comp ζ
      (hd.hasFDerivAt.comp ζ (hg ζ))
  rw [heq.fderiv_eq, h2.fderiv]
  rfl

end Generic

/-! ### The Euclidean Laplacian of compositions -/

/-- Congruence of the Euclidean Laplacian under eventual equality. -/
theorem arakelovLaplacian_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    localEuclideanLaplacian f z = localEuclideanLaplacian g z := by
  unfold localEuclideanLaplacian
  rw [h.fderiv.fderiv_eq]

/-- Additivity of the Euclidean Laplacian on `C²` functions. -/
theorem arakelovLaplacian_add {f g : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) :
    localEuclideanLaplacian (fun w => f w + g w) z =
      localEuclideanLaplacian f z + localEuclideanLaplacian g z := by
  have heq : fderiv ℝ (fun w => f w + g w) =ᶠ[𝓝 z] fun w => fderiv ℝ f w + fderiv ℝ g w := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with w hfw hgw
    exact fderiv_add (hfw.differentiableAt (by simp)) (hgw.differentiableAt (by simp))
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold localEuclideanLaplacian
  have hadd : HasFDerivAt (fun w => fderiv ℝ f w + fderiv ℝ g w)
      (fderiv ℝ (fderiv ℝ f) z + fderiv ℝ (fderiv ℝ g) z) z :=
    hdf.hasFDerivAt.add hdg.hasFDerivAt
  rw [heq.fderiv_eq, hadd.fderiv]
  simp only [ContinuousLinearMap.add_apply]
  ring

/-- Laplacian of `ζ ↦ F (c + L ζ)`. -/
theorem arakelovLaplacian_comp_affine (Fn : ℂ × ℂ → ℂ) (c : ℂ × ℂ) (L : ℂ →L[ℝ] ℂ × ℂ) {ζ : ℂ}
    (hF : ContDiffAt ℝ 2 Fn (c + L ζ)) :
    localEuclideanLaplacian (fun η => Fn (c + L η)) ζ =
      fderiv ℝ (fderiv ℝ Fn) (c + L ζ) (L 1) (L 1) +
        fderiv ℝ (fderiv ℝ Fn) (c + L ζ) (L Complex.I) (L Complex.I) := by
  unfold localEuclideanLaplacian
  rw [arakelovSecondFDeriv_comp_affine Fn c L hF, arakelovSecondFDeriv_comp_affine Fn c L hF]

/-- The second-slot Laplacian `Δ_w F(z, w)`. -/
theorem arakelovLaplacian_slot₂ (Fn : ℂ × ℂ → ℂ) (z w : ℂ) (hF : ContDiffAt ℝ 2 Fn (z, w)) :
    localEuclideanLaplacian (fun η => Fn (z, η)) w =
      fderiv ℝ (fderiv ℝ Fn) (z, w) (0, 1) (0, 1) +
        fderiv ℝ (fderiv ℝ Fn) (z, w) (0, Complex.I) (0, Complex.I) := by
  have hc : ((z, 0) : ℂ × ℂ) + ContinuousLinearMap.inr ℝ ℂ ℂ w = (z, w) := by simp
  have h := arakelovLaplacian_comp_affine Fn (z, 0) (ContinuousLinearMap.inr ℝ ℂ ℂ) (ζ := w)
    (by rw [hc]; exact hF)
  have hfun : (fun η => Fn ((z, 0) + ContinuousLinearMap.inr ℝ ℂ ℂ η)) = fun η => Fn (z, η) := by
    funext η; simp
  rw [hfun, hc] at h
  simpa using h

/-- The first-slot Laplacian `Δ_z F(z, w)`. -/
theorem arakelovLaplacian_slot₁ (Fn : ℂ × ℂ → ℂ) (z w : ℂ) (hF : ContDiffAt ℝ 2 Fn (z, w)) :
    localEuclideanLaplacian (fun η => Fn (η, w)) z =
      fderiv ℝ (fderiv ℝ Fn) (z, w) (1, 0) (1, 0) +
        fderiv ℝ (fderiv ℝ Fn) (z, w) (Complex.I, 0) (Complex.I, 0) := by
  have hc : ((0, w) : ℂ × ℂ) + ContinuousLinearMap.inl ℝ ℂ ℂ z = (z, w) := by simp
  have h := arakelovLaplacian_comp_affine Fn (0, w) (ContinuousLinearMap.inl ℝ ℂ ℂ) (ζ := z)
    (by rw [hc]; exact hF)
  have hfun : (fun η => Fn ((0, w) + ContinuousLinearMap.inl ℝ ℂ ℂ η)) = fun η => Fn (η, w) := by
    funext η; simp
  rw [hfun, hc] at h
  simpa using h

/-- **The diagonal formula**: `Δ_E (ζ ↦ F(ζ, ζ)) = Δ₁F + Δ₂F + 2 (F_{x₁x₂} + F_{y₁y₂})`. -/
theorem arakelovLaplacian_diagonal (Fn : ℂ × ℂ → ℂ) (z : ℂ) (hF : ContDiffAt ℝ 2 Fn (z, z)) :
    localEuclideanLaplacian (fun η => Fn (η, η)) z =
      localEuclideanLaplacian (fun η => Fn (η, z)) z +
        localEuclideanLaplacian (fun η => Fn (z, η)) z +
          2 * (fderiv ℝ (fderiv ℝ Fn) (z, z) (1, 0) (0, 1) +
            fderiv ℝ (fderiv ℝ Fn) (z, z) (Complex.I, 0) (0, Complex.I)) := by
  let Δ : ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.id ℝ ℂ).prod (ContinuousLinearMap.id ℝ ℂ)
  have hc : (0 : ℂ × ℂ) + Δ z = (z, z) := by simp [Δ]
  have h := arakelovLaplacian_comp_affine Fn 0 Δ (ζ := z) (by rw [hc]; exact hF)
  have hfun : (fun η => Fn (0 + Δ η)) = fun η => Fn (η, η) := by funext η; simp [Δ]
  rw [hfun, hc] at h
  rw [h, arakelovLaplacian_slot₁ Fn z z hF, arakelovLaplacian_slot₂ Fn z z hF]
  have hs := hF.isSymmSndFDerivAt (by simp)
  set B := fderiv ℝ (fderiv ℝ Fn) (z, z)
  have h1 : Δ 1 = (1, 0) + (0, 1) := by simp [Δ]
  have hI : Δ Complex.I = (Complex.I, 0) + (0, Complex.I) := by simp [Δ]
  rw [h1, hI]
  simp only [map_add, ContinuousLinearMap.add_apply]
  rw [hs.eq (0, 1) (1, 0), hs.eq (0, Complex.I) (Complex.I, 0)]
  ring

/-! ### The mixed Wirtinger derivative -/

/-- `∂_z ∂̄_w F` at `(z, w)`: with `z = x₁ + i y₁`, `w = x₂ + i y₂`,
`∂_z ∂̄_w = ¼ (∂_{x₁}∂_{x₂} + ∂_{y₁}∂_{y₂} + i ∂_{x₁}∂_{y₂} - i ∂_{y₁}∂_{x₂})`. -/
def arakelovMixedWirtinger (Fn : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  (1 / 4 : ℂ) * (fderiv ℝ (fderiv ℝ Fn) p (1, 0) (0, 1) +
    fderiv ℝ (fderiv ℝ Fn) p (Complex.I, 0) (0, Complex.I) +
    Complex.I * fderiv ℝ (fderiv ℝ Fn) p (1, 0) (0, Complex.I) -
    Complex.I * fderiv ℝ (fderiv ℝ Fn) p (Complex.I, 0) (0, 1))

/-- Second derivatives of a real-valued function (viewed in `ℂ`) are real. -/
theorem arakelovSecondFDeriv_ofReal_im {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E → ℝ) {x : E} (hH : ContDiffAt ℝ 2 H x) (u v : E) :
    (fderiv ℝ (fderiv ℝ (fun y => (H y : ℂ))) x u v).im = 0 := by
  have h := arakelovSecondFDeriv_comp_clm Complex.ofRealCLM hH u v
  simp only [Complex.ofRealCLM_apply] at h
  rw [h, Complex.ofReal_im]

/-- For a real-valued `H`, the real part of `∂_z ∂̄_w H` determines `H_{x₁x₂} + H_{y₁y₂}`. -/
theorem arakelovMixedWirtinger_ofReal_re {H : ℂ × ℂ → ℝ} {p : ℂ × ℂ}
    (hH : ContDiffAt ℝ 2 H p) :
    fderiv ℝ (fderiv ℝ (fun y => (H y : ℂ))) p (1, 0) (0, 1) +
        fderiv ℝ (fderiv ℝ (fun y => (H y : ℂ))) p (Complex.I, 0) (0, Complex.I) =
      ((4 * (arakelovMixedWirtinger (fun y => (H y : ℂ)) p).re : ℝ) : ℂ) := by
  have h1 := arakelovSecondFDeriv_ofReal_im H hH (1, 0) (0, 1)
  have h2 := arakelovSecondFDeriv_ofReal_im H hH (Complex.I, 0) (0, Complex.I)
  have h3 := arakelovSecondFDeriv_ofReal_im H hH (1, 0) (0, Complex.I)
  have h4 := arakelovSecondFDeriv_ofReal_im H hH (Complex.I, 0) (0, 1)
  unfold arakelovMixedWirtinger
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.sub_re,
      Complex.I_re, Complex.I_im, h3, h4]
    norm_num
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, h1, h2]
    norm_num

/-! ### `log ‖b‖` is harmonic -/

/-- For a real `C²` function, the Euclidean Laplacian of its complexification is the Mathlib
Laplacian. -/
theorem arakelovLaplacian_ofReal {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    localEuclideanLaplacian (fun w => (f w : ℂ)) z = ((Laplacian.laplacian f z : ℝ) : ℂ) := by
  have h := arakelovSecondFDeriv_comp_clm Complex.ofRealCLM hf
  simp only [Complex.ofRealCLM_apply] at h
  unfold localEuclideanLaplacian
  rw [h, h, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Complex.ofReal_add]
  rfl

/-- `Δ_E log ‖b‖ = 0` for `b` holomorphic and nonzero at `z`. -/
theorem arakelovLaplacian_ofReal_log_norm {b : ℂ → ℂ} {z : ℂ} (hb : AnalyticAt ℂ b z)
    (hbz : b z ≠ 0) :
    localEuclideanLaplacian (fun w => ((Real.log ‖b w‖ : ℝ) : ℂ)) z = 0 := by
  have hh := hb.harmonicAt_log_norm hbz
  rw [arakelovLaplacian_ofReal hh.1, hh.2.eq_of_nhds]
  simp

/-- `log ‖b‖` is real-smooth at `z` for `b` holomorphic and nonzero at `z`. -/
theorem arakelovContDiffAt_log_norm {b : ℂ → ℂ} {z : ℂ} (hb : AnalyticAt ℂ b z)
    (hbz : b z ≠ 0) : ContDiffAt ℝ ∞ (fun w => Real.log ‖b w‖) z := by
  have h1 : ContDiffAt ℝ ∞ b z :=
    (hb.contDiffAt (n := ∞)).restrict_scalars ℝ
  have h2 : ContDiffAt ℝ ∞ (fun w => ‖b w‖) z := h1.norm ℝ hbz
  exact h2.log (norm_ne_zero_iff.mpr hbz)

end ArithCoh.Faltings.RiemannRochConstruction
