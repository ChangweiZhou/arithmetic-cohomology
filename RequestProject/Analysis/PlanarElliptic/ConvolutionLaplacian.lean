module

public import RequestProject.Analysis.PlanarElliptic.Mollifier
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The Laplacian of a convolution, and weak harmonicity

* `laplacian_eq_dirDeriv`: `Δ F = ∂₁∂₁ F + ∂ᵢ∂ᵢ F` for `C²` functions `F : ℂ → ℝ`, with
  `dirDeriv v F z = fderiv ℝ F z v`.
* `laplacian_convolution`: `Δ (f ⋆ g) = f ⋆ Δ g` for `f` locally integrable and `g` smooth with
  compact support.
* `laplacian_reflect`: `Δ (t ↦ g (x - t)) = (Δ g) (x - ·)`.
* `laplacian_convolution_eq_zero_of_weak`: if `u` is weakly harmonic on `U` (in the sense of
  `ArithCoh.Theta.WeaklyHarmonicOn`, written out) and `B ⊆ U`, then `Δ (1_B u ⋆ g) x = 0` as soon
  as the reflected kernel `g (x - ·)` is supported in `B`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff Convolution

namespace ArithCoh.PlanarElliptic

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-- The directional derivative `z ↦ dF(z) v`. -/
def dirDeriv (v : ℂ) (F : ℂ → ℝ) : ℂ → ℝ := fun z => fderiv ℝ F z v

theorem contDiff_dirDeriv {F : ℂ → ℝ} (hF : ContDiff ℝ ∞ F) (v : ℂ) :
    ContDiff ℝ ∞ (dirDeriv v F) :=
  (contDiff_infty_iff_fderiv.mp hF).2.clm_apply contDiff_const

theorem hasCompactSupport_dirDeriv {F : ℂ → ℝ} (hF : HasCompactSupport F) (v : ℂ) :
    HasCompactSupport (dirDeriv v F) := by
  apply (hF.fderiv ℝ).mono
  intro z hz h
  apply hz
  simp only [dirDeriv, h, zero_apply]

theorem iteratedFDeriv_two_eq_dirDeriv {F : ℂ → ℝ} (hF : ContDiff ℝ 2 F) (z v : ℂ) :
    iteratedFDeriv ℝ 2 F z ![v, v] = dirDeriv v (dirDeriv v F) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) z
  rw [iteratedFDeriv_two_apply]
  show _ = fderiv ℝ (fun y => fderiv ℝ F y v) z v
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

theorem laplacian_eq_dirDeriv {F : ℂ → ℝ} (hF : ContDiff ℝ 2 F) (z : ℂ) :
    Laplacian.laplacian F z =
      dirDeriv 1 (dirDeriv 1 F) z + dirDeriv Complex.I (dirDeriv Complex.I F) z := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_complexPlane F) z]
  simp only
  rw [iteratedFDeriv_two_eq_dirDeriv hF, iteratedFDeriv_two_eq_dirDeriv hF]

theorem laplacian_eq_zero_of_notMem_tsupport {F : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport F) :
    Laplacian.laplacian F z = 0 := by
  have h2 : iteratedFDeriv ℝ 2 F z = 0 :=
    Function.notMem_support.mp fun h => hz (support_iteratedFDeriv_subset 2 h)
  rw [congrFun (laplacian_eq_iteratedFDeriv_complexPlane F) z]
  simp [h2]

section Convolution

variable {f : ℂ → ℝ} {g : ℂ → ℝ}

theorem dirDeriv_convolution (hf : LocallyIntegrable f) (hcg : HasCompactSupport g)
    (hg : ContDiff ℝ 1 g) (v : ℂ) :
    dirDeriv v (f ⋆[lsmul ℝ ℝ, volume] g) = f ⋆[lsmul ℝ ℝ, volume] dirDeriv v g := by
  funext x
  simp only [dirDeriv]
  rw [(hcg.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hf hg x).fderiv]
  exact convolution_precompR_apply (lsmul ℝ ℝ) hf (hcg.fderiv ℝ)
    (hg.continuous_fderiv one_ne_zero) x v

theorem dirDeriv_dirDeriv_convolution (hf : LocallyIntegrable f) (hcg : HasCompactSupport g)
    (hg : ContDiff ℝ ∞ g) (v : ℂ) :
    dirDeriv v (dirDeriv v (f ⋆[lsmul ℝ ℝ, volume] g)) =
      f ⋆[lsmul ℝ ℝ, volume] dirDeriv v (dirDeriv v g) := by
  rw [dirDeriv_convolution hf hcg (hg.of_le (by norm_num)),
    dirDeriv_convolution hf (hasCompactSupport_dirDeriv hcg v)
      ((contDiff_dirDeriv hg v).of_le (by norm_num))]

theorem contDiff_convolution (hf : LocallyIntegrable f) (hcg : HasCompactSupport g)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (f ⋆[lsmul ℝ ℝ, volume] g) :=
  hcg.contDiff_convolution_right (lsmul ℝ ℝ) hf hg

/-- `Δ (f ⋆ g) = f ⋆ Δ g`. -/
theorem laplacian_convolution (hf : LocallyIntegrable f) (hcg : HasCompactSupport g)
    (hg : ContDiff ℝ ∞ g) (x : ℂ) :
    Laplacian.laplacian (f ⋆[lsmul ℝ ℝ, volume] g) x =
      (f ⋆[lsmul ℝ ℝ, volume] Laplacian.laplacian g) x := by
  have hc := contDiff_convolution hf hcg hg
  rw [laplacian_eq_dirDeriv (hc.of_le two_le_infty), dirDeriv_dirDeriv_convolution hf hcg hg,
    dirDeriv_dirDeriv_convolution hf hcg hg]
  have hΔ : Laplacian.laplacian g = dirDeriv 1 (dirDeriv 1 g) +
      dirDeriv Complex.I (dirDeriv Complex.I g) := by
    funext z
    rw [laplacian_eq_dirDeriv (hg.of_le two_le_infty)]
    rfl
  have hD : ∀ v, HasCompactSupport (dirDeriv v (dirDeriv v g)) ∧
      Continuous (dirDeriv v (dirDeriv v g)) := fun v =>
    ⟨hasCompactSupport_dirDeriv (hasCompactSupport_dirDeriv hcg v) v,
      (contDiff_dirDeriv (contDiff_dirDeriv hg v) v).continuous⟩
  rw [hΔ, ConvolutionExistsAt.distrib_add
    ((hD 1).1.convolutionExists_right (lsmul ℝ ℝ) hf (hD 1).2 x)
    ((hD Complex.I).1.convolutionExists_right (lsmul ℝ ℝ) hf (hD Complex.I).2 x)]

end Convolution

section Reflect

variable {g : ℂ → ℝ}

theorem dirDeriv_reflect {G : ℂ → ℝ} (hG : Differentiable ℝ G) (x v : ℂ) :
    dirDeriv v (fun t => G (x - t)) = fun t => -dirDeriv v G (x - t) := by
  funext t
  have h : HasFDerivAt (fun t => G (x - t))
      ((fderiv ℝ G (x - t)).comp (-ContinuousLinearMap.id ℝ ℂ)) t :=
    (hG (x - t)).hasFDerivAt.comp t ((hasFDerivAt_id t).const_sub x)
  simp only [dirDeriv, h.fderiv, comp_apply, neg_apply, id_apply, map_neg]

theorem dirDeriv_neg (G : ℂ → ℝ) (v : ℂ) :
    dirDeriv v (fun t => -G t) = fun t => -dirDeriv v G t := by
  funext t
  show fderiv ℝ (-G) t v = _
  rw [fderiv_neg]
  rfl

theorem dirDeriv_dirDeriv_reflect (hg : ContDiff ℝ ∞ g) (x v : ℂ) :
    dirDeriv v (dirDeriv v (fun t => g (x - t))) =
      fun t => dirDeriv v (dirDeriv v g) (x - t) := by
  rw [dirDeriv_reflect (hg.differentiable (by simp)), dirDeriv_neg,
    dirDeriv_reflect ((contDiff_dirDeriv hg v).differentiable (by simp))]
  funext t
  simp

theorem contDiff_reflect (hg : ContDiff ℝ ∞ g) (x : ℂ) : ContDiff ℝ ∞ (fun t => g (x - t)) :=
  hg.comp (contDiff_const.sub contDiff_id)

theorem hasCompactSupport_reflect (hcg : HasCompactSupport g) (x : ℂ) :
    HasCompactSupport (fun t => g (x - t)) := by
  have h := hcg.comp_homeomorph ((Homeomorph.neg ℂ).trans (Homeomorph.addLeft x))
  convert h using 1

/-- `Δ (t ↦ g (x - t)) t = Δ g (x - t)`. -/
theorem laplacian_reflect (hg : ContDiff ℝ ∞ g) (x t : ℂ) :
    Laplacian.laplacian (fun t => g (x - t)) t = Laplacian.laplacian g (x - t) := by
  rw [laplacian_eq_dirDeriv ((contDiff_reflect hg x).of_le two_le_infty),
    laplacian_eq_dirDeriv (hg.of_le two_le_infty), dirDeriv_dirDeriv_reflect hg,
    dirDeriv_dirDeriv_reflect hg]

end Reflect

/-- If `u` is weakly harmonic on `U` and `B ⊆ U`, the mollified function `1_B u ⋆ g` has vanishing
Laplacian at every `x` for which the reflected kernel `g (x - ·)` is supported in `B`. -/
theorem laplacian_convolution_eq_zero_of_weak {u : ℂ → ℝ} {U B : Set ℂ}
    (hW : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, u z * Laplacian.laplacian φ z = 0)
    (hBU : B ⊆ U) (hint : LocallyIntegrable (B.indicator u)) {g : ℂ → ℝ}
    (hcg : HasCompactSupport g) (hg : ContDiff ℝ ∞ g) {x : ℂ}
    (hx : tsupport (fun t => g (x - t)) ⊆ B) :
    Laplacian.laplacian (B.indicator u ⋆[lsmul ℝ ℝ, volume] g) x = 0 := by
  rw [laplacian_convolution hint hcg hg, convolution_def]
  have hpt : ∀ t, (lsmul ℝ ℝ) (B.indicator u t) (Laplacian.laplacian g (x - t)) =
      u t * Laplacian.laplacian (fun t => g (x - t)) t := by
    intro t
    rw [lsmul_apply, smul_eq_mul, laplacian_reflect hg]
    by_cases ht : t ∈ B
    · rw [indicator_of_mem ht]
    · have h0 : Laplacian.laplacian (fun t => g (x - t)) t = 0 :=
        laplacian_eq_zero_of_notMem_tsupport fun h => ht (hx h)
      rw [← laplacian_reflect hg, h0, mul_zero, mul_zero]
  simp_rw [hpt]
  exact hW _ (contDiff_reflect hg x) (hasCompactSupport_reflect hcg x) (hx.trans hBU)

end ArithCoh.PlanarElliptic
