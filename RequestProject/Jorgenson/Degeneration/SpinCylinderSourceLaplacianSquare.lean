module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSourceHeatSquareBound
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatSmoothing

/-! The actual original Laplacian of heat has a quantitative source-localized
basis-square bound, derived by native semigroup/domain factorization. -/
@[expose] public noncomputable section
open Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

def cylinderLaplacianHeat (ℓ : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) : CylinderL2 →L[ℂ] CylinderL2 :=
  cylinderHeatForcing ℓ hℓ t - cylinderHeatPositiveTime ℓ hℓ t

theorem cylinderLaplacianHeat_original (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)
    (u : CylinderL2) :
    cylinderLaplacianHeat ℓ hℓ t u = closedCylinderLaplacian ℓ hℓ
      ⟨cylinderHeatPositiveTime ℓ hℓ t u,cylinderHeat_mem_laplacianDomain ℓ hℓ ht u⟩ :=
  (cylinderHeat_laplacian_action ℓ hℓ ht u).symm

theorem cylinderLaplacianHeat_add (ℓ : ℝ) (hℓ : ℓ ≠ 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    cylinderLaplacianHeat ℓ hℓ (s + t) =
      (cylinderLaplacianHeat ℓ hℓ s).comp (cylinderHeatPositiveTime ℓ hℓ t) := by
  apply ContinuousLinearMap.ext
  intro u
  change cylinderLaplacianHeat ℓ hℓ (s + t) u =
    cylinderLaplacianHeat ℓ hℓ s (cylinderHeatPositiveTime ℓ hℓ t u)
  rw [cylinderLaplacianHeat_original ℓ hℓ (add_pos hs ht),cylinderLaplacianHeat_original ℓ hℓ hs]
  apply congrArg (closedCylinderLaplacian ℓ hℓ)
  apply Subtype.ext
  exact congrArg (fun T : CylinderL2 →L[ℂ] CylinderL2 => T u) (cylinderHeatPositiveTime_add ℓ hℓ hs ht)

theorem cylinderSourceLaplacian_basis_square (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) {W c e : ℝ} (hW : 0 ≤ W) (hce : c ≤ e)
    (hB : ∀ s ∈ Icc c e, |Cylinder.warp ℓ s| ≤ W)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ CylinderL2) :
    Summable (fun i => ‖cylinderLaplacianHeat ℓ hℓ t
      (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (b i))‖ ^ 2) ∧
    (∑' i, ‖cylinderLaplacianHeat ℓ hℓ t
      (cylinderIndicatorProjection (cylinderRadialSlab c e)
        (cylinderRadialSlab_measurable c e) (b i))‖ ^ 2) ≤
      (Real.exp (-1) / (t / 2)) ^ 2 * ((e - c) * cylinderMovingGaussianConstant W t) := by
  let P := cylinderIndicatorProjection (cylinderRadialSlab c e) (cylinderRadialSlab_measurable c e)
  let A := cylinderLaplacianHeat ℓ hℓ (t / 2)
  have hs := ArithCoh.Archimedean.summable_norm_sq_continuousLinearMap_apply A
    (fun i => cylinderHeatPositiveTime ℓ hℓ (t / 2) (P (b i)))
    (cylinderSourceHeat_basis_summable ℓ hℓ (half_pos ht) hW hB b)
  have ha : ‖A‖ ^ 2 ≤ (Real.exp (-1) / (t / 2)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg A) (cylinderHeat_laplacian_opNorm_le ℓ hℓ (half_pos ht)) 2
  have hb := cylinderSourceHeat_basis_square_bound ℓ hℓ (half_pos ht) hW hce hB b
  simp only [add_halves] at hb
  have he : cylinderLaplacianHeat ℓ hℓ t = A.comp (cylinderHeatPositiveTime ℓ hℓ (t / 2)) := by
    simpa only [add_halves] using cylinderLaplacianHeat_add ℓ hℓ (half_pos ht) (half_pos ht)
  rw [he]
  refine ⟨hs.1,hs.2.trans ?_⟩
  exact mul_le_mul ha hb (tsum_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)

end ArithCoh.Jorgenson.Degeneration.Spin
