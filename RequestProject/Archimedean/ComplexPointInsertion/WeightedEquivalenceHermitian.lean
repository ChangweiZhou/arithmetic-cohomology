import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
namespace ArithCoh.Archimedean.ComplexPointInsertion

/-- Pull back a genuine Hermitian metric along a linear equivalence and a
positive reciprocal weight. No coordinate on the target is chosen. -/
def weightedEquivalenceHermitianCore
    {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (e : V ≃ₗ[ℂ] W) (g : ℝ) (hg : 0 < g) : InnerProductSpace.Core ℂ V where
  inner x y := inner ℂ ((g : ℂ)⁻¹ • e x) ((g : ℂ)⁻¹ • e y)
  conj_inner_symm x y := inner_conj_symm _ _
  re_inner_nonneg x := inner_self_nonneg
  add_left x y z := by simp only [map_add, smul_add, inner_add_left]
  smul_left x y r := by
    rw [map_smul, smul_comm (g : ℂ)⁻¹ r]
    exact inner_smul_left _ _ _
  definite x hx := by
    have h : (g : ℂ)⁻¹ • e x = 0 := inner_self_eq_zero.mp hx
    have he : e x = 0 := (smul_eq_zero.mp h).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hg)))
    exact e.injective (by simpa only [map_zero] using he)

theorem weightedEquivalenceHermitianCore_norm
    {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (e : V ≃ₗ[ℂ] W) (g : ℝ) (hg : 0 < g) (x : V) :
    letI := weightedEquivalenceHermitianCore e g hg
    letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖x‖ = ‖e x‖ / g := by
  letI := weightedEquivalenceHermitianCore e g hg
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  change Real.sqrt ((inner ℂ ((g : ℂ)⁻¹ • e x) ((g : ℂ)⁻¹ • e x)).re) = _
  have hi : (inner ℂ ((g : ℂ)⁻¹ • e x) ((g : ℂ)⁻¹ • e x)).re =
      ‖(g : ℂ)⁻¹ • e x‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using
      (inner_self_eq_norm_sq (𝕜 := ℂ) ((g : ℂ)⁻¹ • e x))
  rw [hi, Real.sqrt_sq (norm_nonneg _), norm_smul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
  exact inv_mul_eq_div _ _

end ArithCoh.Archimedean.ComplexPointInsertion
