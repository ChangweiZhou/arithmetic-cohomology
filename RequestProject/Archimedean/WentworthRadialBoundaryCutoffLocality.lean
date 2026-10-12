module

public import RequestProject.Archimedean.WentworthRadialBoundaryCutoff

set_option autoImplicit false

/-!
Exact first-jet behavior of the genuine smooth cutoffs. Away from the
reflection line the cutoff is eventually identically zero or one in a
neighborhood. On the line both product-derivative terms vanish exactly.
This supplies pointwise derivative convergence for dominated convergence
without assuming a boundary trace theorem or an exceptional-set estimate.
-/

@[expose] public noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ArithCoh.Archimedean.WentworthCollar

/-- Outside the transition strip the actual cutoff test agrees on a
neighborhood with the original antisymmetric test. -/
theorem radialBoundaryCutoffTest_germ_of_gt (b ε : ℝ) (hε : 0 < ε)
    (φ : Plane → ℝ) (t θ : ℝ) (ht : b + ε < t) :
    radialBoundaryCutoffTest b ε φ =ᶠ[𝓝 (t, θ)] radialOddTest b φ := by
  have hN : {p : Plane | b + ε < p.1} ∈ 𝓝 (t, θ) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds ht
  filter_upwards [hN] with p hp
  have hratio : 1 ≤ (p.1 - b) / ε := (le_div_iff₀ hε).mpr (by linarith)
  simp only [radialBoundaryCutoffTest,
    Real.smoothTransition.one_of_one_le hratio, one_mul]

/-- Strictly inside the boundary, each positive-width cutoff is locally
zero, including all of its actual derivatives. -/
theorem radialBoundaryCutoffTest_germ_of_lt (b ε : ℝ) (hε : 0 < ε)
    (φ : Plane → ℝ) (t θ : ℝ) (ht : t < b) :
    radialBoundaryCutoffTest b ε φ =ᶠ[𝓝 (t, θ)] (fun _ => 0) := by
  have hN : {p : Plane | p.1 < b} ∈ 𝓝 (t, θ) :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds ht
  filter_upwards [hN] with p hp
  exact radialBoundaryCutoffTest_zero_of_le b ε hε φ p hp.le

/-- Both terms of the genuine product derivative vanish at the boundary:
the smooth transition and the antisymmetric test both have value zero. -/
theorem radialBoundaryCutoffTest_fderiv_boundary (b ε θ : ℝ)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    fderiv ℝ (radialBoundaryCutoffTest b ε φ) (b, θ) = 0 := by
  let χ : Plane → ℝ := fun p => Real.smoothTransition ((p.1 - b) / ε)
  let ψ := radialOddTest b φ
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_fst.sub contDiff_const).div_const ε)
  have hψ : ContDiff ℝ ∞ ψ := radialOddTest_contDiff b hφ
  have hχ0 : χ (b, θ) = 0 := by simp [χ]
  have hψ0 : ψ (b, θ) = 0 := radialOddTest_boundary b θ φ
  change fderiv ℝ (fun p => χ p * ψ p) (b, θ) = 0
  rw [fderiv_fun_mul (hχ.differentiable (by simp) _)
    (hψ.differentiable (by simp) _)]
  simp only [hχ0, hψ0, zero_smul, add_zero]

/-- For each physical collar point, sufficiently thin smooth cutoffs have
EXACTLY the half-test value and first derivative, including on the boundary.
The first-jet limit is produced, not imposed as a Sobolev-core premise. -/
theorem radialBoundaryCutoffTest_eventual_first_jet (b : ℝ)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (t θ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      radialBoundaryCutoffTest b ε φ (t, θ) =
        (if b < t then radialOddTest b φ (t, θ) else 0) ∧
      fderiv ℝ (radialBoundaryCutoffTest b ε φ) (t, θ) =
        (if b < t then fderiv ℝ (radialOddTest b φ) (t, θ) else 0) := by
  classical
  rcases lt_trichotomy t b with ht | heq | ht
  · refine ⟨1, by norm_num, ?_⟩
    intro ε hε _
    have he := radialBoundaryCutoffTest_germ_of_lt b ε hε φ t θ ht
    rw [if_neg (not_lt_of_ge ht.le), if_neg (not_lt_of_ge ht.le)]
    exact ⟨he.eq_of_nhds, he.fderiv_eq.trans (fderiv_const_apply _)⟩
  · subst t
    refine ⟨1, by norm_num, ?_⟩
    intro ε hε _
    simp only [if_neg (lt_irrefl b)]
    exact ⟨radialBoundaryCutoffTest_zero_of_le b ε hε φ (b, θ) le_rfl,
      radialBoundaryCutoffTest_fderiv_boundary b ε θ hφ⟩
  · refine ⟨t - b, sub_pos.mpr ht, ?_⟩
    intro ε hε hεt
    have he := radialBoundaryCutoffTest_germ_of_gt b ε hε φ t θ (by linarith)
    rw [if_pos ht, if_pos ht]
    exact ⟨he.eq_of_nhds, he.fderiv_eq⟩

end ArithCoh.Archimedean.WentworthCollar
end
