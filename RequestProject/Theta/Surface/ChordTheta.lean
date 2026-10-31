module

public import RequestProject.Theta.Surface.ChordLog

/-!
# The `(0,1)`-part of `dFs/Fs` and its integral against holomorphic forms

For a closed chord chain `Γ` and a chart `j`:
* `thetaK k j w = conj (T') · segTheta_k (T w)` (on the source of chord `k`, else `0`): the `(0,1)`-part of `dE_k/E_k`;
* `dbarCoefficient_Lc`: off the vertices, `dbarCoefficient (Lc j w) = Σ_k thetaK k j w`;
* `cw_im_re_add` (algebra): `cw(Im L, Re g) + cw(Re L, Re(−ig)) = 2 Re(dbarCoefficient L · g)`;
* `dbarCoefficient_comp_smul`: `dbarCoefficient (A ∘ (c•1)) = conj c · dbarCoefficient A`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Archimedean

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] {S : FiniteHolAtlas M}

theorem complexCov_apply (A : ℂ →L[ℝ] ℂ) (v : ℂ) : A v = v.re * A 1 + v.im * A I := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]

theorem dbarCoefficient_comp_smul (A : ℂ →L[ℝ] ℂ) (c : ℂ) :
    dbarCoefficient (A.comp (c • (1 : ℂ →L[ℝ] ℂ))) = conj c * dbarCoefficient A := by
  simp only [dbarCoefficient_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul, mul_one]
  rw [complexCov_apply A c, complexCov_apply A (c * I)]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- The pointwise algebra behind the pairing. -/
theorem cw_im_re_add (L : ℂ →L[ℝ] ℂ) (g : ℂ) :
    cw (ChordLoop.imCov L) (reMulCLM g) + cw (ChordLoop.reCov L) (reMulCLM (-I * g)) =
      2 * (dbarCoefficient L * g).re := by
  simp only [cw, ChordLoop.imCov, ChordLoop.reCov, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, reMulCLM_apply, dbarCoefficient_apply, imCLM_apply, reCLM_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.inv_re, Complex.inv_im, Complex.normSq_ofNat,
    Complex.re_ofNat, Complex.im_ofNat, one_mul, zero_mul, mul_one, mul_zero]
  norm_num
  ring

namespace ChordLoop

variable (Γ : ChordLoop S)

open scoped Classical in
/-- The `(0,1)`-part of `dE_k/E_k` in chart `j`. -/
def thetaK (k : Fin (Γ.n + 1)) (j : S.ι) (w : ℂ) : ℂ :=
  if (S.chart j).symm w ∈ (S.chart (Γ.seg k).i).source then
    conj (deriv (transition S.chart j (Γ.seg k).i) w) *
      segTheta (Γ.seg k).c (transition S.chart j (Γ.seg k).i w)
  else 0

theorem dbar_E_div (k : Fin (Γ.n + 1)) (j : S.ι) {w : ℂ} (hw : w ∈ (S.chart j).target)
    (hV : (S.chart j).symm w ∉ Γ.V) :
    dbarCoefficient (((Γ.seg k).E ((S.chart j).symm w))⁻¹ •
      fderiv ℝ ((Γ.seg k).E ∘ (S.chart j).symm) w) = Γ.thetaK k j w := by
  set s := Γ.seg k
  have h1 : (S.chart j).symm w ≠ s.start := fun h => hV (Γ.E_mem_V (Or.inl h))
  have h2 : (S.chart j).symm w ≠ s.stop := fun h => hV (Γ.E_mem_V (Or.inr h))
  by_cases hsrc : (S.chart j).symm w ∈ (S.chart s.i).source
  · have hwT : w ∈ (transition S.chart j s.i).source := ⟨hw, hsrc⟩
    have hTa : transition S.chart j s.i w ≠ s.a := fun h =>
      h1 ((s.transition_apply_eq_iff hwT s.a_mem).1 h)
    have hTb : transition S.chart j s.i w ≠ s.b := fun h =>
      h2 ((s.transition_apply_eq_iff hwT s.b_mem).1 h)
    have heq : (s.E ∘ (S.chart j).symm) =ᶠ[𝓝 w] segExp s.c ∘ transition S.chart j s.i := by
      filter_upwards [(transition S.chart j s.i).open_source.mem_nhds hwT] with u hu
      exact s.E_comp_eq hu
    have hτ := transition_hasDerivAt S.chart S.holo j s.i hwT
    have hsd : DifferentiableAt ℝ (segExp s.c) (transition S.chart j s.i w) :=
      (segExp_contDiffAt s.c hTa hTb).differentiableAt (by simp)
    rw [heq.fderiv_eq, fderiv_comp w hsd (hτ.differentiableAt.restrictScalars ℝ),
      fderiv_eq_deriv_smul_one' hτ.differentiableAt, map_smul, dbarCoefficient_comp_smul,
      s.E_comp_eq hwT, thetaK, if_pos hsrc]
    change (segExp s.c _)⁻¹ • (conj _ * localDbar (segExp s.c) _) = _
    rw [localDbar_segExp s.c hTa hTb, smul_eq_mul]
    field_simp [segExp_ne_zero s.c]
    ring
  · have hK : (S.chart j).symm w ∉ s.Kset := fun h => hsrc (s.Kset_sub h)
    have hev : (s.E ∘ (S.chart j).symm) =ᶠ[𝓝 w] fun _ => 1 := by
      have := ((S.chart j).continuousAt_symm hw).preimage_mem_nhds
        (s.isCompact_Kset.isClosed.isOpen_compl.mem_nhds hK)
      filter_upwards [this] with u hu
      exact s.E_eq_one hu
    rw [hev.fderiv_eq, thetaK, if_neg hsrc]
    simp

/-- **Off the vertices, the `(0,1)`-part of `dFs/Fs` is `Σ_k thetaK k`.** -/
theorem dbarCoefficient_Lc (j : S.ι) {w : ℂ} (hw : w ∈ (S.chart j).target)
    (hV : (S.chart j).symm w ∉ Γ.V) :
    dbarCoefficient (Γ.Lc j w) = ∑ k, Γ.thetaK k j w := by
  classical
  -- near `w`, `Fs = F = Π E_k`
  have hnear : ∀ᶠ u in 𝓝 w, (S.chart j).symm u ∉ Γ.V :=
    ((S.chart j).continuousAt_symm hw).preimage_mem_nhds (Γ.V_finite.isClosed.isOpen_compl.mem_nhds hV)
  have hev : Γ.G j =ᶠ[𝓝 w] fun u => ∏ k, (Γ.seg k).E ((S.chart j).symm u) := by
    filter_upwards [hnear] with u hu
    exact Γ.Fs_eq_F hu
  have hd : ∀ k ∈ Finset.univ, HasFDerivAt (fun u => (Γ.seg k).E ((S.chart j).symm u))
      (fderiv ℝ ((Γ.seg k).E ∘ (S.chart j).symm) w) w := fun k _ =>
    ((Γ.seg k).E_contDiffAt j hw (fun h => hV (Γ.E_mem_V (Or.inl h)))
      (fun h => hV (Γ.E_mem_V (Or.inr h)))).differentiableAt (by simp) |>.hasFDerivAt
  have hprod := HasFDerivAt.finset_prod hd
  have hG : Γ.G j w = ∏ k, (Γ.seg k).E ((S.chart j).symm w) := hev.self_of_nhds
  rw [Lc, hev.fderiv_eq, hprod.fderiv, hG, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Γ.dbar_E_div k j hw hV, smul_smul]
  congr 2
  rw [← Finset.mul_prod_erase Finset.univ (fun l => (Γ.seg l).E ((S.chart j).symm w))
    (Finset.mem_univ k), mul_inv, mul_assoc, inv_mul_cancel₀
      (Finset.prod_ne_zero_iff.2 fun l _ => (Γ.seg l).E_ne_zero _), mul_one]

end ChordLoop

end ArithCoh.Theta
