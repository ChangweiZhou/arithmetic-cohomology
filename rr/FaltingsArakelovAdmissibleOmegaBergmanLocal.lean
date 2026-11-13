import FaltingsArakelovAdmissibleOmegaCalculus
import Mathlib.Analysis.Complex.Conformal

/-! # MBerg step (2): the mixed kernel is holomorphic in `z`

Pure calculus on `ℂ × ℂ`. Let `G : ℂ × ℂ → ℂ` be `C⁴` near `p = (z, w)` and suppose the
first-slot Laplacian `Δ_z G(z', w') = c(z')` does not depend on `w'` near `p`. Then
`z ↦ ∂_z ∂̄_w G(z, w)` (`arakelovMixedWirtinger`) is complex differentiable at `z`:
`∂̄_z ∂_z ∂̄_w G = ¼ ∂̄_w Δ_z G = 0`.

* `arakelovThirdFDeriv_swap₂₃`, `arakelovThirdFDeriv_swap₁₂`: symmetry of third derivatives;
* `arakelovMixedWirtinger_differentiableAt_fst`: the holomorphy statement.

For the regular part `H` of `log G`, the hypothesis is `Δ_z H(z, w) = -2π A(z) / V`
(rr/FaltingsArakelovAdmissibleOmegaGreenLaplacian.lean with reciprocity).
-/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Archimedean

section Generic
variable {E F G' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Differentiating a CLM-valued map and then evaluating at a fixed vector. -/
theorem arakelovFDeriv_apply_const {Φ : E → G' →L[ℝ] F} {p : E} (h : DifferentiableAt ℝ Φ p)
    (a : E) (b : G') : fderiv ℝ (fun q => Φ q b) p a = fderiv ℝ Φ p a b := by
  rw [fderiv_clm_apply h (differentiableAt_const b)]
  simp

end Generic

variable {Gf : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

theorem arakelovSecondFDeriv_differentiableAt (hG : ContDiffAt ℝ 3 Gf p) :
    DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ Gf)) p :=
  ((hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero

/-- `∂_a (D²G(·) b c) = D³G a b c`. -/
theorem arakelovThirdFDeriv_eval (hG : ContDiffAt ℝ 3 Gf p) (a b c : ℂ × ℂ) :
    fderiv ℝ (fun q => fderiv ℝ (fderiv ℝ Gf) q b c) p a =
      fderiv ℝ (fderiv ℝ (fderiv ℝ Gf)) p a b c := by
  have hΦ := arakelovSecondFDeriv_differentiableAt hG
  have hΨ : DifferentiableAt ℝ (fun q => fderiv ℝ (fderiv ℝ Gf) q b) p :=
    hΦ.clm_apply (differentiableAt_const b)
  rw [arakelovFDeriv_apply_const hΨ, arakelovFDeriv_apply_const hΦ]

theorem arakelovThirdFDeriv_swap₂₃ (hG : ContDiffAt ℝ 4 Gf p) (a b c : ℂ × ℂ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ Gf)) p a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ Gf)) p a c b := by
  have hG3 : ContDiffAt ℝ 3 Gf p := hG.of_le (by norm_num)
  have hev : (fun q => fderiv ℝ (fderiv ℝ Gf) q b c) =ᶠ[𝓝 p]
      fun q => fderiv ℝ (fderiv ℝ Gf) q c b := by
    filter_upwards [hG.eventually (by simp)] with q hq
    exact ((hq.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).isSymmSndFDerivAt (by simp)) b c
  rw [← arakelovThirdFDeriv_eval hG3, ← arakelovThirdFDeriv_eval hG3, hev.fderiv_eq]

theorem arakelovThirdFDeriv_swap₁₂ (hG : ContDiffAt ℝ 4 Gf p) (a b c : ℂ × ℂ) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ Gf)) p a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ Gf)) p b a c := by
  have hG3 : ContDiffAt ℝ 3 Gf p := hG.of_le (by norm_num)
  let g : ℂ × ℂ → ℂ := fun q => fderiv ℝ Gf q c
  have hg : ContDiffAt ℝ 2 g p :=
    ((hG.fderiv_right (m := 3) (by norm_num)).clm_apply contDiffAt_const).of_le (by norm_num)
  have hgd : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : ∀ v : ℂ × ℂ, (fun q => fderiv ℝ g q v) =ᶠ[𝓝 p]
      fun q => fderiv ℝ (fderiv ℝ Gf) q v c := by
    intro v
    filter_upwards [hG.eventually (by simp)] with q hq
    exact arakelovFDeriv_apply_const
      ((hq.fderiv_right (m := 3) (by norm_num)).differentiableAt (by norm_num)) v c
  have key : ∀ u v : ℂ × ℂ, fderiv ℝ (fderiv ℝ g) p u v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ Gf)) p u v c := by
    intro u v
    rw [← arakelovFDeriv_apply_const hgd, (hev v).fderiv_eq, arakelovThirdFDeriv_eval hG3]
  rw [← key, (hg.isSymmSndFDerivAt (by simp)).eq a b, key]

/-- **`z ↦ ∂_z ∂̄_w G(z, w)` is holomorphic** when `Δ_z G` does not depend on `w`. -/
theorem arakelovMixedWirtinger_differentiableAt_fst {z w : ℂ} (hG : ContDiffAt ℝ 4 Gf (z, w))
    {c : ℂ → ℂ}
    (hΔ : ∀ᶠ q in 𝓝 (z, w), localEuclideanLaplacian (fun η => Gf (η, q.2)) q.1 = c q.1) :
    DifferentiableAt ℂ (fun η => arakelovMixedWirtinger Gf (η, w)) z := by
  set p : ℂ × ℂ := (z, w) with hp
  have hG3 : ContDiffAt ℝ 3 Gf p := hG.of_le (by norm_num)
  have hΦ := arakelovSecondFDeriv_differentiableAt hG3
  let D3 := fderiv ℝ (fderiv ℝ (fderiv ℝ Gf)) p
  let T : ℂ × ℂ → ℂ × ℂ → ℂ × ℂ → ℂ := fun e f q => fderiv ℝ (fderiv ℝ Gf) q e f
  have hT : ∀ e f, HasFDerivAt (T e f) (fderiv ℝ (T e f) p) p := fun e f =>
    ((hΦ.clm_apply (differentiableAt_const e)).clm_apply (differentiableAt_const f)).hasFDerivAt
  have hTe : ∀ e f v, fderiv ℝ (T e f) p v = D3 v e f := fun e f v =>
    arakelovThirdFDeriv_eval hG3 v e f
  let e₁ : ℂ × ℂ := (1, 0)
  let e₂ : ℂ × ℂ := (Complex.I, 0)
  let f₁ : ℂ × ℂ := (0, 1)
  let f₂ : ℂ × ℂ := (0, Complex.I)
  have hk : HasFDerivAt (arakelovMixedWirtinger Gf)
      ((1 / 4 : ℂ) • (fderiv ℝ (T e₁ f₁) p + fderiv ℝ (T e₂ f₂) p +
        Complex.I • fderiv ℝ (T e₁ f₂) p - Complex.I • fderiv ℝ (T e₂ f₁) p)) p :=
    ((((hT e₁ f₁).add (hT e₂ f₂)).add ((hT e₁ f₂).const_mul Complex.I)).sub
      ((hT e₂ f₁).const_mul Complex.I)).const_mul (1 / 4 : ℂ)
  have hψ := hk.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z w)
  have hψe : ∀ u : ℂ, fderiv ℝ (fun η => arakelovMixedWirtinger Gf (η, w)) z u =
      (1 / 4 : ℂ) * (D3 (u, 0) e₁ f₁ + D3 (u, 0) e₂ f₂ + Complex.I * D3 (u, 0) e₁ f₂ -
        Complex.I * D3 (u, 0) e₂ f₁) := by
    intro u
    have h := hψ.fderiv
    change fderiv ℝ ((arakelovMixedWirtinger Gf) ∘ fun η => (η, w)) z u = _
    rw [h]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      hTe, smul_eq_mul]
  -- the first-slot Laplacian is constant in `w`, so its `w`-derivatives vanish
  have hLapEv : (fun q : ℂ × ℂ => T e₁ e₁ q + T e₂ e₂ q) =ᶠ[𝓝 p] fun q => c q.1 := by
    filter_upwards [hΔ, hG.eventually (by simp)] with q h1 h2
    rw [← h1, arakelovLaplacian_slot₁ Gf q.1 q.2 (h2.of_le (by norm_num))]
  have hLap0 : ∀ v : ℂ, D3 (0, v) e₁ e₁ + D3 (0, v) e₂ e₂ = 0 := by
    intro v
    have hsl : (fun η => T e₁ e₁ (z, η) + T e₂ e₂ (z, η)) =ᶠ[𝓝 w] fun _ => c z := by
      have ht : Tendsto (fun η : ℂ => ((z, η) : ℂ × ℂ)) (𝓝 w) (𝓝 p) :=
        (continuous_const.prodMk continuous_id).tendsto w
      exact ht.eventually hLapEv
    have hd : HasFDerivAt (fun q : ℂ × ℂ => T e₁ e₁ q + T e₂ e₂ q)
        (fderiv ℝ (T e₁ e₁) p + fderiv ℝ (T e₂ e₂) p) p := (hT e₁ e₁).add (hT e₂ e₂)
    have hc := hd.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) z w)
    have h0 : fderiv ℝ (fun η => T e₁ e₁ (z, η) + T e₂ e₂ (z, η)) w = 0 := by
      rw [hsl.fderiv_eq]
      exact fderiv_const_apply (c z)
    have h1 := hc.fderiv
    change fderiv ℝ ((fun q : ℂ × ℂ => T e₁ e₁ q + T e₂ e₂ q) ∘ fun η => (z, η)) w = _ at h1
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h1.symm.trans h0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, hTe] at h2
    exact h2
  -- symmetry of the third derivative
  have s12 := arakelovThirdFDeriv_swap₁₂ hG
  have s23 := arakelovThirdFDeriv_swap₂₃ hG
  have hfirst : ∀ a b c', D3 a b c' = D3 c' a b := fun a b c' => by
    change fderiv ℝ (fderiv ℝ (fderiv ℝ Gf)) p a b c' = fderiv ℝ (fderiv ℝ (fderiv ℝ Gf)) p c' a b
    rw [s23 a b c', s12 a c' b, s23 c' a b]
  have hf₁ := hLap0 1
  have hf₂ := hLap0 Complex.I
  have hs : D3 e₂ e₁ f₁ = D3 e₁ e₂ f₁ := s12 _ _ _
  have hs' : D3 e₂ e₁ f₂ = D3 e₁ e₂ f₂ := s12 _ _ _
  have r1 : D3 e₁ e₁ f₁ = D3 (0, 1) e₁ e₁ := hfirst _ _ _
  have r2 : D3 e₂ e₂ f₁ = D3 (0, 1) e₂ e₂ := hfirst _ _ _
  have r3 : D3 e₁ e₁ f₂ = D3 (0, Complex.I) e₁ e₁ := hfirst _ _ _
  have r4 : D3 e₂ e₂ f₂ = D3 (0, Complex.I) e₂ e₂ := hfirst _ _ _
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hψ.differentiableAt, ?_⟩
  rw [hψe, hψe, smul_eq_mul]
  change (1 / 4 : ℂ) * (D3 e₂ e₁ f₁ + D3 e₂ e₂ f₂ + Complex.I * D3 e₂ e₁ f₂ -
      Complex.I * D3 e₂ e₂ f₁) = Complex.I * ((1 / 4 : ℂ) * (D3 e₁ e₁ f₁ + D3 e₁ e₂ f₂ +
      Complex.I * D3 e₁ e₁ f₂ - Complex.I * D3 e₁ e₂ f₁))
  rw [hs, hs']
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hA : D3 e₁ e₁ f₁ + D3 e₂ e₂ f₁ = 0 := by rw [r1, r2]; exact hf₁
  have hB : D3 e₁ e₁ f₂ + D3 e₂ e₂ f₂ = 0 := by rw [r3, r4]; exact hf₂
  linear_combination (-(1 / 4 : ℂ) * Complex.I) * hA + (1 / 4 : ℂ) * hB +
    ((1 / 4 : ℂ) * D3 e₁ e₂ f₁ - (1 / 4 : ℂ) * D3 e₁ e₁ f₂) * hI

end ArithCoh.Faltings.RiemannRochConstruction
