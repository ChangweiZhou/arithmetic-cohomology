module

public import RequestProject.Archimedean.WentworthCircleAbsDSymmetric
public import RequestProject.Archimedean.WentworthCircleAbsDRealModes
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# A true signed Haar L² → H¹ upgrade from uniform H² Fourier control

The preceding harmonic-annulus lemma produces exponential damping of
high frequencies and controls one/two angular derivatives of a mode
in terms of a fixed exterior circle. Here is the genuine Hilbert
interpolation step needed to convert those bounds into H¹ convergence.

For the actual maximal two-sided Fourier |D| on probability-Haar L²:

  ‖|D|f‖² ≤ ‖f‖ · ‖|D|² f‖.

This follows from the already proved original self-adjoint Fourier
pairing and Cauchy–Schwarz, with neither a supplied interpolation axiom
nor a one-sign sequence model.

An H²-bounded sequence converging in L² therefore converges in H¹.
This theorem is independent of, and does not assume, the original
compact-exterior geometric DtN domain equality.

No Lean compilation or kernel audit was run for this source.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open Filter
open scoped Topology InnerProductSpace

/-- Exact elementary H²-H¹-L² interpolation on the true signed
Fourier basis, deduced from the proved Hilbert Hermitian symmetry
of the original maximal |D| and genuine Cauchy–Schwarz. -/
theorem absD_norm_sq_le_norm_mul_second
    (f : absDDomain) (hf2 : absD f ∈ absDDomain) :
    ‖absD f‖ ^ 2 ≤
      ‖f.val‖ * ‖absD ⟨absD f, hf2⟩‖ := by
  have hSym : inner ℂ (absD f) (absD f) =
      inner ℂ f.val (absD ⟨absD f, hf2⟩) :=
    absD_hermitian_symmetric f ⟨absD f, hf2⟩
  calc
    ‖absD f‖ ^ 2 = (inner ℂ (absD f) (absD f)).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = (inner ℂ f.val (absD ⟨absD f, hf2⟩)).re :=
      congrArg Complex.re hSym
    _ ≤ ‖inner ℂ f.val (absD ⟨absD f, hf2⟩)‖ :=
      Complex.re_le_norm _
    _ ≤ ‖f.val‖ * ‖absD ⟨absD f, hf2⟩‖ :=
      norm_inner_le_norm _ _

/-- The quantitative difference estimate used to upgrade actual
L² trace approximation into joint (value, |D| normal) convergence
after the separate annulus H² bounds are established. -/
theorem absD_difference_norm_sq_le_second_norms
    (f g : absDDomain)
    (hf2 : absD f ∈ absDDomain)
    (hg2 : absD g ∈ absDDomain) :
    ‖absD f - absD g‖ ^ 2 ≤
      ‖f.val - g.val‖ *
      (‖absD ⟨absD f, hf2⟩‖ +
       ‖absD ⟨absD g, hg2⟩‖) := by
  let d : absDDomain := f - g
  have hFirst : absD d = absD f - absD g :=
    absD_sub f g
  have hD2 : absD d ∈ absDDomain := by
    rw [hFirst]
    exact absDDomain.sub_mem hf2 hg2
  have hSub :
      (⟨absD d, hD2⟩ : absDDomain) =
        (⟨absD f, hf2⟩ : absDDomain) -
        (⟨absD g, hg2⟩ : absDDomain) :=
    Subtype.ext hFirst
  have hSecondBound :
      ‖absD ⟨absD d, hD2⟩‖ ≤
      ‖absD ⟨absD f, hf2⟩‖ +
      ‖absD ⟨absD g, hg2⟩‖ := by
    rw [hSub, absD_sub]
    exact norm_sub_le _ _
  have hInterp := absD_norm_sq_le_norm_mul_second d hD2
  calc
    ‖absD f - absD g‖ ^ 2 = ‖absD d‖ ^ 2 := by rw [hFirst]
    _ ≤ ‖d.val‖ * ‖absD ⟨absD d, hD2⟩‖ := hInterp
    _ ≤ ‖f.val - g.val‖ *
        (‖absD ⟨absD f, hf2⟩‖ +
         ‖absD ⟨absD g, hg2⟩‖) := by
      change ‖f.val - g.val‖ * ‖absD ⟨absD d, hD2⟩‖ ≤ _
      exact mul_le_mul_of_nonneg_left hSecondBound (norm_nonneg _)

/-- Uniform H² bounds plus L² convergence give true H¹ convergence,
including both signs and the zero Fourier mode. The proof explicitly
works with the maximal |D| graph rather than L² density alone. -/
theorem absD_tendsto_of_l2_tendsto_and_uniform_second
    (u : ℕ → absDDomain) (v : absDDomain)
    (hu2 : ∀ k, absD (u k) ∈ absDDomain)
    (hv2 : absD v ∈ absDDomain)
    (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ k,
      ‖absD ⟨absD (u k), hu2 k⟩‖ ≤ M)
    (hL2 : Tendsto (fun k : ℕ => (u k).val) atTop (nhds v.val)) :
    Tendsto (fun k : ℕ => absD (u k)) atTop (nhds (absD v)) := by
  let K : ℝ := M + ‖absD ⟨absD v, hv2⟩‖
  have hK : 0 ≤ K := add_nonneg hM (norm_nonneg _)
  have hL2Norm : Tendsto
      (fun k : ℕ => ‖(u k).val - v.val‖) atTop (nhds 0) :=
    (tendsto_iff_norm_sub_tendsto_zero).mp hL2
  have hSqBound (k : ℕ) :
      ‖absD (u k) - absD v‖ ^ 2 ≤
      K * ‖(u k).val - v.val‖ := by
    calc
      _ ≤ ‖(u k).val - v.val‖ *
          (‖absD ⟨absD (u k), hu2 k⟩‖ +
            ‖absD ⟨absD v, hv2⟩‖) :=
        absD_difference_norm_sq_le_second_norms
          (u k) v (hu2 k) hv2
      _ ≤ ‖(u k).val - v.val‖ * K :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right (hBound k) _) (norm_nonneg _)
      _ = K * ‖(u k).val - v.val‖ := mul_comm _ _
  have hBoundZero : Tendsto
      (fun k : ℕ => K * ‖(u k).val - v.val‖) atTop (nhds 0) := by
    have hConst : Tendsto (fun _ : ℕ => K) atTop (nhds K) :=
      tendsto_const_nhds
    have h := hConst.mul hL2Norm
    simpa only [mul_zero] using h
  have hSq : Tendsto
      (fun k : ℕ => ‖absD (u k) - absD v‖ ^ 2) atTop (nhds 0) :=
    squeeze_zero'
      (Filter.Eventually.of_forall (fun k => sq_nonneg _))
      (Filter.Eventually.of_forall hSqBound) hBoundZero
  have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  change Tendsto (fun k : ℕ =>
      Real.sqrt (‖absD (u k) - absD v‖ ^ 2))
      atTop (nhds (Real.sqrt 0)) at hRoot
  have hNorm : Tendsto
      (fun k : ℕ => ‖absD (u k) - absD v‖) atTop (nhds 0) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hRoot
  exact (tendsto_iff_norm_sub_tendsto_zero).mpr hNorm

end ArithCoh.Archimedean.WentworthCircle
end
