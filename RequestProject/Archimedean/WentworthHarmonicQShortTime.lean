module

public import RequestProject.Archimedean.WentworthHarmonicQGraph
public import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false

/-!
# Local collar invertibility for ARBITRARY bounded exterior Q

The global harmonic construction in the preceding files derives
invertibility from ‖Q‖<2. Real geometric boundary maps may not satisfy
that quantitative condition. But the actual normalized radial
multiplier enjoys the stronger **derived** estimate

    0 ≤ k_t(n) ≤ t    (for all n and t≥0).

Hence the continuous diagonal T_t has ‖T_t‖≤t and the actual harmonic
K_t = T_t ∘ Q has ‖K_t‖≤t ‖Q‖.

For ANY bounded Q (no global smallness assumption), there is therefore
an explicit *positive* collar time t=1/(1+‖Q‖) and all 0≤s≤t
have s‖Q‖<1. The real harmonic radial extension admits an actual
Neumann-series inverse on its weighted graph domain throughout this
collar, with the norm bound ‖g‖/(1-s‖Q‖).

This strengthens the prior abstract small-perturbation theorem by
DERIVING the small parameter from literal harmonic cosh/sinh equations.
It is not a construction of the geometric Dirichlet-to-Neumann map.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthHarmonicQ

open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthPerturbedGraph
open ArithCoh.Archimedean.WentworthSmallPerturbation

/-- Pointwise bound on the harmonic radial multiplier from k_t(n)≤t. -/
theorem radialDiagonalRaw_sq_le_time (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) (n : ℕ) :
    (radialDiagonalRaw t g n)^2 ≤ (t * g n)^2 := by
  have ha0 := normalizedWeight_nonneg t ht n
  have ha1 := normalizedWeight_le_time t ht n
  have hs : (normalizedWeight t n)^2 ≤ t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (add_nonneg ha0 ht)]
  change (normalizedWeight t n * g n)^2 ≤ (t * g n)^2
  simp only [mul_pow]
  exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

/-- The actual diagonal radial operator norm tends to zero as t↓0. -/
theorem radialDiagonalHilbert_norm_le_time (t : ℝ) (ht : 0 ≤ t)
    (g : H) :
    ‖radialDiagonalHilbert t ht g‖ ≤ t * ‖g‖ := by
  have htime : Summable (fun n : ℕ => (t * g n)^2) := by
    have hs := (hilbert_squareSummable g).mul_left (t^2)
    simpa only [mul_pow] using hs
  have hsum : (∑' n : ℕ,
        (radialDiagonalRaw t (fun n => g n) n)^2) ≤
      ∑' n : ℕ, (t * g n)^2 :=
    (radialDiagonalRaw_squareSummable t ht g).tsum_le_tsum
      (radialDiagonalRaw_sq_le_time t ht _) htime
  have hscale : (∑' n : ℕ, (t * g n)^2) =
      t^2 * (∑' n : ℕ, (g n)^2) := by
    simp_rw [mul_pow]
    rw [tsum_mul_left]
  have hh : ‖radialDiagonalHilbert t ht g‖^2 ≤ (t * ‖g‖)^2 := by
    rw [norm_sq_eq_energy (radialDiagonalHilbert t ht g),
      mul_pow, norm_sq_eq_energy g]
    simpa only [radialDiagonalHilbert_apply] using
      hsum.trans_eq hscale
  nlinarith [norm_nonneg (radialDiagonalHilbert t ht g),
    norm_nonneg g, mul_nonneg ht (norm_nonneg g)]

theorem radialDiagonalCLM_norm_le_time (t : ℝ) (ht : 0 ≤ t) :
    ‖radialDiagonalCLM t ht‖ ≤ t := by
  apply (radialDiagonalCLM t ht).opNorm_le_bound ht
  intro g
  simpa [radialDiagonalCLM, radialDiagonalLinear] using
    radialDiagonalHilbert_norm_le_time t ht g

/-- For arbitrary bounded Q, the true harmonic K_t is small whenever
the inward time t is sufficiently short. -/
theorem harmonicK_norm_le_time (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) :
    ‖harmonicK t ht Q‖ ≤ t * ‖Q‖ := by
  calc
    ‖harmonicK t ht Q‖ ≤
        ‖radialDiagonalCLM t ht‖ * ‖Q‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ t * ‖Q‖ :=
      mul_le_mul_of_nonneg_right (radialDiagonalCLM_norm_le_time t ht)
        (norm_nonneg Q)

theorem harmonicK_norm_lt_one_of_short_time
    (t : ℝ) (ht : 0 ≤ t) (Q : H →L[ℝ] H)
    (hsmall : t * ‖Q‖ < 1) :
    ‖harmonicK t ht Q‖ < 1 :=
  (harmonicK_norm_le_time t ht Q).trans_lt hsmall

/-- Actual harmonic inverse for *arbitrary* bounded Q at a short
inward time. The smallness of K_t is derived from t‖Q‖<1. -/
def shortTimeHarmonicInverse (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hsmall : t * ‖Q‖ < 1) (g : H) : H :=
  ArithCoh.Archimedean.WentworthPerturbedGraph.mixedBackward
    t ht (harmonicK t ht Q)
      (harmonicK_norm_lt_one_of_short_time t ht Q hsmall) g

theorem shortTimeHarmonicPosition_inverse (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hsmall : t * ‖Q‖ < 1) (g : H) :
    (fun n : ℕ =>
      harmonicPosition Q (shortTimeHarmonicInverse t ht Q hsmall g) n t) =
      fun n => g n := by
  funext n
  rw [harmonicPosition_eq_graphForward Q
    (shortTimeHarmonicInverse t ht Q hsmall g) n t ht]
  exact congrFun
    (ArithCoh.Archimedean.WentworthPerturbedGraph.mixedForward_backward
      t ht (harmonicK t ht Q)
        (harmonicK_norm_lt_one_of_short_time t ht Q hsmall) g) n

theorem shortTimeHarmonicInverse_norm_le
    (t : ℝ) (ht : 0 ≤ t) (Q : H →L[ℝ] H)
    (hsmall : t * ‖Q‖ < 1) (g : H) :
    ‖shortTimeHarmonicInverse t ht Q hsmall g‖ ≤
      ‖g‖ / (1 - t * ‖Q‖) := by
  have hK := harmonicK_norm_le_time t ht Q
  have hposK : 0 < 1 - ‖harmonicK t ht Q‖ :=
    sub_pos.mpr (harmonicK_norm_lt_one_of_short_time t ht Q hsmall)
  have hposQ : 0 < 1 - t * ‖Q‖ := sub_pos.mpr hsmall
  calc
    ‖shortTimeHarmonicInverse t ht Q hsmall g‖ ≤
        ‖g‖ / (1 - ‖harmonicK t ht Q‖) :=
      ArithCoh.Archimedean.WentworthPerturbedGraph.mixedBackward_norm_le
        t ht (harmonicK t ht Q)
          (harmonicK_norm_lt_one_of_short_time t ht Q hsmall) g
    _ ≤ ‖g‖ / (1 - t * ‖Q‖) := by
      apply (div_le_div_iff₀ hposK hposQ).2
      nlinarith [mul_nonneg (norm_nonneg g)
        (sub_nonneg.mpr hK)]

/-- Short-collar harmonic inversion is two-sided on the *actual* graph
domain, not merely an existence theorem for one right inverse. -/
theorem shortTimeHarmonicInverse_position
    (t : ℝ) (ht : 0 ≤ t) (Q : H →L[ℝ] H)
    (hsmall : t * ‖Q‖ < 1) (f : H)
    (hf : HarmonicDomain t Q f) :
    shortTimeHarmonicInverse t ht Q hsmall
      (⟨(fun n : ℕ => harmonicPosition Q f n t),
         (memℓp_two_iff_squareSummable _).2 hf⟩ : H) = f := by
  have hd := (harmonicDomain_iff_graph t ht Q f).mp hf
  have he : (⟨(fun n : ℕ => harmonicPosition Q f n t),
         (memℓp_two_iff_squareSummable _).2 hf⟩ : H) =
      (⟨ArithCoh.Archimedean.WentworthPerturbedGraph.mixedForward
           t (harmonicK t ht Q) f,
         (memℓp_two_iff_squareSummable _).2 hd⟩ : H) := by
    apply lp.ext
    funext n
    exact harmonicPosition_eq_graphForward Q f n t ht
  rw [he]
  exact ArithCoh.Archimedean.WentworthPerturbedGraph.mixedBackward_forward
    t ht (harmonicK t ht Q)
      (harmonicK_norm_lt_one_of_short_time t ht Q hsmall) f hd

/-- Genuine two-sided equivalence for arbitrary bounded Q on every
short collar t satisfying the DERIVED quantitative t‖Q‖<1 condition. -/
def shortTimeHarmonicGraphEquiv (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hsmall : t * ‖Q‖ < 1) :
    HarmonicGraph t Q ≃ H where
  toFun f :=
    ⟨(fun n : ℕ => harmonicPosition Q f.val n t),
      (memℓp_two_iff_squareSummable _).2 f.property⟩
  invFun g :=
    ⟨shortTimeHarmonicInverse t ht Q hsmall g,
      by
        unfold HarmonicDomain
        rw [shortTimeHarmonicPosition_inverse t ht Q hsmall g]
        exact hilbert_squareSummable g⟩
  left_inv f := by
    apply Subtype.ext
    exact shortTimeHarmonicInverse_position
      t ht Q hsmall f.val f.property
  right_inv g := by
    apply lp.ext
    funext n
    exact congrFun (shortTimeHarmonicPosition_inverse
      t ht Q hsmall g) n

/-- Every bounded exterior Q has a provably positive collar radius of
Neumann-series invertibility. No ‖Q‖<2 assumption occurs here. -/
theorem exists_short_positive_time (Q : H →L[ℝ] H) :
    ∃ t : ℝ, 0 < t ∧ t * ‖Q‖ < 1 := by
  let t : ℝ := 1 / (1 + ‖Q‖)
  have hden : 0 < 1 + ‖Q‖ := by positivity
  refine ⟨t, div_pos (by norm_num) hden, ?_⟩
  change (1 / (1 + ‖Q‖)) * ‖Q‖ < 1
  calc
    (1 / (1 + ‖Q‖)) * ‖Q‖ = ‖Q‖ / (1 + ‖Q‖) := by ring
    _ < 1 := (div_lt_iff₀ hden).2 (by linarith)

end ArithCoh.Archimedean.WentworthHarmonicQ

end
