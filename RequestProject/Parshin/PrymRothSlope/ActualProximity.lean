import RequestProject.Parshin.PrymRothSlope.Approximation
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Roth proximity for the actual double-conic boundary section

The polynomial factorization, root separation, bounded-chart normalization,
and the chart at infinity are proved in this file. The sole deep input in
`actual_boundary_roth_proximity` is the explicit `Atlas.RothTheorem`
proposition. In particular the final section proximity estimate is not an
input, and no axiom of Roth is introduced.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymRothSlope

private def actualComplexBoundary : Polynomial ℂ :=
  PrymDoubleConic.Certificates.boundaryPolynomial (K := ℂ)

private def actualBoundaryRoots : Finset ℂ := actualComplexBoundary.roots.toFinset

private theorem actualComplexBoundary_ne_zero : actualComplexBoundary ≠ 0 := by
  intro h
  have hd := PrymDoubleConic.Certificates.boundaryPolynomial_natDegree (K := ℂ)
  change actualComplexBoundary.natDegree = 26 at hd
  rw [h, Polynomial.natDegree_zero] at hd
  norm_num at hd

private theorem actual_boundary_roots_card : actualBoundaryRoots.card = 26 := by
  have hn : actualComplexBoundary.roots.Nodup :=
    Polynomial.nodup_roots actual_boundary_complex_roots_separable
  unfold actualBoundaryRoots
  rw [Multiset.toFinset_card_of_nodup hn]
  rw [← (IsAlgClosed.splits actualComplexBoundary).natDegree_eq_card_roots]
  exact PrymDoubleConic.Certificates.boundaryPolynomial_natDegree

/-- The actual scalar polynomial is factored over its actual reduced complex
root set. There is no factorization assumption. -/
private theorem actual_boundary_eval_factorization (z : ℂ) :
    actualComplexBoundary.eval z = actualComplexBoundary.leadingCoeff *
      ∏ α ∈ actualBoundaryRoots, (z - α) := by
  rw [(IsAlgClosed.splits actualComplexBoundary).eval_eq_prod_roots]
  congr 1
  have hn : actualComplexBoundary.roots.Nodup :=
    Polynomial.nodup_roots actual_boundary_complex_roots_separable
  unfold actualBoundaryRoots
  rw [Finset.prod, Multiset.toFinset_val, hn.dedup]

private theorem actual_boundary_norm_factorization (z : ℂ) :
    ‖actualComplexBoundary.eval z‖ = ‖actualComplexBoundary.leadingCoeff‖ *
      ∏ α ∈ actualBoundaryRoots, dist z α := by
  rw [actual_boundary_eval_factorization, norm_mul, norm_prod]
  simp only [dist_eq_norm]

/-- Real and complex coefficient realizations of the actual boundary
polynomial agree under the real embedding. -/
theorem actual_boundary_real_complex_eval (x : ℝ) :
    actualComplexBoundary.eval (x : ℂ) =
      (((PrymDoubleConic.Certificates.boundaryPolynomial (K := ℝ)).eval x : ℝ) : ℂ) := by
  have hm : (PrymDoubleConic.Certificates.boundaryPolynomial (K := ℝ)).map
      Complex.ofRealHom = actualComplexBoundary := by
    norm_num [actualComplexBoundary,
      PrymDoubleConic.Certificates.boundaryPolynomial,
      PrymDoubleConic.Certificates.pPolynomial, Polynomial.map_comp]
  rw [← hm]
  exact Polynomial.eval_map_apply Complex.ofRealHom x

/-- Every actual complex root has the common Roth exponent, with rational
and nonreal roots handled by their elementary estimates. The excluded
rational parameters are exactly the vanishing boundary-section locus. -/
theorem actual_complex_root_radial_approximation (hRoth : Atlas.RothTheorem)
    {ε : ℝ} (hε : 0 < ε) {α : ℂ}
    (hRoot : actualComplexBoundary.eval α = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ, actualComplexBoundary.eval (q : ℂ) ≠ 0 →
      c * Real.exp (-((2 + ε) * rationalRadialHeight q)) ≤ dist (q : ℂ) α := by
  by_cases hIm : α.im = 0
  · have hReal : (α.re : ℂ) = α := by
      apply Complex.ext <;> simp [hIm]
    have hRootReal :
        (PrymDoubleConic.Certificates.boundaryPolynomial (K := ℝ)).eval α.re = 0 := by
      have hm := actual_boundary_real_complex_eval α.re
      rw [hReal, hRoot] at hm
      exact Complex.ofReal_injective hm.symm
    by_cases hIrr : Irrational α.re
    · obtain ⟨c, hc, hApprox⟩ :=
        irrational_actual_boundary_root_radial_approximation hRoth hRootReal hIrr hε
      refine ⟨c, hc, ?_⟩
      intro q _
      rw [← hReal, dist_eq_norm, ← Complex.ofReal_ratCast,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hApprox q
    · obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hIrr
      refine ⟨(r.den : ℝ)⁻¹, inv_pos.mpr (rational_denominator_pos r), ?_⟩
      intro q hq
      have hqr : q ≠ r := by
        intro heq
        apply hq
        rw [heq]
        have hrComplex : (r : ℂ) = α := by simpa [hr] using hReal
        simpa [hrComplex] using hRoot
      have hApprox := rational_root_common_exponent hqr (show (1 : ℝ) ≤ 2 + ε by linarith)
      rw [← hReal, hr, dist_eq_norm, ← Complex.ofReal_ratCast,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hApprox
  · obtain ⟨c, hc, hApprox⟩ := nonreal_root_radial_approximation hIm
      (show (0 : ℝ) ≤ 2 + ε by linarith)
    exact ⟨c, hc, fun q _ => by simpa only [dist_eq_norm] using hApprox q⟩

private def affineRadial (x : ℝ) : ℝ :=
  PrymFixedModelRealization.radialLength x 1

private theorem affineRadial_pos (x : ℝ) : 0 < affineRadial x :=
  PrymFixedModelRealization.radialLength_pos (Or.inr one_ne_zero)

private theorem affineRadial_le_twice_abs {x : ℝ} (hx : 1 ≤ |x|) :
    affineRadial x ≤ 2 * |x| := by
  have hsq := PrymFixedModelRealization.radialLength_sq x 1
  change (affineRadial x) ^ 2 = x ^ 2 + 1 ^ 2 at hsq
  have hp := (affineRadial_pos x).le
  have ha := abs_nonneg x
  nlinarith [sq_abs x]

private theorem root_radius_exists : ∃ B : ℝ, 1 ≤ B ∧
    ∀ α ∈ actualBoundaryRoots, 2 * ‖α‖ ≤ B := by
  let S : ℝ := ∑ α ∈ actualBoundaryRoots, ‖α‖
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨2 * (1 + S), by linarith, ?_⟩
  intro α hα
  have hαS : ‖α‖ ≤ S := by
    change ‖α‖ ≤ ∑ z ∈ actualBoundaryRoots, ‖z‖
    exact Finset.single_le_sum (fun z _ => norm_nonneg z) hα
  linarith

private theorem actual_normalized_section_factorization (x : ℝ) :
    ‖actualComplexBoundary.eval (x : ℂ)‖ / affineRadial x ^ 26 =
      ‖actualComplexBoundary.leadingCoeff‖ *
        ∏ α ∈ actualBoundaryRoots, (dist (x : ℂ) α / affineRadial x) := by
  rw [actual_boundary_norm_factorization, Finset.prod_div_distrib,
    Finset.prod_const, actual_boundary_roots_card]
  ring

/-- Beyond a fixed radius containing all actual roots, the normalized
section has a positive constant lower bound. This supplies the chart at
infinity without any Diophantine premise. -/
private theorem actual_normalized_section_lower_outside {B x : ℝ}
    (hB : 1 ≤ B) (hRoots : ∀ α ∈ actualBoundaryRoots, 2 * ‖α‖ ≤ B)
    (hx : B ≤ |x|) :
    ‖actualComplexBoundary.leadingCoeff‖ * ((1 / 4 : ℝ) ^ 26) ≤
      ‖actualComplexBoundary.eval (x : ℂ)‖ / affineRadial x ^ 26 := by
  have hxOne := hB.trans hx
  have hFactors : ∀ α ∈ actualBoundaryRoots,
      (1 / 4 : ℝ) ≤ dist (x : ℂ) α / affineRadial x := by
    intro α hα
    have htri : |x| ≤ dist (x : ℂ) α + ‖α‖ := by
      have hn := norm_sub_norm_le (x : ℂ) α
      simp only [Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm] at hn
      linarith
    have hrad := affineRadial_le_twice_abs hxOne
    apply (le_div_iff₀ (affineRadial_pos x)).mpr
    have hRoot := (hRoots α hα).trans hx
    nlinarith
  rw [actual_normalized_section_factorization]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hp := Finset.prod_le_prod (fun _ _ => by norm_num :
    ∀ α ∈ actualBoundaryRoots, (0 : ℝ) ≤ 1 / 4) hFactors
  simpa only [Finset.prod_const, actual_boundary_roots_card] using hp

/-- Roth, the actual reduced polynomial factorization, and the chart at
infinity give the complete normalized-section lower bound. -/
theorem actual_boundary_roth_normalized_lower (hRoth : Atlas.RothTheorem)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℚ, actualComplexBoundary.eval (q : ℂ) ≠ 0 →
      C * Real.exp (-((2 + ε) * rationalRadialHeight q)) ≤
        ‖actualComplexBoundary.eval (q : ℂ)‖ / affineRadial (q : ℝ) ^ 26 := by
  classical
  let Q := {q : ℚ // actualComplexBoundary.eval (q : ℂ) ≠ 0}
  have hPerRoot : ∀ α ∈ actualBoundaryRoots, ∃ c : ℝ, 0 < c ∧ ∀ q : Q,
      c * Real.exp (-((2 + ε) * rationalRadialHeight q.val)) ≤ dist (q.val : ℂ) α := by
    intro α hα
    have hRoot : actualComplexBoundary.eval α = 0 :=
      (Polynomial.mem_roots actualComplexBoundary_ne_zero).mp
        (Multiset.mem_toFinset.mp hα)
    obtain ⟨c, hc, hApprox⟩ := actual_complex_root_radial_approximation hRoth hε hRoot
    exact ⟨c, hc, fun q => hApprox q.val q.property⟩
  choose c hc hApprox using hPerRoot
  let c' : ℂ → ℝ := fun α => if h : α ∈ actualBoundaryRoots then c α h else 1
  have hc' : ∀ α ∈ actualBoundaryRoots, 0 < c' α := by
    intro α hα
    simpa [c', hα] using hc α hα
  have hApprox' : ∀ q : Q, ∀ α ∈ actualBoundaryRoots,
      c' α * Real.exp (-((2 + ε) * rationalRadialHeight q.val)) ≤ dist (q.val : ℂ) α := by
    intro q α hα
    simpa [c', hα] using hApprox α hα q
  obtain ⟨C₀, hC₀, hProduct⟩ := finite_root_product_bound actualBoundaryRoots
    (fun α : ℂ => α) (fun q : Q => (q.val : ℂ))
    (fun q : Q => rationalRadialHeight q.val) (show (0 : ℝ) ≤ 2 + ε by linarith)
    (fun q => rationalRadialHeight_nonneg q.val)
    (fun _ _ _ _ hne => hne) c' hc' hApprox'
  obtain ⟨B, hB, hRoots⟩ := root_radius_exists
  let M : ℝ := Real.sqrt (B ^ 2 + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  let A : ℝ := ‖actualComplexBoundary.leadingCoeff‖
  have hA : 0 < A := norm_pos_iff.mpr
    (Polynomial.leadingCoeff_ne_zero.mpr actualComplexBoundary_ne_zero)
  let Cinside : ℝ := A * C₀ / M ^ 26
  let Coutside : ℝ := A * ((1 / 4 : ℝ) ^ 26)
  have hCi : 0 < Cinside := div_pos (mul_pos hA hC₀) (pow_pos hM 26)
  have hCo : 0 < Coutside := mul_pos hA (by positivity)
  refine ⟨min Cinside Coutside, lt_min hCi hCo, ?_⟩
  intro q hq
  let E := Real.exp (-((2 + ε) * rationalRadialHeight q))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hEOne : E ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [rationalRadialHeight_nonneg q]
  by_cases hx : |(q : ℝ)| ≤ B
  · have hr : affineRadial (q : ℝ) ≤ M := affine_radial_normalization_bound hx
    have hPower := pow_le_pow_left₀ (affineRadial_pos (q : ℝ)).le hr 26
    have hprod := hProduct (⟨q, hq⟩ : Q)
    have hBound : Cinside * E ≤
        ‖actualComplexBoundary.eval (q : ℂ)‖ / affineRadial (q : ℝ) ^ 26 := by
      calc
        Cinside * E = A * (C₀ * E) / M ^ 26 := by dsimp [Cinside]; ring
        _ ≤ A * (∏ α ∈ actualBoundaryRoots, dist (q : ℂ) α) / M ^ 26 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hA.le)
            (pow_nonneg hM.le _)
        _ = ‖actualComplexBoundary.eval (q : ℂ)‖ / M ^ 26 := by
          rw [actual_boundary_norm_factorization]
        _ ≤ ‖actualComplexBoundary.eval (q : ℂ)‖ / affineRadial (q : ℝ) ^ 26 :=
          div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos (affineRadial_pos _) 26) hPower
    exact (mul_le_mul_of_nonneg_right (min_le_left Cinside Coutside) hE).trans hBound
  · have hBound : Coutside ≤
        ‖actualComplexBoundary.eval (q : ℂ)‖ / affineRadial (q : ℝ) ^ 26 := by
      simpa only [Complex.ofReal_ratCast] using
        actual_normalized_section_lower_outside hB hRoots (le_of_not_ge hx)
    exact ((mul_le_mul_of_nonneg_right (min_le_right Cinside Coutside) hE).trans
      (mul_le_of_le_one_right hCo.le hEOne)).trans hBound

/-- The stated Roth budget for the actual normalized boundary polynomial.
This theorem is conditional on Roth alone; the normalized factorization and
all root-type and chart estimates above are proved rather than assumed. -/
theorem actual_boundary_roth_proximity (hRoth : Atlas.RothTheorem)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ q : ℚ,
      (PrymDoubleConic.Certificates.boundaryPolynomial (K := ℝ)).eval (q : ℝ) ≠ 0 →
      -Real.log (|(PrymDoubleConic.Certificates.boundaryPolynomial (K := ℝ)).eval
          (q : ℝ)| / ((q : ℝ) ^ 2 + 1) ^ 13) ≤
        (2 + ε) * rationalRadialHeight q + C := by
  obtain ⟨c, hc, hLower⟩ := actual_boundary_roth_normalized_lower hRoth hε
  refine ⟨-Real.log c, ?_⟩
  intro q hq
  have hqc : actualComplexBoundary.eval (q : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_ratCast, actual_boundary_real_complex_eval]
    exact Complex.ofReal_ne_zero.mpr hq
  have hNorm : ‖actualComplexBoundary.eval (q : ℂ)‖ =
      |(PrymDoubleConic.Certificates.boundaryPolynomial (K := ℝ)).eval (q : ℝ)| := by
    rw [← Complex.ofReal_ratCast, actual_boundary_real_complex_eval,
      Complex.norm_real, Real.norm_eq_abs]
  have hPower : affineRadial (q : ℝ) ^ 26 = ((q : ℝ) ^ 2 + 1) ^ 13 := by
    have hsq := PrymFixedModelRealization.radialLength_sq (q : ℝ) 1
    change affineRadial (q : ℝ) ^ 2 = (q : ℝ) ^ 2 + 1 ^ 2 at hsq
    rw [show 26 = 2 * 13 by norm_num, pow_mul, hsq]
    norm_num
  have h := hLower q hqc
  rw [hNorm, hPower] at h
  have hl := Real.log_le_log (mul_pos hc (Real.exp_pos _)) h
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  linarith

end ArithCoh.Parshin.PrymRothSlope
