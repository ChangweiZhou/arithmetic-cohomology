module
public import RequestProject.Parshin.MetrizedLine
public import RequestProject.Parshin.FreyLattice

/-! # Finite degree from determinant norms

The geometric interface identifies the stable determinant lattice with an
integral residual ideal times the calculated model determinant. This file
proves the normalized finite-degree estimates from the ordinary norm and
arithmetic-section formulas. The estimates themselves are not inputs.
-/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace ArithCoh.Parshin

theorem root_product_norm {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (qa qb qc : K) (a b c : ℚ)
    (hqa : qa^2 = algebraMap ℚ K a) (hqb : qb^2 = algebraMap ℚ K b)
    (hqc : qc^2 = algebraMap ℚ K c) :
    Algebra.norm ℚ (qa*qb*qc)^2 = (a*b*c)^(Module.finrank ℚ K) := by
  have hr : (qa*qb*qc)^2 = algebraMap ℚ K (a*b*c) := by
    rw [mul_pow, mul_pow, hqa, hqb, hqc, map_mul, map_mul]
  have hn := congrArg (Algebra.norm ℚ) hr
  rw [map_pow, Algebra.norm_algebraMap] at hn
  exact hn

/-- The principal coordinate 64c² in degree d, retaining the residual ideal. -/
theorem original_finite_from_norms {c scaleNorm idealNorm D : ℝ} {d : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hJ : 1 ≤ idealNorm)
    (hscale : scaleNorm = (2^6*c^2)^d)
    (hdegree : D = (Real.log scaleNorm-Real.log idealNorm)/(d:ℝ)) :
    D ≤ 2*Real.log c+6*Real.log 2 := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hs : Real.log scaleNorm = (d:ℝ)*(6*Real.log 2+2*Real.log c) := by
    rw [hscale, Real.log_pow, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    norm_num
  have hlogJ := Real.log_nonneg hJ
  rw [hdegree]
  apply (div_le_iff₀ hdR).mpr
  rw [hs]
  nlinarith

/-- The intersection determinant contributes exactly half log(abc). -/
theorem refined_finite_from_norms {c product scaleNorm rootNorm idealNorm D : ℝ} {d : ℕ}
    (hc : 0 < c) (hd : 0 < d)
    (hr : 0 < rootNorm) (hJ : 1 ≤ idealNorm)
    (hscale : scaleNorm = (2^6*c^2)^d) (hroot : rootNorm^2 = product^d)
    (hdegree : D = (Real.log scaleNorm-Real.log (idealNorm*rootNorm))/(d:ℝ)) :
    D ≤ 2*Real.log c+6*Real.log 2-1/2*Real.log product := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hs : Real.log scaleNorm = (d:ℝ)*(6*Real.log 2+2*Real.log c) := by
    rw [hscale, Real.log_pow, Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    norm_num
  have hrootlog := congrArg Real.log hroot
  rw [Real.log_pow, Real.log_pow] at hrootlog
  norm_num at hrootlog
  have hlogJ := Real.log_nonneg hJ
  rw [hdegree, Real.log_mul (by linarith) (ne_of_gt hr)]
  apply (div_le_iff₀ hdR).mpr
  rw [hs]
  nlinarith
end ArithCoh.Parshin
