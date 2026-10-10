module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Scaling law for the spectral Dirichlet series. If every eigenvalue is
multiplied by a positive constant `c`, the series at `s` (for Re s > 1, or
wherever it converges) is multiplied by `c ^ (-s)`. This is the algebraic
input for the scaling anomaly of the zeta-regularized determinant. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.ZetaScaling

/-- Termwise scaling of a complex power of a positive real eigenvalue. -/
theorem scaled_term (c : ℝ) (hc : 0 < c) (x : ℝ) (heig : 0 < x) (s : ℂ) :
    ((c * x : ℝ) : ℂ) ^ (-s) = (c : ℂ) ^ (-s) * (x : ℂ) ^ (-s) := by
  rw [Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg hc.le heig.le _

/-- The Dirichlet series of the scaled spectrum is `c ^ (-s)` times the
original one, unconditionally (tsum of a scalar multiple). -/
theorem scaled_tsum {ι : Type*} (f : ι → ℝ) (c : ℝ) (hc : 0 < c)
    (hf : ∀ i, 0 < f i) (s : ℂ) :
    ∑' i, ((c * f i : ℝ) : ℂ) ^ (-s) = (c : ℂ) ^ (-s) * ∑' i, (f i : ℂ) ^ (-s) := by
  simp_rw [scaled_term c hc _ (hf _) s]
  rw [tsum_mul_left]

end ArithCoh.Archimedean.ZetaScaling

end
