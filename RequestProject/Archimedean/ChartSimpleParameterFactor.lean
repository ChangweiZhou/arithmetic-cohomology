module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic

/-! The actual divided difference removes a simple zero. This is the local
factor needed to express the Green norm in a genuine Cartier frame. -/

@[expose] public noncomputable section
open Filter
open scoped Topology

namespace ArithCoh.Archimedean

/-- The factor is the literal divided difference, with its derivative value
at the zero. Analyticity is proved from the power series, not assumed. -/
theorem analytic_simpleParameter_factor {f : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hzero : f a = 0) (hderiv : deriv f a ≠ 0) :
    AnalyticAt ℂ (dslope f a) a ∧ dslope f a a ≠ 0 ∧
      (∀ z, f z = (z - a) * dslope f a z) ∧
      ∀ᶠ z in 𝓝 a, dslope f a z ≠ 0 := by
  obtain ⟨p, hp⟩ := hf
  have hu : AnalyticAt ℂ (dslope f a) a :=
    ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  have hunit : dslope f a a ≠ 0 := by simpa only [dslope_same] using hderiv
  refine ⟨hu, hunit, ?_, hu.continuousAt.eventually_ne hunit⟩
  intro z
  simpa only [hzero, sub_zero, smul_eq_mul] using (sub_smul_dslope f a z).symm

/-- The factorization has exactly one zero on a neighborhood of the point. -/
theorem analytic_simpleParameter_zero_iff {f : ℂ → ℂ} {a : ℂ}
    (hf : AnalyticAt ℂ f a) (hzero : f a = 0) (hderiv : deriv f a ≠ 0) :
    ∀ᶠ z in 𝓝 a, f z = 0 ↔ z = a := by
  obtain ⟨_, _, heq, hunit⟩ := analytic_simpleParameter_factor hf hzero hderiv
  filter_upwards [hunit] with z hz
  rw [heq z, mul_eq_zero, or_iff_left hz, sub_eq_zero]

end ArithCoh.Archimedean
