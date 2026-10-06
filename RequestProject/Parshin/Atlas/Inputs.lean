module
public import RequestProject.Parshin.Atlas.Complete
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Atlas
open ArithCoh.Parshin.AllPrime

/-- Elementary budget follows from an integral nonzero polynomial value and
an upper local factor bound. The degree is 21, excluding the infinity factor. -/
theorem elementary_proximity {u v : ℤ} {α C : ℝ}
    (hv : 0 < v) (hNZ : homogeneousD u v ≠ 0)
    (hC : 0 < C)
    (hfactor : |((homogeneousD u v:ℤ):ℝ)| ≤ C*(v:ℝ)^21*|(u:ℝ)/(v:ℝ)-α|) :
    Real.log (|(u:ℝ)/(v:ℝ)-α|)⁻¹ ≤ 21*Real.log (v:ℝ)+Real.log C := by
  have hvR : (0:ℝ) < v := by exact_mod_cast hv
  have hN : (1:ℝ) ≤ |((homogeneousD u v:ℤ):ℝ)| := by
    exact_mod_cast Int.one_le_abs hNZ
  have hp : 0 < C*(v:ℝ)^21 := by positivity
  have hd : 0 < |(u:ℝ)/(v:ℝ)-α| := by nlinarith
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 1) (hN.trans hfactor)
  rw [Real.log_one,Real.log_mul (ne_of_gt hp) (ne_of_gt hd),
    Real.log_mul (ne_of_gt hC) (by positivity),Real.log_pow] at hh
  rw [Real.log_inv]
  linarith

/-- A standard Roth distance estimate implies the logarithmic budget. -/
theorem roth_proximity {v c dist η : ℝ} (hv : 0 < v) (hc : 0 < c)
    (hR : c*v^(-(2+η)) ≤ dist) :
    Real.log dist⁻¹ ≤ (2+η)*Real.log v-Real.log c := by
  have hp : 0 < c*v^(-(2+η)) := mul_pos hc (Real.rpow_pos_of_pos hv _)
  have hd : 0 < dist := hp.trans_le hR
  have hh := Real.log_le_log hp hR
  rw [Real.log_mul (ne_of_gt hc) (ne_of_gt (Real.rpow_pos_of_pos hv _)),
    Real.log_rpow hv,Real.log_inv] at *
  nlinarith

/-- Removing the singular terms leaves a continuous function on a compact
parameter space; only then is a uniform bound extracted. -/
theorem compact_remainder_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] {R : X → ℝ} (hR : Continuous R) :
    ∃ C : ℝ, ∀ x, |R x| ≤ C := by
  rcases isCompact_univ.exists_isMaxOn Set.univ_nonempty hR.abs.continuousOn with ⟨x,hx,hmax⟩
  exact ⟨|R x|,fun y => hmax (Set.mem_univ y)⟩

theorem metric_extension_coupling {δ logG logPeriod L c rδ rσ : ℝ}
    (hδ : δ = c*L-6*logPeriod+rδ) (hσ : 1/2*logG = 1/2*logPeriod+rσ) :
    δ+6*logG-c*L = rδ+12*rσ := by linarith

theorem coupling_error {rδ rσ Cδ Cσ : ℝ} (hδ : |rδ| ≤ Cδ) (hσ : |rσ| ≤ Cσ) :
    |rδ+12*rσ| ≤ Cδ+12*Cσ := by
  have h := abs_add_le rδ (12*rσ)
  rw [abs_mul] at h
  norm_num at h
  linarith
end ArithCoh.Parshin.Atlas
