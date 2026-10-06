module
public import RequestProject.Parshin.ModuliChart.Estimates
public import RequestProject.Parshin.Atlas.Inputs
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.ModuliChart

theorem discriminant_log {a0 r D : ℝ} (a : Fin 6 → ℝ)
    (h0 : 0 < a0) (ha : ∀ i, a i ≠ 0) (hr : r ≠ 0)
    (hD : D = a0^21*(∏ i, a i)*r) :
    Real.log |D| = 21*Real.log a0+(∑ i, Real.log |a i|)+Real.log |r| := by
  rw [hD,abs_mul,abs_mul,abs_pow,abs_of_pos h0,
    Real.log_mul (mul_ne_zero (pow_ne_zero _ h0.ne') (by simpa only [Finset.abs_prod] using Finset.prod_ne_zero_iff.mpr (fun i _ => abs_ne_zero.mpr (ha i)))) (abs_ne_zero.mpr hr),
    Real.log_mul (pow_ne_zero _ h0.ne') (by simpa only [Finset.abs_prod] using Finset.prod_ne_zero_iff.mpr (fun i _ => abs_ne_zero.mpr (ha i))),Real.log_pow,Finset.abs_prod]
  rw [Real.log_prod (fun i _ => abs_ne_zero.mpr (ha i))]
  norm_num

theorem compact_discriminant_log {a0 r D : ℝ} (s : Fin 6 → ℝ)
    (h0 : 0 < a0) (hs : ∀ i, s i ≠ 0) (hr : r ≠ 0)
    (hD : D = a0^21*(∏ i, a0*s i)*r) :
    Real.log |D| = 27*Real.log a0+(∑ i, Real.log |s i|)+Real.log |r| := by
  have h := discriminant_log (fun i => a0*s i) h0 (fun i => mul_ne_zero h0.ne' (hs i)) hr hD
  simp only [abs_mul,abs_of_pos h0,Real.log_mul h0.ne' (abs_ne_zero.mpr (hs _)),Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  simp only [Real.log_abs]
  linarith

/-- Compactness is applied to the actual determinant, with positivity on
the entire subchart, before extracting a uniform height constant. -/
theorem compact_height {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {G H J h : X → ℝ} (hG : Continuous G) (hpos : ∀ x, 0 < G x)
    (hJ : ∀ x, 0 ≤ J x)
    (hh : ∀ x, h x = 3*H x-J x-1/2*Real.log (G x)) :
    ∃ C : ℝ, ∀ x, h x ≤ 3*H x+C := by
  rcases isCompact_univ.exists_isMinOn Set.univ_nonempty hG.continuousOn with ⟨x,hx,hmin⟩
  refine ⟨-1/2*Real.log (G x),?_⟩
  intro y
  have hl := Real.log_le_log (hpos x) (hmin (Set.mem_univ y))
  have hj := hJ y; rw [hh y]; linarith
end ArithCoh.Parshin.ModuliChart
