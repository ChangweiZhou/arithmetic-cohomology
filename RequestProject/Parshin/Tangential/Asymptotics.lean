module
public import RequestProject.Parshin.Tangential.Results
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace ArithCoh.Parshin.Tangential
open ArithCoh.Parshin.Transition

/-- Fixed tangential height leaves bounded relative errors. Together with the
actual degree-eight boundary growth this attains coefficient one half. -/
theorem fixed_tangent_endpoint {X : Type*} {l : Filter X} {e Δ V : X → ℝ}
    {N C0 C1 : ℝ} (hV : Tendsto V l atTop)
    (hΔ : ∀ x, |Δ x-8*V x| ≤ C0)
    (he : ∀ x, |e x-1/2*Δ x+2/3*N| ≤ C1) :
    Tendsto Δ l atTop ∧ Tendsto (fun x => e x/Δ x) l (𝓝 (1/2:ℝ)) := by
  have he' (x : X) : |e x-4*V x| ≤ C1+C0/2+|2/3*N| := by
    obtain ⟨h0l,h0u⟩ := abs_le.mp (hΔ x)
    obtain ⟨h1l,h1u⟩ := abs_le.mp (he x)
    have hn := abs_le.mp (le_refl |2/3*N|)
    apply abs_le.mpr; constructor <;> linarith [neg_abs_le (2/3*N),le_abs_self (2/3*N)]
  refine ⟨denominator_atTop hV (by norm_num) hΔ, ?_⟩
  convert bounded_ratio_limit hV (by norm_num : (8:ℝ) ≠ 0) he' hΔ using 1 <;> norm_num

/-- The literal primitive normal sequence u=k+1,v=8u+1 stays in the band. -/
theorem primitive_sequence (k : ℕ) :
    Int.gcd (k+1) (8*(k+1)+1) = 1 ∧
    (0:ℝ) < ((k:ℝ)+1)/(8*((k:ℝ)+1)+1) ∧
    |((k:ℝ)+1)/(8*((k:ℝ)+1)+1)| ≤ 1/4 := by
  have hprim : IsCoprime ((k:ℤ)+1) (8*((k:ℤ)+1)+1) := ⟨-8,1,by ring⟩
  have hg := Int.isCoprime_iff_gcd_eq_one.mp hprim
  have hu : (0:ℝ) < (k:ℝ)+1 := by positivity
  have hv : (0:ℝ) < 8*((k:ℝ)+1)+1 := by positivity
  refine ⟨hg,div_pos hu hv,?_⟩
  rw [abs_of_pos (div_pos hu hv)]
  apply (div_le_iff₀ hv).mpr
  linarith

theorem sequence_log_atTop :
    Tendsto (fun k : ℕ => Real.log (8*((k:ℝ)+1)+1)) atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  have h : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := tendsto_atTop_add_const_right atTop 1 h
  have hv := hu.const_mul_atTop (show (0:ℝ) < 8 by norm_num)
  exact tendsto_atTop_add_const_right atTop 1 hv

/-- Sharpness concerns a fixed tangential fiber. It makes no assertion about
an unrestricted ratio when the tangential height grows. -/
theorem fixed_sequence_sharp {e Δ : ℕ → ℝ} {N C0 C1 : ℝ}
    (hΔ : ∀ k, |Δ k-8*Real.log (8*((k:ℝ)+1)+1)| ≤ C0)
    (he : ∀ k, |e k-1/2*Δ k+2/3*N| ≤ C1) :
    Tendsto Δ atTop atTop ∧ Tendsto (fun k => e k/Δ k) atTop (𝓝 (1/2:ℝ)) ∧
    ∀ c C : ℝ, (∀ k, e k ≤ c*Δ k+C) → 1/2 ≤ c := by
  obtain ⟨hd,hr⟩ := fixed_tangent_endpoint sequence_log_atTop hΔ he
  exact ⟨hd,hr,fun c C h => no_smaller_coefficient hd hr h⟩
end ArithCoh.Parshin.Tangential
