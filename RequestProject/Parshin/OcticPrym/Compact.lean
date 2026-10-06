module
public import RequestProject.Parshin.OcticPrym.Closing
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.OcticPrym

def boundaryCorrection (t : ℝ) := 3*Real.log (max |t| 1)-Real.log |t|-Real.log |t-1|

theorem compact_product_identity (z : Parameter) :
    3*H z-Real.log (|(B z.u z.v:ℝ)|) = boundaryCorrection ((z.u:ℝ)/(z.v:ℝ)) := by
  let t : ℝ := (z.u:ℝ)/(z.v:ℝ)
  have hv : (0:ℝ) < z.v := by exact_mod_cast z.v_pos
  have ht : t ≠ 0 := div_ne_zero (by exact_mod_cast z.u_ne) hv.ne'
  have ht1 : t-1 ≠ 0 := by
    intro h
    have he : (z.u:ℝ)=(z.v:ℝ) := by apply (div_eq_one_iff_eq hv.ne').mp; linarith
    exact z.different (by exact_mod_cast he)
  have hu : (z.u:ℝ)=t*(z.v:ℝ) := by dsimp [t]; field_simp
  have hdiff : (z.u:ℝ)-(z.v:ℝ)=(t-1)*(z.v:ℝ) := by rw [hu]; ring
  have hm : M z.u z.v=(z.v:ℝ)*max |t| 1 := by
    unfold M; rw [hu,abs_mul,abs_of_pos hv]
    calc max (|t| * (z.v:ℝ)) (z.v:ℝ) = max ((z.v:ℝ)*|t|) ((z.v:ℝ)*1) := by rw [mul_comm |t|,mul_one]
         _ = (z.v:ℝ)*max |t| 1 := (mul_max_of_nonneg |t| 1 hv.le).symm
  have hb : |(B z.u z.v:ℝ)|=(z.v:ℝ)^3*|t| * |t-1| := by
    simp only [B,Int.cast_mul,Int.cast_sub,abs_mul]
    rw [hdiff,hu,abs_mul,abs_mul,abs_of_pos hv]
    ring
  have hmax : (0:ℝ) < max |t| 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  rw [hb,Real.log_mul (mul_ne_zero (pow_ne_zero 3 hv.ne') (abs_ne_zero.mpr ht)) (abs_ne_zero.mpr ht1),
    Real.log_mul (pow_ne_zero 3 hv.ne') (abs_ne_zero.mpr ht),Real.log_pow]
  dsimp [H,boundaryCorrection]
  rw [hm,Real.log_mul hv.ne' hmax.ne']
  dsimp [t] at *; ring

/-- Compactness applies to a continuous real parameter map avoiding all
three boundary points; infinity is excluded by being a real-valued map. -/
theorem compact_product {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (t : X → ℝ) (hcont : Continuous t) (h0 : ∀ x, t x ≠ 0) (h1 : ∀ x, t x ≠ 1) :
    ∃ CK : ℝ, ∀ x z, (z.u:ℝ)/(z.v:ℝ)=t x →
      |Real.log (|(B z.u z.v:ℝ)|)-3*H z| ≤ CK := by
  have hh : Continuous (fun x => boundaryCorrection (t x)) := by
    unfold boundaryCorrection
    apply Continuous.sub
    · exact (continuous_const.mul ((hcont.abs.max continuous_const).log
        (fun x => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right _ _))))).sub
        (hcont.abs.log (fun x => abs_ne_zero.mpr (h0 x)))
    · exact (hcont.sub continuous_const).abs.log (fun x => abs_ne_zero.mpr (sub_ne_zero.mpr (h1 x)))
  obtain ⟨CK,hCK⟩ := ArithCoh.Parshin.Atlas.compact_remainder_bound hh
  refine ⟨CK,fun x z he => ?_⟩
  rw [abs_sub_comm,compact_product_identity z,he]
  exact hCK x
end ArithCoh.Parshin.OcticPrym
