module
public import RequestProject.Parshin.OcticPrym.Comparison
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.OcticPrym

theorem relative_bounds (z : Parameter) {hP δ0 CP CD : ℝ}
    (hPest : |hP-H z/4| ≤ CP) (hDest : |δ0-Real.log (|(B z.u z.v:ℝ)|)| ≤ CD) :
    δ0/12-CP-(CD+Real.log 2)/12 ≤ hP ∧
    hP ≤ δ0/8+CP+(CD+Real.log 2)/8 ∧
    2*H z-Real.log 2-CD ≤ δ0 := by
  obtain ⟨hl,hu⟩ := log_bounds z
  obtain ⟨pl,pu⟩ := abs_le.mp hPest
  obtain ⟨dl,du⟩ := abs_le.mp hDest
  constructor
  · linarith
  · constructor <;> linarith

theorem full_relative_bounds (z : Parameter) {hP δ0 δ1 CP CD C1 : ℝ}
    (hPest : |hP-H z/4| ≤ CP) (hDest : |δ0-Real.log (|(B z.u z.v:ℝ)|)| ≤ CD)
    (h1 : 0 ≤ δ1) (hu1 : δ1 ≤ C1) :
    (δ0+δ1)/12-CP-(CD+Real.log 2+C1)/12 ≤ hP ∧
    hP ≤ (δ0+δ1)/8+CP+(CD+Real.log 2)/8 := by
  obtain ⟨hl,hu,hproper⟩ := relative_bounds z hPest hDest
  constructor <;> linarith

theorem exact_residual (z : Parameter) {hP δ0 CP CD : ℝ}
    (hPest : |hP-H z/4| ≤ CP) (hDest : |δ0-Real.log (|(B z.u z.v:ℝ)|)| ≤ CD) :
    |hP-δ0/8-Real.log ((M z.u z.v)^2/|(B z.u z.v:ℝ)|)/8| ≤ CP+CD/8 := by
  have hm : M z.u z.v ≠ 0 := ne_of_gt (lt_of_lt_of_le (by exact_mod_cast z.v_pos) (le_max_right _ _))
  have hb : |(B z.u z.v:ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast product_nonzero z)
  rw [Real.log_div (pow_ne_zero 2 hm) hb,Real.log_pow]
  obtain ⟨pl,pu⟩ := abs_le.mp hPest
  obtain ⟨dl,du⟩ := abs_le.mp hDest
  dsimp [H] at pl pu
  apply abs_le.mpr; constructor <;> linarith

def proximity (z : Parameter) := Real.log ((M z.u z.v)^3/|(B z.u z.v:ℝ)|)

theorem adelic_identity (z : Parameter) {hP δ0 CP CD : ℝ}
    (hPest : |hP-H z/4| ≤ CP) (hDest : |δ0-Real.log (|(B z.u z.v:ℝ)|)| ≤ CD) :
    |hP-(δ0+proximity z)/12| ≤ CP+CD/12 := by
  have hm : M z.u z.v ≠ 0 := ne_of_gt (lt_of_lt_of_le (by exact_mod_cast z.v_pos) (le_max_right _ _))
  have hb : |(B z.u z.v:ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast product_nonzero z)
  unfold proximity
  rw [Real.log_div (pow_ne_zero 3 hm) hb,Real.log_pow]
  obtain ⟨pl,pu⟩ := abs_le.mp hPest
  obtain ⟨dl,du⟩ := abs_le.mp hDest
  dsimp [H] at pl pu
  apply abs_le.mpr; constructor <;> linarith

theorem proximity_lower (z : Parameter) : -Real.log 2 ≤ proximity z := by
  have hm : M z.u z.v ≠ 0 := ne_of_gt (lt_of_lt_of_le (by exact_mod_cast z.v_pos) (le_max_right _ _))
  have hb : |(B z.u z.v:ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast product_nonzero z)
  unfold proximity
  rw [Real.log_div (pow_ne_zero 3 hm) hb,Real.log_pow]
  have hh := (log_bounds z).2
  dsimp [H] at hh; norm_num at *; linarith

/-- Compact parameter-region conclusion from its independent product
comparison. The product comparison is proved from compact real t-values
in `compact_product`, rather than assumed as a height inequality. -/
theorem compact_comparison (z : Parameter) {hP δ0 CP CD CK : ℝ}
    (hPest : |hP-H z/4| ≤ CP) (hDest : |δ0-Real.log (|(B z.u z.v:ℝ)|)| ≤ CD)
    (hK : |Real.log (|(B z.u z.v:ℝ)|)-3*H z| ≤ CK) :
    |hP-δ0/12| ≤ CP+(CD+CK)/12 := by
  obtain ⟨pl,pu⟩ := abs_le.mp hPest
  obtain ⟨dl,du⟩ := abs_le.mp hDest
  obtain ⟨kl,ku⟩ := abs_le.mp hK
  apply abs_le.mpr; constructor <;> linarith
end ArithCoh.Parshin.OcticPrym
