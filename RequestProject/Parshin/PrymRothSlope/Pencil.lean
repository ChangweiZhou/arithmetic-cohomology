import Mathlib.Tactic

/-!
Numerical consequences for fixed semistable pencils. The surface Euler,
Noether and classical surface inequality are explicit numerical inputs;
this module does not construct surfaces or prove classical Miyaoka--Yau.
The arithmetic comparison and individual-root approximation producers
remain separate. In particular, no arithmetic upper bound is a premise.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymRothSlope

/-- The relative genus and Euler identities imply the exact surface budget. -/
theorem surface_budget_identity {a N chi k2 c2 g : ℝ}
    (ha : a = chi + (g-1)) (hN : N = c2 + 4*(g-1))
    (hNoether : 12*chi = k2+c2) :
    N-3*a = g-1+(3*c2-k2)/4 := by
  linarith

theorem surface_budget {a N chi k2 c2 g : ℝ}
    (ha : a = chi + (g-1)) (hN : N = c2 + 4*(g-1))
    (hNoether : 12*chi = k2+c2) (hSurface : k2 ≤ 3*c2) :
    3*a+(g-1) ≤ N := by
  have h := surface_budget_identity ha hN hNoether
  linarith

theorem genus_three_surface_budget {a N chi k2 c2 : ℝ}
    (ha : a = chi+2) (hN : N = c2+8)
    (hNoether : 12*chi = k2+c2) (hSurface : k2 ≤ 3*c2) :
    3*a+2 ≤ N := by
  have h := surface_budget (g := 3) (by linarith : a = chi+(3-1))
    (by linarith : N = c2+4*(3-1)) hNoether hSurface
  norm_num at h
  exact h

/-- Cancellation is proved from the correlated norm/delta expansions for
every positive genus parameter. The log L terms cancel before any estimate. -/
theorem pencil_noether_error {a N g H L h W D delta constant Ch CD CF : ℝ}
    (hg : g ≠ 0) (hNoether : 12*h = W+D+delta+constant)
    (hh : |h-(a*H-(1/2:ℝ)*Real.log L)| ≤ Ch)
    (hd : |D-(N*H-L)| ≤ CD)
    (hf : |delta-(((4*g-1)/(3*g))*L-6*Real.log L)| ≤ CF) :
    |W-((12*a-N)*H-((g-1)/(3*g))*L)| ≤
      12*Ch+CD+CF+|constant| := by
  have he : (4*g-1)/(3*g) = 1+(g-1)/(3*g) := by
    field_simp
    ring
  rw [he] at hf
  obtain ⟨hhl,hhu⟩ := abs_le.mp hh
  obtain ⟨hdl,hdu⟩ := abs_le.mp hd
  obtain ⟨hfl,hfu⟩ := abs_le.mp hf
  apply abs_le.mpr
  constructor <;> nlinarith [neg_abs_le constant,le_abs_self constant]

theorem pencil_defect_error {a N g H L W D CW CD : ℝ}
    (hg : g ≠ 0)
    (hw : |W-((12*a-N)*H-((g-1)/(3*g))*L)| ≤ CW)
    (hd : |D-(N*H-L)| ≤ CD) :
    |W-3*D-((12*a-4*N)*H+((8*g+1)/(3*g))*L)| ≤ CW+3*CD := by
  have he : (8*g+1)/(3*g) = 3-(g-1)/(3*g) := by
    field_simp
    ring
  rw [he]
  obtain ⟨hwl,hwu⟩ := abs_le.mp hw
  obtain ⟨hdl,hdu⟩ := abs_le.mp hd
  apply abs_le.mpr
  constructor <;> nlinarith

/-- A fixed genus pencil bound from the surface budget and proximity input.
This is a conditional arithmetic consequence, not a theorem about all M_g. -/
theorem pencil_defect_upper {a N g H L W D eps C CW CD : ℝ}
    (hg : 0 < g) (hH : 0 ≤ H) (hbudget : 3*a+(g-1) ≤ N)
    (hL : L ≤ (2+eps)*H+C)
    (hw : |W-((12*a-N)*H-((g-1)/(3*g))*L)| ≤ CW)
    (hd : |D-(N*H-L)| ≤ CD) :
    W-3*D ≤ (-4*(g-1)+((8*g+1)/(3*g))*(2+eps))*H+
      ((8*g+1)/(3*g))*C+CW+3*CD := by
  have he := (abs_le.mp (pencil_defect_error hg.ne' hw hd)).2
  have hb : 0 ≤ (8*g+1)/(3*g) := by positivity
  have hLp := mul_le_mul_of_nonneg_left hL hb
  have hNp := mul_le_mul_of_nonneg_right hbudget hH
  nlinarith

theorem genus_three_defect_upper {a N H L W D eps C CW CD : ℝ}
    (hH : 0 ≤ H) (hbudget : 3*a+2 ≤ N)
    (hL : L ≤ (2+eps)*H+C)
    (hw : |W-((12*a-N)*H-(2/9:ℝ)*L)| ≤ CW)
    (hd : |D-(N*H-L)| ≤ CD) :
    W-3*D ≤ ((-22+25*eps)/9)*H+(25/9:ℝ)*C+CW+3*CD := by
  have h := pencil_defect_upper (g := 3) (by norm_num) hH
    (by norm_num; exact hbudget) hL
    (by norm_num; exact hw) hd
  convert h using 1 <;> ring

/-- Epsilon=1/2 leaves the explicit strict margin -19/18. -/
theorem genus_three_half_epsilon_upper {a N H L W D C CW CD : ℝ}
    (hH : 0 ≤ H) (hbudget : 3*a+2 ≤ N)
    (hL : L ≤ (5/2:ℝ)*H+C)
    (hw : |W-((12*a-N)*H-(2/9:ℝ)*L)| ≤ CW)
    (hd : |D-(N*H-L)| ≤ CD) :
    W ≤ 3*D-(19/18:ℝ)*H+(25/9:ℝ)*C+CW+3*CD := by
  have he := genus_three_defect_upper (eps := 1/2) hH hbudget
    (by norm_num; exact hL) hw hd
  norm_num at he
  linarith

/-- The same strict margin works for every genus at least three; the
genus-specific surface budget has only become stronger. -/
theorem all_genus_half_epsilon_upper {a N g H L W D C CW CD : ℝ}
    (hg : 3 ≤ g) (hH : 0 ≤ H) (hL0 : 0 ≤ L)
    (hbudget : 3*a+(g-1) ≤ N) (hL : L ≤ (5/2:ℝ)*H+C)
    (hw : |W-((12*a-N)*H-((g-1)/(3*g))*L)| ≤ CW)
    (hd : |D-(N*H-L)| ≤ CD) :
    W ≤ 3*D-(19/18:ℝ)*H+(25/9:ℝ)*C+CW+3*CD := by
  have hgp : 0 < g := by linarith
  have he := (abs_le.mp (pencil_defect_error hgp.ne' hw hd)).2
  have hbeta : (8*g+1)/(3*g) ≤ (25/9:ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 3*g)).mpr
    nlinarith
  have hLb := mul_le_mul_of_nonneg_right hbeta hL0
  have hLp := mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 25/9)
  have hNb : 3*a+2 ≤ N := by linarith
  have hNp := mul_le_mul_of_nonneg_right hNb hH
  nlinarith

end ArithCoh.Parshin.PrymRothSlope
