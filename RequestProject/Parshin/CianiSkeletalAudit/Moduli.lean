module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiSkeletalAudit
noncomputable section

def L (a q : ℝ) : ℝ := 1-(a+2)*q
def R (a q : ℝ) : ℝ := 1+(2-a)*q
def T (a q : ℝ) : ℝ := 10+3*a+3*(4-a^2)*q
def J0 (a : ℝ) : ℝ := 16*(a^2+12)^3/(a^2-4)^2
def J1 (a q : ℝ) : ℝ := 64*(T a q)^3/((a+2)*(a-2)^2*R a q*(L a q)^2)

theorem parameter_bounds (a : ℝ) (ha : |a| ≤ 1) :
    -1 ≤ a ∧ a ≤ 1 ∧ a^2 ≤ 1 := by
  have h := abs_le.mp ha
  have hs := sq_abs a
  exact ⟨h.1, h.2, by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-a) (by linarith : 0 ≤ 1+a)]⟩

theorem j0_bound (a : ℝ) (ha : |a| ≤ 1) :
    0 < J0 a ∧ J0 a ≤ 16*13^3/9 := by
  have hb := parameter_bounds a ha
  have hp : 0 < a^2+12 := by positivity
  have hd : 9 ≤ (a^2-4)^2 := by nlinarith [sq_nonneg a]
  have hn : (a^2+12)^3 ≤ (13:ℝ)^3 := by gcongr <;> nlinarith
  constructor
  · exact div_pos (by positivity) (by linarith)
  · apply (div_le_iff₀ (by linarith : 0 < (a^2-4)^2)).2
    unfold J0 at *
    nlinarith

/-- Explicit factor estimates for the new two-parameter large band. -/
theorem large_factors (a q : ℝ) (ha : |a| ≤ 1) (hq : 4 ≤ q) :
    3*q/4 ≤ -L a q ∧ q ≤ R a q ∧
    0 < T a q ∧ T a q ≤ (61/4)*q ∧
    1 ≤ (a+2)*(a-2)^2 := by
  have hb := parameter_bounds a ha
  have hq0 : 0 ≤ q := by linarith
  have hlow := mul_nonneg (show 0 ≤ a+1 by linarith) hq0
  have hr := mul_nonneg (show 0 ≤ 1-a by linarith) hq0
  have ht := mul_nonneg (show 0 ≤ 1-a^2 by linarith) hq0
  have ht' := mul_nonneg (sq_nonneg a) hq0
  have hsq : 1 ≤ (a-2)^2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_right (show 1 ≤ a+2 by linarith)
    (show 0 ≤ (a-2)^2 by positivity)
  dsimp [L,R,T]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

theorem large_j1_bound (a q : ℝ) (ha : |a| ≤ 1) (hq : 4 ≤ q) :
    0 < J1 a q ∧ J1 a q ≤ 16*61^3/9 := by
  obtain ⟨hl, hr, ht, htup, hp⟩ := large_factors a q ha hq
  have hqpos : 0 < q := by linarith
  have hL : (3*q/4)^2 ≤ (L a q)^2 := by nlinarith
  have hR0 : 0 ≤ R a q := by linarith
  have hprod0 : 0 ≤ (a+2)*(a-2)^2 := by linarith
  have hden : (9/16)*q^3 ≤ (a+2)*(a-2)^2*R a q*(L a q)^2 := by
    calc
      _ = 1*q*(3*q/4)^2 := by ring
      _ ≤ (a+2)*(a-2)^2*R a q*(L a q)^2 := by gcongr
  have hn : (T a q)^3 ≤ ((61/4)*q)^3 := by gcongr
  have hdpos : 0 < (a+2)*(a-2)^2*R a q*(L a q)^2 := by
    have : 0 < (9/16 : ℝ)*q^3 := by positivity
    linarith
  unfold J1
  constructor
  · exact div_pos (by positivity) hdpos
  · apply (div_le_iff₀ hdpos).2
    nlinarith [mul_le_mul_of_nonneg_left hden (by norm_num : 0 ≤ (16*61^3/9:ℝ))]

theorem large_band_cutoff (a s : ℝ) (ha : |a| ≤ 1) (hs : 2 ≤ |s|) :
    0 < J0 a ∧ J0 a < 404000 ∧ 0 < J1 a (s^2) ∧ J1 a (s^2) < 404000 := by
  have hq : 4 ≤ s^2 := by nlinarith [sq_abs s, sq_nonneg (|s|-2)]
  have h0 := j0_bound a ha
  have h1 := large_j1_bound a (s^2) ha hq
  norm_num at h0 h1
  exact ⟨h0.1, by linarith [h0.2], h1.1, by linarith [h1.2]⟩

theorem small_j1_bound (a q : ℝ) (ha : |a| ≤ 1) (hq0 : 0 ≤ q)
    (hq : q ≤ 1/16) : 0 < J1 a q ∧ J1 a q < 404000 := by
  obtain ⟨hal, hau, ha2⟩ := parameter_bounds a ha
  have hL : 13/16 ≤ L a q := by
    have h := mul_le_mul_of_nonneg_right (show a+2 ≤ 3 by linarith) hq0
    unfold L; nlinarith
  have hR : 1 ≤ R a q := by
    have h := mul_nonneg (show 0 ≤ 2-a by linarith) hq0
    unfold R; linarith
  have hT : 0 < T a q ∧ T a q ≤ 55/4 := by
    have h := mul_nonneg (show 0 ≤ 4-a^2 by nlinarith) hq0
    have h' := mul_nonneg (sq_nonneg a) hq0
    unfold T; constructor <;> nlinarith
  have hprod : 1 ≤ (a+2)*(a-2)^2 := by
    have hsq : 1 ≤ (a-2)^2 := by nlinarith
    calc
      _ = 1*1 := by norm_num
      _ ≤ (a+2)*(a-2)^2 := by gcongr <;> linarith
  have hd : (169/256:ℝ) ≤ (a+2)*(a-2)^2*R a q*(L a q)^2 := by
    calc
      _ = 1*1*(13/16:ℝ)^2 := by norm_num
      _ ≤ (a+2)*(a-2)^2*R a q*(L a q)^2 := by gcongr
  have htpos := hT.1
  have htup := hT.2
  have hn : (T a q)^3 ≤ (55/4:ℝ)^3 := by gcongr
  have hdpos : 0 < (a+2)*(a-2)^2*R a q*(L a q)^2 := by linarith
  unfold J1
  constructor
  · exact div_pos (by positivity) hdpos
  · apply (div_lt_iff₀ hdpos).2
    nlinarith

theorem extended_band_cutoff (a s : ℝ) (ha : |a| ≤ 1)
    (hs : (0 < |s| ∧ |s| ≤ 1/4) ∨ 2 ≤ |s|) :
    |J0 a| ≤ 404000 ∧ |J1 a (s^2)| ≤ 404000 := by
  rcases hs with hs | hs
  · have hq : s^2 ≤ 1/16 := by nlinarith [sq_abs s, abs_nonneg s]
    have h0 := j0_bound a ha
    have h1 := small_j1_bound a (s^2) ha (sq_nonneg s) hq
    rw [abs_of_pos h0.1, abs_of_pos h1.1]
    constructor
    · norm_num at h0; linarith [h0.2]
    · exact le_of_lt h1.2
  · obtain ⟨h0,h0u,h1,h1u⟩ := large_band_cutoff a s ha hs
    rw [abs_of_pos h0, abs_of_pos h1]
    exact ⟨le_of_lt h0u, le_of_lt h1u⟩

def SliceJ (q : ℝ) : ℝ := 64*(5+6*q)^3/((1+2*q)*(1-2*q)^2)

theorem j1_slice (q : ℝ) : J1 0 q = SliceJ q := by
  unfold J1 SliceJ T L R
  calc
    _ = (8*(64*(5+6*q)^3))/(8*((1+2*q)*(1-2*q)^2)) := by
      congr 1 <;> ring
    _ = _ := mul_div_mul_left _ _ (by norm_num : (8:ℝ) ≠ 0)

theorem slice_large_bound (q : ℝ) (hq : 1 ≤ q) :
    0 < SliceJ q ∧ SliceJ q ≤ 42592 := by
  have hqpos : 0 < q := by linarith
  have hn : (5+6*q)^3 ≤ (11*q)^3 := by gcongr <;> linarith
  have hs : q^2 ≤ (1-2*q)^2 := by nlinarith
  have hd : 2*q^3 ≤ (1+2*q)*(1-2*q)^2 := by
    calc
      _ = (2*q)*q^2 := by ring
      _ ≤ (1+2*q)*(1-2*q)^2 := by gcongr <;> linarith
  have hdpos : 0 < (1+2*q)*(1-2*q)^2 := by
    have : 0 < 2*q^3 := by positivity
    linarith
  unfold SliceJ
  constructor
  · exact div_pos (by positivity) hdpos
  · apply (div_le_iff₀ hdpos).2
    nlinarith [mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 42592)]
end
end ArithCoh.Parshin.CianiSkeletalAudit
