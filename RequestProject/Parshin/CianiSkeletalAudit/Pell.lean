module
public import RequestProject.Parshin.CianiSkeletalAudit.Moduli
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiSkeletalAudit

/-- The norm-one Pell approximants from this archive. -/
def pell : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => let x := pell n; (3*x.1+4*x.2, 2*x.1+3*x.2)

theorem pell_norm (n : ℕ) : (pell n).1^2 = 2*(pell n).2^2+1 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih => simp only [pell]; nlinarith

theorem pell_growth (n : ℕ) : n+1 ≤ (pell n).1 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih => simp only [pell]; omega

theorem pell_coprime (n : ℕ) : (pell n).1.Coprime (pell n).2 := by
  let g := Nat.gcd (pell n).1 (pell n).2
  have hu : (g:ℤ) ∣ ((pell n).1:ℤ) := by exact_mod_cast Nat.gcd_dvd_left _ _
  have hw : (g:ℤ) ∣ ((pell n).2:ℤ) := by exact_mod_cast Nat.gcd_dvd_right _ _
  have hd : (g:ℤ) ∣ ((pell n).1:ℤ)^2-2*((pell n).2:ℤ)^2 :=
    dvd_sub (dvd_pow hu (by norm_num)) (dvd_mul_of_dvd_right (dvd_pow hw (by norm_num)) _)
  have hn : ((pell n).1:ℤ)^2 = 2*((pell n).2:ℤ)^2+1 := by exact_mod_cast pell_norm n
  have h1 : (g:ℤ) ∣ 1 := by convert hd using 1 <;> linarith
  have : g ∣ 1 := by exact_mod_cast h1
  exact Nat.dvd_one.mp this

noncomputable def pellJ (n : ℕ) : ℝ := SliceJ ((((pell n).2:ℝ)/((pell n).1:ℝ))^2)

/-- Exact pole expression, valid for every real norm-one pair with U >= 1. -/
theorem pell_j_formula (U V : ℝ) (hU : 1 ≤ U) (hnorm : U^2 = 2*V^2+1) :
    SliceJ ((V/U)^2) = 64*(8*U^2-3)^3/(2*U^2-1) := by
  have hu : U ≠ 0 := by linarith
  have hd : 2*U^2-1 ≠ 0 := by nlinarith
  have hv : V^2 = (U^2-1)/2 := by linarith
  unfold SliceJ
  rw [div_pow, hv]
  field_simp
  <;> ring

/-- Quantified quartic growth, stronger than the sampled logarithmic ratios. -/
theorem pell_j_bounds (U : ℝ) (hU : 1 ≤ U) :
    4000*U^4 ≤ 64*(8*U^2-3)^3/(2*U^2-1) ∧
    64*(8*U^2-3)^3/(2*U^2-1) ≤ 32768*U^4 := by
  have hu2 : 1 ≤ U^2 := by nlinarith
  have hd : 0 < 2*U^2-1 := by linarith
  have hlo : (5*U^2)^3 ≤ (8*U^2-3)^3 := by gcongr <;> nlinarith
  have hhi : (8*U^2-3)^3 ≤ (8*U^2)^3 := by gcongr <;> nlinarith
  constructor
  · apply (le_div_iff₀ hd).2
    nlinarith [sq_nonneg (U^2), sq_nonneg (U^3)]
  · apply (div_le_iff₀ hd).2
    have hm := mul_nonneg (show 0 ≤ U^4 by positivity) (show 0 ≤ U^2-1 by linarith)
    nlinarith

theorem pell_j_unbounded : ∀ B : ℝ, ∃ n : ℕ, B < pellJ n := by
  intro B
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hu : (n:ℝ)+1 ≤ (pell n).1 := by exact_mod_cast pell_growth n
  have hU : (1:ℝ) ≤ (pell n).1 := by linarith
  have hnorm : ((pell n).1:ℝ)^2 = 2*((pell n).2:ℝ)^2+1 := by exact_mod_cast pell_norm n
  have hb := (pell_j_bounds ((pell n).1:ℝ) hU).1
  rw [← pell_j_formula _ ((pell n).2:ℝ) hU hnorm] at hb
  have hs : (1:ℝ) ≤ ((pell n).1:ℝ)^2 := by nlinarith
  have hs' : ((pell n).1:ℝ)^2 ≤ ((pell n).1:ℝ)^4 := by nlinarith [sq_nonneg (((pell n).1:ℝ)^2-1)]
  refine ⟨n, ?_⟩
  unfold pellJ
  nlinarith [sq_nonneg (((pell n).1:ℝ)-1)]
end ArithCoh.Parshin.CianiSkeletalAudit
