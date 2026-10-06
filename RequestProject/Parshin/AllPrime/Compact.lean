module
public import RequestProject.Parshin.AllPrime.Homogeneous
public import Mathlib.Topology.Order.Compact
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.AllPrime
open ArithCoh.Parshin.K4Pencil

def nonconstantCoefficient (i : ℕ) : ℤ := if i = 20 then 15 else lowCoefficient (i+1)
def compactMargin : ℝ := 367063952727177287

theorem nonconstant_sum :
    (∑ i ∈ Finset.range 21, |nonconstantCoefficient i|) = (94625377822476217:ℤ) := by
  norm_num [Finset.sum_range_succ,nonconstantCoefficient,lowCoefficient]

theorem nonconstant_expansion (t : ℝ) :
    D t = D 0+∑ i ∈ Finset.range 21, (nonconstantCoefficient i:ℝ)*t^(i+1) := by
  norm_num [Finset.sum_range_succ,nonconstantCoefficient,lowCoefficient,D]
  <;> ring

theorem compact_D {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : D t ≤ -compactMargin := by
  have hterm (i : ℕ) : (nonconstantCoefficient i:ℝ)*t^(i+1) ≤ (|nonconstantCoefficient i|:ℝ) := by
    have h := mul_le_mul_of_nonneg_right (le_abs_self (nonconstantCoefficient i:ℝ))
      (pow_nonneg h0 (i+1))
    have h' := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1 : t^(i+1) ≤ 1)
      (abs_nonneg (nonconstantCoefficient i:ℝ))
    nlinarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range 21) => hterm i)
  have hconst : (∑ i ∈ Finset.range 21, (|nonconstantCoefficient i|:ℝ)) = 94625377822476217 := by
    exact_mod_cast nonconstant_sum
  rw [hconst] at hsum
  rw [nonconstant_expansion]
  norm_num [D,compactMargin] at hsum ⊢
  linarith

theorem compact_D_negative {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : D t < 0 := by
  have h := compact_D h0 h1
  norm_num [compactMargin] at h
  linarith

theorem compact_boundary_growth {u v : ℝ} (hv : 0 < v)
    (h0 : 0 ≤ u/v) (h1 : u/v ≤ 1) : compactMargin*v^27 ≤ |boundary u v| := by
  rw [boundary_division u v (ne_of_gt hv),abs_mul,abs_of_pos (pow_pos hv 27),
    abs_of_neg (compact_D_negative h0 h1)]
  have h := mul_le_mul_of_nonneg_left (compact_D h0 h1) (pow_nonneg hv.le 27)
  nlinarith

theorem compact_boundary_log {u v : ℝ} (hv : 0 < v)
    (h0 : 0 ≤ u/v) (h1 : u/v ≤ 1) :
    27*Real.log v+Real.log compactMargin ≤ Real.log |boundary u v| := by
  have hc : 0 < compactMargin := by norm_num [compactMargin]
  have h := Real.log_le_log (by positivity : 0 < compactMargin*v^27)
    (compact_boundary_growth hv h0 h1)
  rw [Real.log_mul (ne_of_gt hc) (by positivity),Real.log_pow] at h
  norm_num at h
  rw [Real.log_abs]
  linarith

/-- The positive minimum is derived from continuity and pointwise positivity,
not supplied as an unexplained positive constant. -/
theorem positive_compact_minimum {G : ℝ → ℝ}
    (hcont : ContinuousOn G (Set.Icc 0 1)) (hpos : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < G t) :
    ∃ m : ℝ, 0 < m ∧ (∃ t ∈ Set.Icc (0:ℝ) 1, G t = m) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, m ≤ G t := by
  rcases isCompact_Icc.exists_isMinOn (show (Set.Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩)
    hcont with ⟨t,ht,hmin⟩
  exact ⟨G t,hpos t ht,⟨t,ht,rfl⟩,hmin⟩

theorem compact_delta_lower {δ : ℝ → ℝ} (hcont : ContinuousOn δ (Set.Icc 0 1)) :
    ∃ m : ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1, m ≤ δ t := by
  rcases isCompact_Icc.exists_isMinOn (show (Set.Icc (0:ℝ) 1).Nonempty from ⟨0,by norm_num⟩)
    hcont with ⟨t,ht,hmin⟩
  exact ⟨δ t,hmin⟩
end ArithCoh.Parshin.AllPrime
