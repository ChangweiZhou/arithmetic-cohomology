module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiSkeletalAudit

/-- Real character coefficients, after the geometric slope-two exclusion.
These hypotheses encode edge data, not a constructed Berkovich skeleton. -/
theorem edge_budget (b : Fin 3 → ℝ)
    (hsmall : ∀ i, (b i)^2 ≤ 1 ∨ (b i)^2 = 4)
    (hexclusion : ∀ i, (b i)^2 = 4 → ∀ j, j ≠ i → b j = 0) :
    ∑ i, (b i)^2 ≤ 4 := by
  classical
  by_cases h : ∃ i, (b i)^2 = 4
  · obtain ⟨i, hi⟩ := h
    have hb : ∀ j, (b j)^2 = if j = i then 4 else 0 := by
      intro j
      by_cases hj : j = i
      · simp [hj, hi]
      · simp [hj, hexclusion i hi j hj]
    simp [hb]
  · have hb : ∀ i, (b i)^2 ≤ 1 := by
      intro i
      rcases hsmall i with hle | heq
      · exact hle
      · exact False.elim (h ⟨i, heq⟩)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    norm_num at hs
    linarith

/-- Exact finite signed states rather than sampled edge patterns. -/
def Admissible (b : Fin 3 → ℤ) : Prop :=
  (∀ i, -2 ≤ b i ∧ b i ≤ 2) ∧
  (∀ i, b i = 2 ∨ b i = -2 → ∀ j, j ≠ i → b j = 0)

theorem integer_edge_budget (b : Fin 3 → ℤ) (h : Admissible b) :
    ∑ i, ((b i : ℝ)^2) ≤ 4 := by
  apply edge_budget
  · intro i
    by_cases hi : b i = 2 ∨ b i = -2
    · right; rcases hi with hi | hi <;> norm_num [hi]
    · have hb : -1 ≤ b i ∧ b i ≤ 1 := by have := h.1 i; omega
      left
      have hlo : (-1 : ℝ) ≤ b i := by exact_mod_cast hb.1
      have hhi : (b i : ℝ) ≤ 1 := by exact_mod_cast hb.2
      nlinarith
  · intro i hi j hj
    have heq : b i = 2 ∨ b i = -2 := by
      by_contra hh
      have hb : -1 ≤ b i ∧ b i ≤ 1 := by have := h.1 i; omega
      have hlo : (-1 : ℝ) ≤ b i := by exact_mod_cast hb.1
      have hhi : (b i : ℝ) ≤ 1 := by exact_mod_cast hb.2
      nlinarith
    simp [h.2 i heq j hj]

/-- Sum of the three degree-two energy identities, with zero bridge flows.
Stable length and actual Tate-circle identification are geometric inputs. -/
theorem simultaneous_length_budget {E : Type*} [Fintype E]
    (len : E → ℝ) (bridge : E → Prop) [DecidablePred bridge]
    (b : Fin 3 → E → ℝ) (ell : Fin 3 → ℝ)
    (hlen : ∀ e, 0 ≤ len e)
    (hbridge : ∀ e, bridge e → ∀ i, b i e = 0)
    (hedge : ∀ e, ∑ i, (b i e)^2 ≤ 4)
    (henergy : ∀ i, ∑ e, len e*(b i e)^2 = 2*ell i) :
    ∑ i, ell i ≤ 2 * ∑ e, if bridge e then 0 else len e := by
  classical
  have hlocal : ∀ e, len e * ∑ i, (b i e)^2 ≤
      4 * (if bridge e then 0 else len e) := by
    intro e
    by_cases he : bridge e
    · simp [he, hbridge e he]
    · simp only [if_neg he]
      nlinarith [mul_le_mul_of_nonneg_left (hedge e) (hlen e)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hlocal e)
  have he : (∑ e, len e * ∑ i, (b i e)^2) = 2*∑ i, ell i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [henergy]
  rw [he, ← Finset.mul_sum] at hs
  linarith

/-- Normalized global summation introduces no residue-prime exception. -/
theorem global_discriminant_budget {P : Type*} [Fintype P]
    (weight δ : P → ℝ) (ell : Fin 3 → P → ℝ)
    (hw : ∀ p, 0 ≤ weight p) (hlocal : ∀ p, ∑ i, ell i p ≤ 2*δ p) :
    (∑ i, ∑ p, weight p*ell i p) ≤ 2*∑ p, weight p*δ p := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun p _ => mul_le_mul_of_nonneg_left (hlocal p) (hw p))
  simpa only [mul_left_comm, Finset.mul_sum] using h
end ArithCoh.Parshin.CianiSkeletalAudit
