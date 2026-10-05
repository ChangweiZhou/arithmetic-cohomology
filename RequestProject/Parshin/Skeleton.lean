module
public import RequestProject.Parshin.Multipoint

/-! # The graph argument in the finite-cover circle bound

Compatible skeleta, integral expansion factors, and their degree and length
rules are standard nonarchimedean inputs. This file proves the graph cut and
length inequalities used after those inputs. In particular it does not assume
the finite-cover circle bound as a hypothesis.
-/
set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin

section Flow
variable {V E : Type*} [Fintype E] [DecidableEq V]

def divergence (src dst : E → V) (flow : E → ℝ) (v : V) : ℝ :=
  ∑ e, ((if src e = v then flow e else 0)-(if dst e = v then flow e else 0))

def cutFlux (src dst : E → V) (flow : E → ℝ) (S : Finset V) : ℝ :=
  ∑ e, ((if src e ∈ S then flow e else 0)-(if dst e ∈ S then flow e else 0))

/-- Sum divergence on one side: all internal edges cancel. -/
theorem sum_divergence_eq_cut (src dst : E → V) (flow : E → ℝ) (S : Finset V) :
    (∑ v ∈ S, divergence src dst flow v) = cutFlux src dst flow S := by
  classical
  unfold divergence cutFlux
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_sub_distrib]
  simp [eq_comm]

theorem zero_divergence_cut (src dst : E → V) (flow : E → ℝ) (S : Finset V)
    (hdiv : ∀ v, divergence src dst flow v = 0) : cutFlux src dst flow S = 0 := by
  rw [← sum_divergence_eq_cut]
  simp [hdiv]

/-- A cut with exactly one crossing edge forces its flow to vanish. This is
precisely the bridge step, stated with a concrete witnessing cut. -/
theorem bridge_flow_zero (src dst : E → V) (flow : E → ℝ) (S : Finset V) (b : E)
    (hdiv : ∀ v, divergence src dst flow v = 0)
    (hsrc : src b ∈ S) (hdst : dst b ∉ S)
    (hcross : ∀ e, e ≠ b → (src e ∈ S ↔ dst e ∈ S)) : flow b = 0 := by
  classical
  have hc := zero_divergence_cut src dst flow S hdiv
  have heq : cutFlux src dst flow S = flow b := by
    unfold cutFlux
    rw [Finset.sum_eq_single b]
    · simp [hsrc, hdst]
    · intro e he heb
      by_cases hs : src e ∈ S
      · have hd := (hcross e heb).mp hs
        simp [hs, hd]
      · have hd : dst e ∉ S := fun hd => hs ((hcross e heb).mpr hd)
        simp [hs, hd]
    · simp
  rw [heq] at hc
  exact hc
end Flow

/-- One target edge, with positive expansion factors adding to the degree. -/
theorem inverse_slope_length {ι : Type*} [Fintype ι] [Nonempty ι]
    (m : ι → ℝ) {N ℓ : ℝ} (hm : ∀ i, 0 < m i)
    (hdegree : (∑ i, m i) = N) (hℓ : 0 ≤ ℓ) :
    ℓ/N ≤ ∑ i, ℓ/m i := by
  classical
  let i : ι := Classical.choice inferInstance
  have hmN : m i ≤ N := by
    rw [← hdegree]
    exact Finset.single_le_sum (fun j _ => le_of_lt (hm j)) (Finset.mem_univ i)
  calc
    ℓ/N ≤ ℓ/m i := div_le_div_of_nonneg_left hℓ (hm i) hmN
    _ ≤ ∑ j, ℓ/m j := Finset.single_le_sum
      (fun j _ => div_nonneg hℓ (le_of_lt (hm j))) (Finset.mem_univ i)

/-- Sum over the Tate circle. `lengthRule` is the standard expansion-factor
rule; `stableCore` identifies surviving cycle-edge lengths with a sublength
of the stable skeleton. The length bound is then proved by summation. -/
theorem finite_cover_circle {E : Type*} [Fintype E] {J : E → Type*}
    [∀ e, Fintype (J e)] [∀ e, Nonempty (J e)]
    (m lengths : (e : E) → J e → ℝ) (ell : E → ℝ) {N δ : ℝ}
    (hm : ∀ e j, 0 < m e j) (hdegree : ∀ e, (∑ j, m e j) = N)
    (hℓ : ∀ e, 0 ≤ ell e) (lengthRule : ∀ e j, lengths e j = ell e / m e j)
    (stableCore : (∑ e, ∑ j, lengths e j) ≤ δ) : (∑ e, ell e)/N ≤ δ := by
  have hlocal : ∀ e, ell e / N ≤ ∑ j, lengths e j := by
    intro e
    simp_rw [lengthRule]
    exact inverse_slope_length (m e) (hm e) (hdegree e) (hℓ e)
  calc
    (∑ e, ell e)/N = ∑ e, ell e/N := by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ∑ e, ∑ j, lengths e j := Finset.sum_le_sum (fun e _ => hlocal e)
    _ ≤ δ := stableCore

/-- Degree two and Tate's j length: odd-prime and prime-two consequences. -/
theorem odd_local_discriminant {m δ : ℝ} (hm : 0 ≤ m)
    (hcircle : max 0 (2*m)/2 ≤ δ) : m ≤ δ := by
  rw [max_eq_right (by linarith)] at hcircle
  linarith

theorem two_local_discriminant {m δ : ℝ}
    (hcircle : max 0 (2*m-8)/2 ≤ δ) : max (m-4) 0 ≤ δ := by
  have h0 : 0 ≤ max 0 (2*m-8) := le_max_left _ _
  have h1 : 2*m-8 ≤ max 0 (2*m-8) := le_max_right _ _
  exact max_le (by linarith) (by linarith)
end ArithCoh.Parshin
