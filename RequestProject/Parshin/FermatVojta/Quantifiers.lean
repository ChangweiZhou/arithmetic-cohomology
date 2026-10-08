import RequestProject.Parshin.FermatVojta.Descent
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.FermatVojta

/-- A single fixed Fermat exponent suffices for each requested abc error.
Its constant may depend on that exponent; no uniformity across exponents
is required by this quantifier order. This is a numerical choice only. -/
theorem choose_cover_parameters {eta : ℝ} (heta : 0 < eta) :
    ∃ n : ℕ, ∃ epsilon : ℝ, 4 ≤ n ∧ 0 < epsilon ∧
      0 < 1-3/(n:ℝ)-epsilon ∧
      1/(1-3/(n:ℝ)-epsilon) ≤ 1+eta := by
  have he : 0 < 1+eta := by linarith
  let epsilon : ℝ := eta/(2*(1+eta))
  have hp : 0 < epsilon := div_pos heta (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (6*(1+eta)/eta) 4)
  have hn4 : (4:ℝ)<(n:ℝ) := (le_max_right _ _).trans_lt hn
  have hnp : 0 < (n:ℝ) := by linarith
  have hprod : 6*(1+eta)<(n:ℝ)*eta :=
    (div_lt_iff₀ heta).mp ((le_max_left _ _).trans_lt hn)
  have hs : 3/(n:ℝ)<epsilon := by
    unfold epsilon
    apply (div_lt_div_iff₀ hnp (by positivity : 0 < 2*(1+eta))).mpr
    nlinarith
  have hep : epsilon*(1+eta)=eta/2 := by
    unfold epsilon
    field_simp
  have hm := mul_lt_mul_of_pos_right hs he
  rw [hep] at hm
  have hcprod : 1 < (1-3/(n:ℝ)-epsilon)*(1+eta) := by nlinarith
  have hc : 0 < 1-3/(n:ℝ)-epsilon := by nlinarith
  refine ⟨n,epsilon,by exact_mod_cast (show (4:ℝ) ≤ (n:ℝ) by linarith),hp,hc,?_⟩
  apply (div_le_iff₀ hc).mpr
  nlinarith

/-- The same choice can use only the exponent tower over F_4. -/
theorem choose_quartic_tower_parameters {eta : ℝ} (heta : 0 < eta) :
    ∃ m : ℕ, ∃ epsilon : ℝ, 1 ≤ m ∧ 0 < epsilon ∧
      0 < 1-3/((4*m:ℕ):ℝ)-epsilon ∧
      1/(1-3/((4*m:ℕ):ℝ)-epsilon) ≤ 1+eta := by
  obtain ⟨m,epsilon,hm,he,hc,hchoice⟩ := choose_cover_parameters heta
  have hmp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsmall : 3/((4*m:ℕ):ℝ) ≤ 3/(m:ℝ) := by
    push_cast
    apply div_le_div_of_nonneg_left (by norm_num) hmp
    nlinarith
  have hnew : 0 < 1-3/((4*m:ℕ):ℝ)-epsilon := by linarith
  refine ⟨m,epsilon,by omega,he,hnew,?_⟩
  have ht : 1/(1-3/((4*m:ℕ):ℝ)-epsilon) ≤ 1/(1-3/(m:ℝ)-epsilon) :=
    div_le_div_of_nonneg_left (by norm_num) hc (by linarith)
  exact ht.trans hchoice

/-- A fixed quartic has a fixed coefficient; arbitrarily small abc loss
requires the higher members, together with their own Vojta input. -/
theorem quartic_coefficient (epsilon : ℝ) :
    1-3/(4:ℝ)-epsilon=(1/4:ℝ)-epsilon := by ring

/-- Finitely many exceptional base parameters can be absorbed in the
constant after a fixed cover is chosen. No pointwise uniform constants are
assumed at exceptional points. -/
theorem finite_exception_absorption {X : Type*} [DecidableEq X]
    (exceptional : Finset X) (H N : X → ℝ) (c C : ℝ)
    (hgood : ∀ x, x ∉ exceptional → c*H x ≤ N x+C) :
    ∃ Ctotal : ℝ, ∀ x, c*H x ≤ N x+Ctotal := by
  let B := ∑ x ∈ exceptional, |c*H x-N x|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨max C 0+B,?_⟩
  intro x
  by_cases hx : x ∈ exceptional
  · have hh : |c*H x-N x| ≤ B := by
      change |c*H x-N x| ≤ ∑ y ∈ exceptional, |c*H y-N y|
      exact Finset.single_le_sum (f := fun y : X => |c*H y-N y|)
        (fun _ _ => abs_nonneg _) hx
    have ha := le_abs_self (c*H x-N x)
    have hm : 0 ≤ max C 0 := le_max_right _ _
    linarith
  · have hh := hgood x hx
    have hm : C ≤ max C 0 := le_max_left _ _
    linarith
end ArithCoh.Parshin.FermatVojta
