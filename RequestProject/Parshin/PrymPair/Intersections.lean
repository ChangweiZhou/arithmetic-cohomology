module
public import RequestProject.Parshin.PrymPair.Polynomials
set_option autoImplicit false
@[expose] public section
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.PrymPair
variable {K : Type*} [Field K]

/-- For two 2+6 labels sharing one branch, the common products are exactly
multiples of the cubic lcm, with a linear residual polynomial. -/
theorem shared_intersection {a b c : K} (hbc : b ≠ c) {p p' : K[X]}
    (hpdeg : p.natDegree ≤ 2) (h : q a b*p=q a c*p') :
    ∃ s : K[X], s.natDegree ≤ 1 ∧ p=(X-C c)*s ∧ p'=(X-C b)*s := by
  have hh : (X-C b)*p=(X-C c)*p' := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero a)
    simpa only [q,mul_assoc] using h
  have he := congrArg (eval c) hh
  simp only [eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul] at he
  have hp : p.eval c=0 := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hbc.symm)
  obtain ⟨s,hs⟩ := (dvd_iff_isRoot).mpr hp
  have hsdeg : s.natDegree ≤ 1 := by
    by_cases hz : s=0
    · simp [hz]
    · rw [hs,(monic_X_sub_C c).natDegree_mul' hz,natDegree_X_sub_C] at hpdeg
      omega
  have he' : p'=(X-C b)*s := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero c)
    rw [← hh,hs]; ring
  exact ⟨s,hsdeg,hs,he'⟩

/-- Disjoint 2+6 labels have coprime quadratic factors. Their common
products are scalar multiples of the degree-four product. -/
theorem disjoint_intersection {a b c d : K} (hcop : IsCoprime (q a b) (q c d))
    {p p' : K[X]} (hpdeg : p.natDegree ≤ 2) (h : q a b*p=q c d*p') :
    ∃ k : K, p=q c d*C k ∧ p'=q a b*C k := by
  have hd : q c d ∣ q a b*p := by rw [h]; exact dvd_mul_right _ _
  obtain ⟨s,hs⟩ := hcop.symm.dvd_of_dvd_mul_left hd
  have hsdeg : s.natDegree ≤ 0 := by
    by_cases hz : s=0
    · simp [hz]
    · rw [hs,(q_monic c d).natDegree_mul' hz,q_degree] at hpdeg
      omega
  have hsC := eq_C_of_natDegree_le_zero hsdeg
  refine ⟨s.coeff 0,by rw [hs,hsC]; simp,?_⟩
  apply mul_left_cancel₀ (q_monic c d).ne_zero
  rw [← h,hs,hsC]; simp; ring

theorem disjoint_coprime {a b c d : K} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : IsCoprime (q a b) (q c d) := by
  have h (x y : K) (hxy : x ≠ y) := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit
  exact ((h a c hac).mul_right (h a d had)).mul_left ((h b c hbc).mul_right (h b d hbd))

/-- The intersection calculations yield dimensions 2 and 1, hence joint
ranks 4 and 5, after identifying the residual degree spaces. -/
theorem intersection_rank_arithmetic {r i : ℕ} (h : r+i=3+3) :
    (i=2 → r=4) ∧ (i=1 → r=5) := by omega
end ArithCoh.Parshin.PrymPair
