import RequestProject.Parshin.IterationThirtyFive.EqualityClassification
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyFive
open Polynomial
open ArithCoh.Parshin.IterationThirtyThree

/-- Deletes only the two prescribed square multiplicities. It is not a radical,
conductor or stable-boundary producer. -/
def proxyPolynomial (n b U V : ℚ[X]) : ℚ[X] :=
  2^28*(factorA n b)^2*(factorC n b)^2*factorH n*U^4*V^4

private theorem positive_ne {p : ℚ[X]} (h : 0<p.natDegree) : p≠0 := by
  intro he;simp [he] at h

/-- Degrees of actual Ciani factors, from dominance of n over b. -/
theorem ciani_factor_degrees {n b : ℚ[X]} (hn : 0<n.natDegree)
    (hb : 0<b.natDegree) (hd : b.natDegree<n.natDegree) :
    (factorA n b).natDegree=n.natDegree ∧
    (factorC n b).natDegree=n.natDegree ∧
    (factorH n).natDegree=n.natDegree ∧
    (factorP n b).natDegree=n.natDegree+b.natDegree ∧
    (factorM n b).natDegree=n.natDegree+b.natDegree := by
  have hnd : (n-1).natDegree=n.natDegree := by
    rw [show (1:ℚ[X])=C (1:ℚ) by simp,natDegree_sub_C]
  have hbd : (b-1).natDegree=b.natDegree := by
    rw [show (1:ℚ[X])=C (1:ℚ) by simp,natDegree_sub_C]
  have hb3d : (b+3).natDegree=b.natDegree := by
    rw [show (3:ℚ[X])=C (3:ℚ) by simp [C_ofNat],natDegree_add_C]
  have hn0 := positive_ne (by omega : 0<(n-1).natDegree)
  have hb0 := positive_ne (by omega : 0<(b-1).natDegree)
  have hb3 := positive_ne (by omega : 0<(b+3).natDegree)
  have hab := natDegree_sub_eq_left_of_natDegree_lt hd
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold factorA
    rw [show (2:ℚ[X])=C (2:ℚ) by simp [C_ofNat],natDegree_sub_C,hab]
  · unfold factorC
    rw [show (2:ℚ[X])=C (2:ℚ) by simp [C_ofNat],natDegree_add_C,hab]
  · simpa [factorH] using hnd
  · have he : factorP n b=(b-1)*(n-1)+C (1:ℚ) := by unfold factorP;simp;ring
    rw [he,natDegree_add_C,natDegree_mul hb0 hn0,hbd,hnd];omega
  · have he : factorM n b=(b+3)*(n-1)+C (1:ℚ) := by unfold factorM;simp;ring
    rw [he,natDegree_add_C,natDegree_mul hb3 hn0,hb3d,hnd];omega

/-- Exact degrees of the candidate discriminant product and the restricted
square-deletion proxy, not of a geometrically identified resultant. -/
theorem actual_product_degrees {n b U V : ℚ[X]}
    (hn : 0<n.natDegree) (hb : 0<b.natDegree)
    (hp : U^2=factorP n b) (hm : V^2=factorM n b)
    (ha : factorA n b≠0) :
    (discriminantCandidate n b).natDegree=13*n.natDegree+8*b.natDegree ∧
    (proxyPolynomial n b U V).natDegree=9*n.natDegree+4*b.natDegree := by
  have hr := two_square_degree_rigidity hn hb hp hm ha
  have hf := ciani_factor_degrees hn hb (by omega)
  have hA := positive_ne (by rw [hf.1];exact hn)
  have hC := positive_ne (by rw [hf.2.1];exact hn)
  have hH := positive_ne (by rw [hf.2.2.1];exact hn)
  have hP := positive_ne (by rw [hf.2.2.2.1];omega)
  have hM := positive_ne (by rw [hf.2.2.2.2];omega)
  have hU : U≠0 := by intro he;rw [he,zero_pow (by decide)] at hp;exact hP hp.symm
  have hV : V≠0 := by intro he;rw [he,zero_pow (by decide)] at hm;exact hM hm.symm
  have hud : 2*U.natDegree=n.natDegree+b.natDegree := by
    rw [←natDegree_pow U 2,hp,hf.2.2.2.1]
  have hvd : 2*V.natDegree=n.natDegree+b.natDegree := by
    rw [←natDegree_pow V 2,hm,hf.2.2.2.2]
  have hconst : (2^28:ℚ[X])≠0 := by norm_num
  have hconstdeg : (2^28:ℚ[X]).natDegree=0 := by
    rw [show (2^28:ℚ[X])=C (2^28:ℚ) by simp [C_ofNat,map_pow],natDegree_C]
  constructor
  · unfold discriminantCandidate
    simp only [natDegree_mul,ne_eq,mul_eq_zero,pow_eq_zero_iff (by decide : (2:ℕ)≠0),
      pow_eq_zero_iff (by decide : (4:ℕ)≠0),hA,hC,hH,hP,hM,hconst,
      or_self,not_false_eq_true,natDegree_pow,hconstdeg]
    rw [hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2]
    omega
  · unfold proxyPolynomial
    simp only [natDegree_mul,ne_eq,mul_eq_zero,pow_eq_zero_iff (by decide : (2:ℕ)≠0),
      pow_eq_zero_iff (by decide : (4:ℕ)≠0),hA,hC,hH,hU,hV,hconst,
      or_self,not_false_eq_true,natDegree_pow,hconstdeg]
    rw [hf.1,hf.2.1,hf.2.2.1]
    omega

/-- The sharp bound is a statement about the two specified polynomial products. -/
theorem proxy_ratio_bound {d e : ℝ} (hd : 0<d) (he : 0<e) (hr : 3*e≤d) :
    (31:ℝ)/47≤(9*d+4*e)/(13*d+8*e) ∧
    ((9*d+4*e)/(13*d+8*e)=31/47 ↔ d=3*e) := by
  have hp : 0<13*d+8*e := by positivity
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith
  · rw [div_eq_iff hp.ne']
    constructor <;>intro h <;>nlinarith
/-- The ratio bound applies to the actual imported factor-product expressions. -/
theorem polynomial_proxy_lower_bound {n b U V : ℚ[X]}
    (hn : 0<n.natDegree) (hb : 0<b.natDegree)
    (hp : U^2=factorP n b) (hm : V^2=factorM n b)
    (ha : factorA n b≠0) :
    (31:ℝ)/47≤(proxyPolynomial n b U V).natDegree /
      (discriminantCandidate n b).natDegree := by
  have hd := actual_product_degrees hn hb hp hm ha
  have hr := two_square_degree_rigidity hn hb hp hm ha
  have hn' : 0<(n.natDegree:ℝ) := by exact_mod_cast hn
  have hb' : 0<(b.natDegree:ℝ) := by exact_mod_cast hb
  have hr' : 3*(b.natDegree:ℝ)≤n.natDegree := by exact_mod_cast hr
  rw [hd.1,hd.2]
  push_cast
  exact (proxy_ratio_bound hn' hb' hr').1
end ArithCoh.Parshin.IterationThirtyFive
