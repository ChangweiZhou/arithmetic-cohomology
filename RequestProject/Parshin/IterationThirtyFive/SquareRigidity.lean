import RequestProject.Parshin.IterationThirtyThree.FamilyAlgebra
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Div
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyFive
open Polynomial
open ArithCoh.Parshin.IterationThirtyThree

private theorem shift_degree (p : ℚ[X]) (a : ℚ) :
    (p-C a).natDegree=p.natDegree := natDegree_sub_C

private theorem positive_nonzero {p : ℚ[X]} (h : 0<p.natDegree) : p≠0 := by
  intro he; simp [he] at h

/-- Actual square-root factors and their two divisibility identities. -/
theorem square_factor_identities {n b U V : ℚ[X]}
    (hp : U^2=factorP n b) (hm : V^2=factorM n b) :
    (V-U)*(V+U)=4*(n-1) ∧
    (V-U)^2-4=(V+U)*((b+1)*(V-U)-(V+U)) ∧
    (V+U)^2-4=(V-U)*((b+1)*(V+U)-(V-U)) := by
  unfold factorP at hp
  unfold factorM at hm
  constructor
  · linear_combination hm-hp
  constructor
  · linear_combination (b+3)*hp+(1-b)*hm
  · linear_combination (b+3)*hp+(1-b)*hm

private theorem factor_square_nonzero {n b c d : ℚ[X]}
    (hn : n-1≠0) (ha : n-b-2≠0)
    (hprod : c*d=4*(n-1))
    (hdiv : c^2-4=d*((b+1)*c-d)) : c^2-4≠0 := by
  have hd : d≠0 := by
    intro he; rw [he,mul_zero] at hprod
    have h4 : (4:ℚ[X])≠0 := by norm_num
    exact hn ((mul_eq_zero.mp hprod.symm).resolve_left h4)
  intro he
  have ht : (b+1)*c-d=0 := by
    apply (mul_eq_zero.mp _).resolve_left hd
    rw [←hdiv,he]
  rw [←sub_eq_zero.mp ht] at hprod
  have hz : 4*(n-b-2)=0 := by
    linear_combination -hprod+(b+1)*he
  exact ha ((mul_eq_zero.mp hz).resolve_left (by norm_num))

/-- Nonzero factors yield degree bounds, without assuming degree cancellation. -/
theorem factor_degree_bounds {n b c d : ℚ[X]}
    (hn : n-1≠0) (ha : n-b-2≠0)
    (hprod : c*d=4*(n-1))
    (hcd : c^2-4=d*((b+1)*c-d))
    (hdc : d^2-4=c*((b+1)*d-c)) :
    d.natDegree≤2*c.natDegree ∧ c.natDegree≤2*d.natDegree := by
  have hc := factor_square_nonzero hn ha hprod hcd
  have hd := factor_square_nonzero hn ha (by simpa [mul_comm] using hprod) hdc
  constructor
  · have h := natDegree_le_of_dvd (show d ∣ c^2-4 from ⟨_,hcd⟩) hc
    simpa only [show (4:ℚ[X])=C (4:ℚ) by simp [C_ofNat], natDegree_sub_C,
      natDegree_pow] using h
  · have h := natDegree_le_of_dvd (show c ∣ d^2-4 from ⟨_,hdc⟩) hd
    simpa only [show (4:ℚ[X])=C (4:ℚ) by simp [C_ofNat], natDegree_sub_C,
      natDegree_pow] using h

/-- Degree data produced directly from the square identities. -/
theorem two_square_degree_data {n b U V : ℚ[X]}
    (hn : 0<n.natDegree) (hb : 0<b.natDegree)
    (hp : U^2=factorP n b) (hm : V^2=factorM n b) :
    2*U.natDegree=n.natDegree+b.natDegree ∧
    (V-U).natDegree+(V+U).natDegree=n.natDegree ∧
    U.natDegree≤max (V-U).natDegree (V+U).natDegree := by
  have hn1d : (n-1).natDegree=n.natDegree := by
    simpa using shift_degree n 1
  have hb1d : (b-1).natDegree=b.natDegree := by
    simpa using shift_degree b 1
  have hn1 := positive_nonzero (by omega : 0<(n-1).natDegree)
  have hb1 := positive_nonzero (by omega : 0<(b-1).natDegree)
  have hpdeg : (factorP n b).natDegree=n.natDegree+b.natDegree := by
    have he : factorP n b=(b-1)*(n-1)+C (1:ℚ) := by unfold factorP; simp;ring
    rw [he,natDegree_add_C,natDegree_mul hb1 hn1,hb1d,hn1d]
    omega
  have hUdeg : 2*U.natDegree=n.natDegree+b.natDegree := by
    rw [←natDegree_pow U 2,hp,hpdeg]
  have hid := square_factor_identities hp hm
  have hprodne : (V-U)*(V+U)≠0 := by
    rw [hid.1]; exact mul_ne_zero (by norm_num) hn1
  have hproddeg : (V-U).natDegree+(V+U).natDegree=n.natDegree := by
    rw [←natDegree_mul (mul_ne_zero_iff.mp hprodne).1 (mul_ne_zero_iff.mp hprodne).2,
      hid.1,show (4:ℚ[X])=C (4:ℚ) by simp [C_ofNat],
      natDegree_C_mul (by norm_num : (4:ℚ)≠0),hn1d]
  have hu : U.natDegree≤max (V-U).natDegree (V+U).natDegree := by
    have he : C (2:ℚ)*U=(V+U)-(V-U) := by simp [C_ofNat];ring
    have h := natDegree_sub_le (V+U) (V-U)
    rw [←he,natDegree_C_mul (by norm_num : (2:ℚ)≠0)] at h
    simpa [max_comm] using h
  exact ⟨hUdeg,hproddeg,hu⟩

/-- The central XXXV theorem: the geometric exclusion is the actual polynomial
nonvanishing A≠0, not a structure carrying the desired degree conclusion. -/
theorem two_square_degree_rigidity {n b U V : ℚ[X]}
    (hn : 0<n.natDegree) (hb : 0<b.natDegree)
    (hp : U^2=factorP n b) (hm : V^2=factorM n b)
    (ha : factorA n b≠0) : 3*b.natDegree≤n.natDegree := by
  have hn1d : (n-1).natDegree=n.natDegree := by
    simpa using shift_degree n 1
  have hb1d : (b-1).natDegree=b.natDegree := by
    simpa using shift_degree b 1
  have hn1 := positive_nonzero (by omega : 0<(n-1).natDegree)
  have hb1 := positive_nonzero (by omega : 0<(b-1).natDegree)
  have hpdeg : (factorP n b).natDegree=n.natDegree+b.natDegree := by
    have he : factorP n b=(b-1)*(n-1)+C (1:ℚ) := by unfold factorP; simp;ring
    rw [he,natDegree_add_C,natDegree_mul hb1 hn1,hb1d,hn1d]
    omega
  have hUdeg : 2*U.natDegree=n.natDegree+b.natDegree := by
    rw [←natDegree_pow U 2,hp,hpdeg]
  have hid := square_factor_identities hp hm
  have hbounds := factor_degree_bounds hn1 (by simpa [factorA] using ha)
    hid.1 hid.2.1 hid.2.2
  have hprodne : (V-U)*(V+U)≠0 := by
    rw [hid.1]; exact mul_ne_zero (by norm_num) hn1
  have hproddeg : (V-U).natDegree+(V+U).natDegree=n.natDegree := by
    rw [←natDegree_mul (mul_ne_zero_iff.mp hprodne).1 (mul_ne_zero_iff.mp hprodne).2,
      hid.1,show (4:ℚ[X])=C (4:ℚ) by simp [C_ofNat],
      natDegree_C_mul (by norm_num : (4:ℚ)≠0),hn1d]
  have hu : U.natDegree≤max (V-U).natDegree (V+U).natDegree := by
    have he : C (2:ℚ)*U=(V+U)-(V-U) := by simp [C_ofNat];ring
    have h := natDegree_sub_le (V+U) (V-U)
    rw [←he,natDegree_C_mul (by norm_num : (2:ℚ)≠0)] at h
    simpa [max_comm] using h
  rcases le_total (V-U).natDegree (V+U).natDegree with h | h
  · rw [max_eq_right h] at hu; omega
  · rw [max_eq_left h] at hu; omega
end ArithCoh.Parshin.IterationThirtyFive
