module
public import RequestProject.Parshin.PrymUniversal.Minors
public import RequestProject.Parshin.PrymUniversal.Triangles
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymUniversal
open IsDiscreteValuationRing
variable {R : Type*} [CommRing R] {N : ℕ}

/-- The branch discriminant, with each unordered difference squared. -/
def branchDiscriminant (a : Fin N → R) : R :=
  ∏ i, ∏ j, if i < j then (a i-a j)^2 else 1

theorem ordered_edge_sum {S : Type*} [CommSemiring S] (w : Fin N → Fin N → S)
    (hs : ∀ i j, w i j=w j i) :
    (∑ i, ∑ j, if i≠j then w i j else 0)=
      2*(∑ i, ∑ j, if i < j then w i j else 0) := by
  have hp (i j : Fin N) : (if i≠j then w i j else 0)=
      (if i < j then w i j else 0)+(if j < i then w i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h,ne_of_lt h,not_lt.mpr h.le]
    · subst j; simp
    · simp [h,(ne_of_lt h).symm,not_lt.mpr h.le]
  have hswap : (∑ i, ∑ j, if j < i then w i j else 0)=
      ∑ i, ∑ j, if i < j then w i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
  simp_rw [hp,Finset.sum_add_distrib]
  rw [hswap]
  ring

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem difference_order_symm (a b : R) : addVal R (a-b)=addVal R (b-a) := by
  rw [show a-b=-(b-a) by ring,AddValuation.map_neg]

theorem discriminant_order (a : Fin N → R) :
    addVal R (branchDiscriminant a)=∑ i, ∑ j, if i≠j then addVal R (a i-a j) else 0 := by
  rw [ordered_edge_sum _ (fun i j => difference_order_symm _ _)]
  unfold branchDiscriminant
  rw [PrymDesign.valuation_product]
  simp_rw [PrymDesign.valuation_product]
  simp only [apply_ite,addVal_pow,addVal_one,nsmul_eq_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp

theorem triangle_order_le (a : Fin N → R) (n : ℕ) (i j k : Fin N)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    PrymMixed.idealOrder (Envelope.minorIdeal (rawFinMatrix a n)) ≤
      addVal R (a i-a j)+addVal R (a i-a k)+addVal R (a j-a k) := by
  have h := addVal_le_iff_dvd.mpr
    ((Submodule.IsPrincipal.mem_iff_generator_dvd _).mp (triangle_minor_mem a n i j k hij hik hjk))
  rw [addVal_mul,addVal_mul,difference_order_symm (a j) (a i),
    difference_order_symm (a k) (a i),difference_order_symm (a k) (a j)] at h
  exact h

/-- Universal raw discriminant bound with no unit-separated anchors and
no generic-injectivity hypothesis. Infinite orders are included. -/
theorem raw_bound (a : Fin N → R) (n : ℕ) (hN : 3≤N) :
    (N : ℕ∞)*(N-1 : ℕ)*PrymMixed.idealOrder (Envelope.minorIdeal (rawFinMatrix a n)) ≤
      3*addVal R (branchDiscriminant a) := by
  rw [discriminant_order]
  apply triangle_average_bound hN
  intro i j k h
  exact triangle_order_le a n i j k h.1 h.2.1 h.2.2

theorem genus_raw_bound (g : ℕ) (hg : 3≤g) (a : Fin (2*g+2) → R) :
    ((2*g+2 : ℕ) : ℕ∞)*(2*g+1 : ℕ)*
      PrymMixed.idealOrder (Envelope.minorIdeal (rawFinMatrix a (2*g-4))) ≤
        3*addVal R (branchDiscriminant a) := by
  have h := raw_bound a (2*g-4) (by omega)
  simpa [show 2*g+2-1=2*g+1 by omega] using h

end ArithCoh.Parshin.PrymUniversal
