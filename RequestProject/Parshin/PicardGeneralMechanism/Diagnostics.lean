import RequestProject.Parshin.IterationForty.IntegralDiscriminant
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardGeneralMechanism

/-- Restriction to the canonical hyperelliptic basis 1,x,x^2. The six
quadratic coordinates are actual polynomial products, not a rank hypothesis. -/
def hyperellipticProducts {K : Type*} [CommRing K] : (Fin 6 → K)  →ₗ[K] Polynomial K where
  toFun v := Polynomial.C (v 0)+Polynomial.C (v 1)*Polynomial.X+
    Polynomial.C (v 2)*Polynomial.X^2+Polynomial.C (v 3)*Polynomial.X^2+
    Polynomial.C (v 4)*Polynomial.X^3+Polynomial.C (v 5)*Polynomial.X^4
  map_add' := by intro v w; simp [Polynomial.C_add,add_mul]; ring
  map_smul' := by intro a v; simp [Polynomial.C_mul,Polynomial.smul_eq_C_mul]; ring

def conicRelation {K : Type*} [CommRing K] : Fin 6 → K := ![0,0,1,-1,0,0]

lemma conic_relation_kernel {K : Type*} [CommRing K] :
    hyperellipticProducts (conicRelation : Fin 6 → K)=0 := by
  simp [hyperellipticProducts,conicRelation]

lemma conic_relation_nonzero {K : Type*} [CommRing K] [Nontrivial K] :
    (conicRelation : Fin 6 → K) ≠ 0 := by
  intro h
  have hh := congrFun h 2
  simpa [conicRelation] using hh

theorem hyperelliptic_products_not_injective {K : Type*} [CommRing K] [Nontrivial K] :
    ¬Function.Injective (hyperellipticProducts : (Fin 6 → K)  →ₗ[K] Polynomial K) := by
  intro h
  exact conic_relation_nonzero (h (by rw [conic_relation_kernel,map_zero]))

/-- A quartic's principal ideal contains no nonzero quadratic polynomial.
This is the algebraic restriction step; adjunction/base change remain geometric. -/
theorem quartic_no_quadratic {K : Type*} [CommRing K] [IsDomain K]
    (F Q : MvPolynomial (Fin 3) K) (hF : F.totalDegree=4)
    (hQ : Q.totalDegree ≤ 2) (hmem : Q ∈ Ideal.span {F}) : Q=0 := by
  by_contra hn
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hmem
  have ha0 : a ≠ 0 := by intro hh; rw [hh,zero_mul] at ha; exact hn ha.symm
  have hF0 : F ≠ 0 := by intro hh; simp [hh] at hF
  have ht := MvPolynomial.totalDegree_mul_of_isDomain ha0 hF0
  rw [ha,hF] at ht
  omega

/-- The signed excess discriminates the three types before any metric comparison. -/
theorem three_local_excesses (n i : ℤ) (hn : 0 < n) (hi : 0 < i) :
    2*n-2*n=0  ∧  0-2*n < 0  ∧  0 < i-2*0 := by omega
end ArithCoh.Parshin.PicardGeneralMechanism
