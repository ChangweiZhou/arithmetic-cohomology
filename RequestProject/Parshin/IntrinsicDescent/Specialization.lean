import RequestProject.Parshin.IntrinsicDescent.Deck.Group
import Mathlib.FieldTheory.Minpoly.Field
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.IntrinsicDescent.Specialization
open Certificate

theorem gaussian_norm_nonzero (z : GQ) (hz : z ≠ 0) : z.re^2+z.im^2 ≠ 0 := by
  intro hh
  have hr : z.re=0 := by nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  have hi : z.im=0 := by nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  exact hz (QuadraticAlgebra.ext hr hi)

theorem gaussian_embedding_injective {K : Type*} [CommRing K] [Nontrivial K]
    (φ : GQ →+* K) : Function.Injective φ := by
  intro x y h
  by_contra hne
  have hz : x-y ≠ 0 := sub_ne_zero.mpr hne
  have hi := inverse_spec (x-y) (gaussian_norm_nonzero (x-y) hz)
  have hh := congrArg φ hi
  rw [map_mul,map_one,map_sub,h,sub_self,zero_mul] at hh
  exact zero_ne_one hh

/-- Genuine minimal-polynomial degree excludes every quadratic relation. -/
theorem no_quadratic_relation {K L : Type*} [Field K] [Field L] [Algebra K L]
    (q : L) (hdeg : 3 ≤ (minpoly K q).natDegree) (a b c : K)
    (h : algebraMap K L a*q^2+algebraMap K L b*q+algebraMap K L c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  let P : Polynomial K := Polynomial.C a*Polynomial.X^2+Polynomial.C b*Polynomial.X+Polynomial.C c
  have hroot : Polynomial.aeval q P=0 := by simpa [P] using h
  have hzero : P=0 := by
    by_contra hn
    have hm := Polynomial.natDegree_le_of_dvd (minpoly.dvd K q hroot) hn
    have hp : P.natDegree ≤ 2 := by dsimp [P]; compute_degree!
    omega
  have h2 := congrArg (fun p : Polynomial K => p.coeff 2) hzero
  have h1 := congrArg (fun p : Polynomial K => p.coeff 1) hzero
  have h0 := congrArg (fun p : Polynomial K => p.coeff 0) hzero
  simpa [P] using And.intro h2 (And.intro h1 h0)

/-- A pole would give a linear relation, hence cannot occur in a degree-twelve
specialization. Degree at least three already suffices. -/
theorem mobius_no_pole {K L : Type*} [Field K] [Field L] [Algebra K L]
    (q : L) (hdeg : 3 ≤ (minpoly K q).natDegree) (a b c d : K)
    (hdet : a*d-b*c ≠ 0) : algebraMap K L c*q+algebraMap K L d ≠ 0 := by
  intro hz
  have hh := no_quadratic_relation q hdeg 0 c d (by simpa using hz)
  exact hdet (by rw [hh.2.1,hh.2.2]; ring)

def mobiusValue {K L : Type*} [Field K] [Field L] [Algebra K L]
    (φ : GQ →+* K) (q : L) (j : Fin 12) : L :=
  (algebraMap K L (φ (Deck.matrix j 0))*q+algebraMap K L (φ (Deck.matrix j 1)))/
    (algebraMap K L (φ (Deck.matrix j 2))*q+algebraMap K L (φ (Deck.matrix j 3)))

/-- All twelve arithmetic conjugate expressions are distinct at EVERY
specialization of minimal-polynomial degree at least three. In particular,
there is no small-pole/equal-image exception hidden in a full-degree row. -/
theorem twelve_distinct {K L : Type*} [Field K] [Field L] [Algebra K L]
    (φ : GQ →+* K) (q : L) (hdeg : 3 ≤ (minpoly K q).natDegree) :
    Function.Injective (mobiusValue φ q) := by
  have hinj := gaussian_embedding_injective φ
  have hdet : ∀ j, φ (Deck.matrix j 0)*φ (Deck.matrix j 3)-φ (Deck.matrix j 1)*φ (Deck.matrix j 2) ≠ 0 := by
    intro j hz
    have hh : φ (Deck.determinant (Deck.matrix j))=φ 0 := by simpa [Deck.determinant] using hz
    exact Deck.matrix_nondegenerate j (hinj hh)
  have hden : ∀ j, algebraMap K L (φ (Deck.matrix j 2))*q+algebraMap K L (φ (Deck.matrix j 3)) ≠ 0 := by
    intro j
    exact mobius_no_pole q hdeg _ _ _ _ (hdet j)
  intro j k heq
  have hcross := (div_eq_div_iff (hden j) (hden k)).mp heq
  have hpoly : algebraMap K L (φ (Deck.cross2 j k))*q^2+
      algebraMap K L (φ (Deck.cross1 j k))*q+algebraMap K L (φ (Deck.cross0 j k))=0 := by
    simp only [Deck.cross2,Deck.cross1,Deck.cross0,map_sub,map_add,map_mul]
    linear_combination hcross
  have hh := no_quadratic_relation q hdeg _ _ _ hpoly
  exact Deck.cross_separation j k (hinj (by simpa using hh.1))
    (hinj (by simpa using hh.2.1)) (hinj (by simpa using hh.2.2))
end ArithCoh.Parshin.IntrinsicDescent.Specialization
