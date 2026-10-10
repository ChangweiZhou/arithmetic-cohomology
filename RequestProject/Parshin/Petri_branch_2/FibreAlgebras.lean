import RequestProject.Parshin.FermatTameNormalization.KummerAlgebra
import Mathlib.LinearAlgebra.Basis.Prod

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.Petri_branch_2
open Polynomial
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Affine equation of the quartic projection fibre. -/
def affineFibre (a b y : R) : R :=
  (2*a+1)*y^4-2*(a+1)*b*y^2+(a+1)*b^2+a*(b^4+1)

def fibreConstant (a b : R) : R := (a+1)*b^2+a*(b^4+1)

/-- A chosen unit records precisely the leading coefficient hypothesis. -/
def fibrePolynomial (a b : R) (l : Rˣ) : R[X] :=
  X^4+C (-2*(a+1)*b*(↑(l⁻¹):R))*X^2+C (fibreConstant a b*(↑(l⁻¹):R))

lemma fibrePolynomial_monic (a b : R) (l : Rˣ) : (fibrePolynomial a b l).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 4
  · unfold fibrePolynomial; compute_degree!
  · simp only [fibrePolynomial,coeff_add,coeff_C_mul_X_pow,coeff_X_pow,coeff_C]; norm_num

lemma fibrePolynomial_degree (a b : R) (l : Rˣ) : (fibrePolynomial a b l).natDegree=4 := by
  apply le_antisymm
  · unfold fibrePolynomial; compute_degree!
  · apply le_natDegree_of_ne_zero
    simp only [fibrePolynomial,coeff_add,coeff_C_mul_X_pow,coeff_X_pow,coeff_C]; norm_num

abbrev Fibre (a b : R) (l : Rˣ) := AdjoinRoot (fibrePolynomial a b l)

def fibreBasis (a b : R) (l : Rˣ) : Module.Basis (Fin 4) R (Fibre a b l) :=
  (AdjoinRoot.powerBasis' (fibrePolynomial_monic a b l)).basis.reindex
    (finCongr (fibrePolynomial_degree a b l))

lemma fibreBasis_apply (a b : R) (l : Rˣ) (i : Fin 4) :
    fibreBasis a b l i=AdjoinRoot.root (fibrePolynomial a b l)^i.val := by
  simp only [fibreBasis, Module.Basis.reindex_apply]
  rw [(AdjoinRoot.powerBasis' (fibrePolynomial_monic a b l)).basis_eq_pow]
  rfl

theorem fibre_finite (a b : R) (l : Rˣ) : Module.Finite R (Fibre a b l) :=
  Module.Finite.of_basis (fibreBasis a b l)

theorem fibre_finrank [StrongRankCondition R] (a b : R) (l : Rˣ) :
    Module.finrank R (Fibre a b l)=4 := by
  rw [Module.finrank_eq_card_basis (fibreBasis a b l)]
  decide

/-- Evaluation in the actual quotient, not a tuple of split points. -/
theorem root_on_original_fibre (a b : R) (l : Rˣ) (hl : (↑l:R)=2*a+1) :
    affineFibre (algebraMap R (Fibre a b l) a)
      (algebraMap R (Fibre a b l) b) (AdjoinRoot.root (fibrePolynomial a b l))=0 := by
  let φ : R →+* Fibre a b l := algebraMap R (Fibre a b l)
  let y : Fibre a b l := AdjoinRoot.root (fibrePolynomial a b l)
  have h := AdjoinRoot.eval₂_root (fibrePolynomial a b l)
  change (fibrePolynomial a b l).eval₂ φ y=0 at h
  simp only [fibrePolynomial,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C] at h
  change y^4 + φ (-2*(a+1)*b*(↑(l⁻¹):R))*y^2 +
    φ (fibreConstant a b*(↑(l⁻¹):R))=0 at h
  simp only [fibreConstant,map_add,map_mul,map_neg,map_ofNat,map_pow,map_one] at h
  have hi : φ (↑l:R)*φ (↑(l⁻¹):R)=1 := by
    rw [←map_mul,Units.mul_inv,map_one]
  rw [hl] at hi
  simp only [map_add,map_mul,map_ofNat,map_one] at hi
  change (2*φ a+1)*y^4-2*(φ a+1)*φ b*y^2+(φ a+1)*(φ b)^2+
    φ a*((φ b)^4+1)=0
  linear_combination (2*φ a+1)*h +
    (2*(φ a+1)*φ b*y^2-((φ a+1)*(φ b)^2+φ a*((φ b)^4+1)))*hi

abbrev ThreeFibre (a : R) (l : Rˣ) := (Fibre a 0 l × Fibre a 2 l) × Fibre a 3 l

def threeFibreBasis (a : R) (l : Rˣ) :
    Module.Basis ((Fin 4 ⊕ Fin 4) ⊕ Fin 4) R (ThreeFibre a l) :=
  ((fibreBasis a 0 l).prod (fibreBasis a 2 l)).prod (fibreBasis a 3 l)

theorem threeFibre_finrank [StrongRankCondition R] (a : R) (l : Rˣ) :
    Module.finrank R (ThreeFibre a l)=12 := by
  rw [Module.finrank_eq_card_basis (threeFibreBasis a l)]
  decide

end ArithCoh.Parshin.Petri_branch_2
