import RequestProject.Parshin.PetriTraceDuality.QuarticAlgebra
import RequestProject.Parshin.Petri_branch_2.ThickFibre
import Mathlib.LinearAlgebra.Basis.Prod

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriTraceDuality
variable {R : Type*} [CommRing R] [Nontrivial R]

def projectionCoefficients (a b : R) (l : Rˣ) : Fin 4 → R :=
  ![((2*a+1)*b^4+a)*(↑(l⁻¹):R),-2*(a+1)*b^2*(↑(l⁻¹):R),
    (a+1)*(↑(l⁻¹):R),0]
abbrev Fibre (a b : R) (l : Rˣ) := Quartic (projectionCoefficients a b l)
def fibreBasis (a b : R) (l : Rˣ) := basis (projectionCoefficients a b l)
def fibreRoot (a b : R) (l : Rˣ) : Fibre a b l := root (projectionCoefficients a b l)
lemma fibreBasis_apply (a b : R) (l : Rˣ) (i : Fin 4) :
    fibreBasis a b l i=fibreRoot a b l^i.val := basis_apply _ i

theorem projection_centre (a : R) : Petri_branch_2.quarticFamily a 1 0 0=a := by
  unfold Petri_branch_2.quarticFamily; ring

/-- The leading unit is a, so no exclusion of 2a+1 is necessary. -/
theorem fibre_on_original_curve (a b : R) (l : Rˣ) (hl : (↑l:R)=a) :
    Petri_branch_2.quarticFamily (algebraMap R (Fibre a b l) a)
      (fibreRoot a b l) (algebraMap R (Fibre a b l) b) 1=0 := by
  let φ : R →+* Fibre a b l := algebraMap R (Fibre a b l)
  let x := fibreRoot a b l
  have h := root_relation (projectionCoefficients a b l)
  change x^4+(0:R) • x^3+((a+1)*(↑(l⁻¹):R)) • x^2+
    (-2*(a+1)*b^2*(↑(l⁻¹):R)) • x+
    (((2*a+1)*b^4+a)*(↑(l⁻¹):R)) • (1:Fibre a b l)=0 at h
  simp only [zero_smul,add_zero,Algebra.smul_def,mul_one,map_zero,zero_mul] at h
  change x^4+φ ((a+1)*(↑(l⁻¹):R))*x^2+
    φ (-2*(a+1)*b^2*(↑(l⁻¹):R))*x+φ (((2*a+1)*b^4+a)*(↑(l⁻¹):R))=0 at h
  simp only [map_add,map_mul,map_neg,map_ofNat,map_pow,map_one] at h
  have hi : φ a*φ (↑(l⁻¹):R)=1 := by
    calc
      φ a*φ (↑(l⁻¹):R)=φ (↑l:R)*φ (↑(l⁻¹):R) := by rw [congrArg φ hl]
      _ = 1 := by rw [←map_mul,Units.mul_inv,map_one]
  change (φ a+1)*(x*1-(φ b)^2)^2+φ a*(x^4+(φ b)^4+1^4)=0
  linear_combination φ a*h - ((φ a+1)*x^2-2*(φ a+1)*(φ b)^2*x+
    (2*φ a+1)*(φ b)^4+φ a)*hi

abbrev ThreeFibre (a : R) (l : Rˣ) := (Fibre a 0 l × Fibre a 1 l) × Fibre a 2 l

def packetBasis (a : R) (l : Rˣ) :
    Module.Basis ((Fin 4 ⊕ Fin 4) ⊕ Fin 4) R (ThreeFibre a l) :=
  ((fibreBasis a 0 l).prod (fibreBasis a 1 l)).prod (fibreBasis a 2 l)
theorem packet_finite (a : R) (l : Rˣ) : Module.Finite R (ThreeFibre a l) :=
  Module.Finite.of_basis (packetBasis a l)
theorem packet_finrank [StrongRankCondition R] (a : R) (l : Rˣ) :
    Module.finrank R (ThreeFibre a l)=12 := by
  rw [Module.finrank_eq_card_basis (packetBasis a l)]; decide

end ArithCoh.Parshin.PetriTraceDuality
