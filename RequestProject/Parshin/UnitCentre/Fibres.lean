import RequestProject.Parshin.UnitCentre.Algebra
import Mathlib.LinearAlgebra.Basis.Prod
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.UnitCentre
variable {R : Type*} [CommRing R] [Nontrivial R]
abbrev Fibre (A r c b : R) := PetriTraceDuality.Quartic (coefficients A r c b)
def fibreBasis (A r c b : R) := PetriTraceDuality.basis (coefficients A r c b)
def fibreRoot (A r c b : R) : Fibre A r c b := PetriTraceDuality.root (coefficients A r c b)

theorem fibre_on_curve (A r c b : R) (hr : r^2-r+1=0) :
    family (algebraMap R (Fibre A r c b) A)
      (algebraMap R (Fibre A r c b) c+algebraMap R (Fibre A r c b) r*fibreRoot A r c b)
      (algebraMap R (Fibre A r c b) b) (fibreRoot A r c b)=0 := by
  let φ := algebraMap R (Fibre A r c b)
  have hr' : (φ r)^2-φ r+1=0 := by
    simpa only [map_sub,map_add,map_pow,map_one,map_zero] using congrArg φ hr
  rw [chart_identity (φ A) (φ r) (φ c) (φ b) (fibreRoot A r c b) hr']
  have h := PetriTraceDuality.root_relation (coefficients A r c b)
  simp only [Algebra.smul_def,mul_one] at h
  have hc (i : Fin 4) : coefficients (φ A) (φ r) (φ c) (φ b) i=
      φ (coefficients A r c b i) := by
    fin_cases i <;> simp [coefficients,map_ofNat]
  simp only [hc]
  exact mul_eq_zero_of_right _ h

abbrev Packet (A r : R) := (Fibre A r 1 0 × Fibre A r 1 1) × Fibre A r 1 r

def packetBasis (A r : R) : Module.Basis ((Fin 4⊕Fin 4)⊕Fin 4) R (Packet A r) :=
  ((fibreBasis A r 1 0).prod (fibreBasis A r 1 1)).prod (fibreBasis A r 1 r)
theorem packet_finite (A r : R) : Module.Finite R (Packet A r) :=
  Module.Finite.of_basis (packetBasis A r)
theorem packet_finrank [StrongRankCondition R] (A r : R) :
    Module.finrank R (Packet A r)=12 := by
  rw [Module.finrank_eq_card_basis (packetBasis A r)]; decide
end ArithCoh.Parshin.UnitCentre
