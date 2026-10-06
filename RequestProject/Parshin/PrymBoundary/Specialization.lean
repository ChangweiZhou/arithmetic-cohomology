module
public import RequestProject.Parshin.PrymBoundary.Fixed
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundary
open PrymPair
variable {R : Type*} [CommRing R]

theorem units_away_base_change {S : Type*} [CommRing S] (f : R →+* S)
    (a : Fin 8 → R) (K : Edge) (h : UnitAway a K) : UnitAway (f ∘ a) K := by
  intro i j hi hk
  simpa only [map_sub,Function.comp_apply] using (h i j hi hk).map f

theorem branch_matrix_base_change {S : Type*} [CommRing S] (f : R →+* S)
    (a : Fin 8 → R) : f.mapMatrix (branchMatrix a)=branchMatrix (f ∘ a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RingHom.mapMatrix,branchMatrix,jointMatrix,quartic,rootsCubic,Matrix.map_apply]

/-- The closed-fiber rank theorem specializes the actual integral matrix
through the residue homomorphism; it is not a numerical sample. -/
theorem residue_rank_five [IsLocalRing R] (a : Fin 8 → R)
    (h : UnitAway a {1,2}) (ht : ¬IsUnit (a 1-a 2)) :
    ((IsLocalRing.residue R).mapMatrix (branchMatrix a)).rank=5 := by
  have hz : IsLocalRing.residue R (a 1-a 2)=0 := by
    by_contra hn
    exact ht ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hn)
  have he : IsLocalRing.residue R (a 1)=IsLocalRing.residue R (a 2) := by
    apply sub_eq_zero.mp
    rwa [←map_sub]
  rw [branch_matrix_base_change]
  exact closed_rank_five _ (units_away_base_change _ a {1,2} h) he
end ArithCoh.Parshin.PrymBoundary
