module
public import RequestProject.Parshin.PrymPair
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundary
open PrymPair
abbrev Edge := Finset (Fin 8)
def edges₁ : Finset Edge := {{0,1},{1,2},{1,3},{1,4},{0,5},{0,6},{0,7}}
def edges₂ : Finset Edge := {{2,5},{1,5},{3,5},{4,5},{0,2},{2,6},{2,7}}
def repairLabels : Fin 8 → Fin 8 := ![2,5,1,3,4,0,6,7]
def repairMatrix {R : Type*} [CommRing R] (a : Fin 8 → R) := branchMatrix (a ∘ repairLabels)

theorem supports_disjoint : Disjoint edges₁ edges₂ := by decide
theorem supports_card : edges₁.card=7 ∧ edges₂.card=7 := by decide
theorem repair_label_bijection : Function.Bijective repairLabels := by decide

theorem repair_determinant {R : Type*} [CommRing R] (a : Fin 8 → R) :
    (repairMatrix a).det=(a 5-a 2)*(a 5-a 1)*(a 5-a 3)*(a 5-a 4)*
      (a 2-a 0)*(a 2-a 6)*(a 2-a 7) := by
  rw [repairMatrix,seven_factor_determinant]
  rfl

/-- Exactly one unordered collision is allowed; its depth is unrestricted. -/
def UnitAway {R : Type*} [CommRing R] (a : Fin 8 → R) (K : Edge) : Prop :=
  ∀ i j, i ≠ j → ({i,j} : Edge) ≠ K → IsUnit (a i-a j)

theorem first_unit_off_support {R : Type*} [CommRing R] (a : Fin 8 → R)
    (K : Edge) (h : UnitAway a K) (hk : K ∉ edges₁) : IsUnit (branchMatrix a) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [seven_factor_determinant]
  have hu (i j : Fin 8) (hij : i ≠ j) (he : ({i,j} : Edge) ∈ edges₁) : IsUnit (a i-a j) := by
    apply h i j hij
    intro hh; exact hk (hh ▸ he)
  unfold branchDet
  exact ((((((hu 1 0 (by decide) (by decide)).mul (hu 1 2 (by decide) (by decide))).mul
    (hu 1 3 (by decide) (by decide))).mul (hu 1 4 (by decide) (by decide))).mul
    (hu 0 5 (by decide) (by decide))).mul (hu 0 6 (by decide) (by decide))).mul
    (hu 0 7 (by decide) (by decide))

theorem repair_unit_off_support {R : Type*} [CommRing R] (a : Fin 8 → R)
    (K : Edge) (h : UnitAway a K) (hk : K ∉ edges₂) : IsUnit (repairMatrix a) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [repair_determinant]
  have hu (i j : Fin 8) (hij : i ≠ j) (he : ({i,j} : Edge) ∈ edges₂) : IsUnit (a i-a j) := by
    apply h i j hij
    intro hh; exact hk (hh ▸ he)
  exact ((((((hu 5 2 (by decide) (by decide)).mul (hu 5 1 (by decide) (by decide))).mul
    (hu 5 3 (by decide) (by decide))).mul (hu 5 4 (by decide) (by decide))).mul
    (hu 2 0 (by decide) (by decide))).mul (hu 2 6 (by decide) (by decide))).mul
    (hu 2 7 (by decide) (by decide))

theorem single_collision_alternative {R : Type*} [CommRing R] (a : Fin 8 → R)
    (K : Edge) (h : UnitAway a K) : IsUnit (branchMatrix a) ∨ IsUnit (repairMatrix a) := by
  by_cases hk : K ∈ edges₁
  · right
    apply repair_unit_off_support a K h
    exact fun he => (Finset.disjoint_left.mp supports_disjoint) hk he
  · exact Or.inl (first_unit_off_support a K h hk)

theorem repair_at_original_collision {R : Type*} [CommRing R] (a : Fin 8 → R)
    (h : UnitAway a {1,2}) : IsUnit (repairMatrix a) :=
  repair_unit_off_support a {1,2} h (by decide)
end ArithCoh.Parshin.PrymBoundary
