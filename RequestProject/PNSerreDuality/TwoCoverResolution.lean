module
public import RequestProject.PNCohomology.CechResolution
public import Mathlib.Tactic.FinCases
/-! Explicit identifications of the existing two-member Cech resolution.
This does not rebuild the resolution or assume an orientation comparison. -/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Finset
open ArithCoh.CechRes ArithCoh.SheafCech
namespace ArithCoh.PNSerre
def twoIndexZero : Idx (Fin 2) 1 := ⟨{0}, by simp⟩
def twoIndexOne : Idx (Fin 2) 1 := ⟨{1}, by simp⟩
def twoIndexTop : Idx (Fin 2) 2 := ⟨univ, by simp⟩
@[simp] theorem twoIndex_ne : twoIndexZero ≠ twoIndexOne := by decide
theorem twoIndex_cases (I : Idx (Fin 2) 1) : I = twoIndexZero ∨ I = twoIndexOne := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp I.property
  fin_cases i
  · exact Or.inl (Subtype.ext hi)
  · exact Or.inr (Subtype.ext hi)
theorem twoIndexTop_unique (I : Idx (Fin 2) 2) : I = twoIndexTop := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card I.1 (by simpa using I.property)
variable {X : TopCat.{0}} (O : OpenSys X (Fin 2))
/-- The degree-one object of the accepted Cech resolution is the actual two-open biproduct. -/
def twoCechMiddleIso : K O 1 ≅ fy (O.O {0}) ⊞ fy (O.O {1}) where
  hom := biprod.lift (biproduct.π (summand O 1) twoIndexZero)
    (biproduct.π (summand O 1) twoIndexOne)
  inv := biprod.desc (biproduct.ι (summand O 1) twoIndexZero)
    (biproduct.ι (summand O 1) twoIndexOne)
  hom_inv_id := by
    classical
    refine biproduct.hom_ext' _ _ fun I => ?_
    rcases twoIndex_cases I with rfl | rfl <;>
      simp [biprod.lift_desc, Category.assoc, Preadditive.comp_add, twoIndex_ne, Ne.symm twoIndex_ne]
  inv_hom_id := by
    classical
    apply biprod.hom_ext
    · apply biprod.hom_ext' <;> simp [Category.assoc, twoIndex_ne, Ne.symm twoIndex_ne, summand, twoIndexZero, twoIndexOne]
    · apply biprod.hom_ext' <;> simp [Category.assoc, twoIndex_ne, Ne.symm twoIndex_ne, summand, twoIndexZero, twoIndexOne]
/-- The degree-two object is the free sheaf of the actual full intersection. -/
def twoCechTopIso : fy (O.O univ) ≅ K O 2 where
  hom := biproduct.ι (summand O 2) twoIndexTop
  inv := biproduct.π (summand O 2) twoIndexTop
  hom_inv_id := biproduct.ι_π_self _ _
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun I => ?_
    obtain rfl := twoIndexTop_unique I
    simp
end ArithCoh.PNSerre
