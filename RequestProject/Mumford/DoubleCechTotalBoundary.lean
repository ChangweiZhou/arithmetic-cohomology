module

public import RequestProject.Mumford.DoubleCechAugmented

/-! The genuine signed total boundary in its original finite free-sheaf components. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open ArithCoh.SheafCech

namespace ArithCoh.Mumford.DoubleCechTotalBoundary
open DoubleCechFreeResolution DoubleCechFreeChain DoubleCechAugmented NatBicomplexCoordinates

variable {X : TopCat.{0}} {ι κ : Type}
  [LinearOrder ι] [LinearOrder κ] [Fintype ι] [Fintype κ]
  (O : OpenSys X ι) (V : OpenSys X κ)

abbrev inclusion (n p q : ℕ) (h : p + q = n) : freeTerm O V p q ⟶ freeTotal O V n :=
  biproduct.ι (fun pq : Diagonal n => freeTerm O V pq.val.1 pq.val.2) ⟨(p,q), h⟩

@[reassoc (attr := simp)] theorem inclusion_iso (n p q : ℕ) (h : p + q = n) :
    inclusion O V n p q h ≫ (freeTotalIso O V n).hom =
      (freeBicomplex O V).ιTotal (.down ℕ) p q n h := by
  rw [freeTotalIso, biproduct.ι_desc]

@[reassoc (attr := simp)] theorem native_inclusion_inv (n p q : ℕ) (h : p + q = n) :
    (freeBicomplex O V).ιTotal (.down ℕ) p q n h ≫ (freeTotalIso O V n).inv =
      inclusion O V n p q h := by
  rw [freeTotalIso, HomologicalComplex₂.ι_totalDesc]

theorem free_horizontal_d (p q : ℕ) :
    ((freeBicomplex O V).d (p + 1) p).f q = horizontalBoundary O V p q := by
  simp only [freeBicomplex, ChainComplex.of_d]
  rfl

theorem free_vertical_d (p q : ℕ) :
    ((freeBicomplex O V).X p).d (q + 1) q = verticalBoundary O V p q := by
  simp only [freeBicomplex, ChainComplex.of_x, freeRow, ChainComplex.of_d]

/-- Both genuine face sums occur, with the actual vertical Koszul sign. -/
theorem boundary_mixed (p q n : ℕ) (h : (p + 1) + (q + 1) = n + 1) :
    inclusion O V (n + 1) (p + 1) (q + 1) h ≫ totalBoundary O V n =
      horizontalBoundary O V p (q + 1) ≫ inclusion O V n p (q + 1) (by omega) +
      ((-1 : ℤˣ) ^ (p + 1)) •
        (verticalBoundary O V (p + 1) q ≫ inclusion O V n (p + 1) q (by omega)) := by
  rw [totalBoundary, inclusion_iso_assoc, ← Category.assoc,
    HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show p + 1 = p + 1 from rfl) (q + 1) n
      (by change p + (q + 1) = n; omega),
    HomologicalComplex₂.d₂_eq _ _ (p + 1) (show q + 1 = q + 1 from rfl) n
      (by change (p + 1) + q = n; omega)]
  rw [show ComplexShape.ε₁ (.down ℕ) (.down ℕ) (.down ℕ) (p + 1, q + 1) = (1 : ℤˣ) from rfl,
    show ComplexShape.ε₂ (.down ℕ) (.down ℕ) (.down ℕ) (p + 1, q + 1) =
      (-1 : ℤˣ) ^ (p + 1) from rfl, one_smul,
    free_horizontal_d, free_vertical_d]
  simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc,
    native_inclusion_inv]

/-- The first horizontal component has only its genuine vertical face. -/
theorem boundary_left (q : ℕ) :
    inclusion O V (q + 1) 0 (q + 1) (by omega) ≫ totalBoundary O V q =
      verticalBoundary O V 0 q ≫ inclusion O V q 0 q (by omega) := by
  rw [totalBoundary, inclusion_iso_assoc, ← Category.assoc,
    HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq_zero _ _ 0 (q + 1) q (by change ¬ _ + 1 = 0; omega),
    HomologicalComplex₂.d₂_eq _ _ 0 (show q + 1 = q + 1 from rfl) q (by change 0 + q = q; omega)]
  rw [show ComplexShape.ε₂ (.down ℕ) (.down ℕ) (.down ℕ) (0, q + 1) = (1 : ℤˣ) from rfl,
    one_smul, zero_add, free_vertical_d, Category.assoc, native_inclusion_inv]

/-- The bottom vertical component has only its genuine horizontal face. -/
theorem boundary_bottom (p : ℕ) :
    inclusion O V (p + 1) (p + 1) 0 (by omega) ≫ totalBoundary O V p =
      horizontalBoundary O V p 0 ≫ inclusion O V p p 0 (by omega) := by
  rw [totalBoundary, inclusion_iso_assoc, ← Category.assoc,
    HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (show p + 1 = p + 1 from rfl) 0 p (by change p + 0 = p; omega),
    HomologicalComplex₂.d₂_eq_zero _ _ (p + 1) 0 p (by change ¬ _ + 1 = 0; omega)]
  rw [show ComplexShape.ε₁ (.down ℕ) (.down ℕ) (.down ℕ) (p + 1, 0) = (1 : ℤˣ) from rfl,
    one_smul, add_zero, free_horizontal_d, Category.assoc, native_inclusion_inv]

end ArithCoh.Mumford.DoubleCechTotalBoundary
