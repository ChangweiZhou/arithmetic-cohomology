module

public import RequestProject.Mumford.DoubleCechTotalBoundary
public import RequestProject.Mumford.NatBicomplexDifferentialCoordinates

/-! Actual free-sheaf coefficients commute with the genuine signed total differential. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open ArithCoh.SheafCech

namespace ArithCoh.Mumford.DoubleCechFreeDifferential

open DoubleCechFreeResolution DoubleCechTotalBoundary DoubleCechAugmented
open NatBicomplexCoordinates NatBicomplexDifferentialCoordinates

theorem addEquiv_units_smul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (r : ℤˣ) (x : A) : e (r • x) = r • e x := by
  simp only [Units.smul_def, map_zsmul]

variable {X : TopCat.{0}} {ι κ : Type}
  [LinearOrder ι] [LinearOrder κ] [Fintype ι] [Fintype κ]
  (O : OpenSys X ι) (V : OpenSys X κ) (F : CechRes.Sh X)
  {R : Type} [CommRing R]
  (K : HomologicalComplex₂ (ModuleCat.{0} R) (.up ℕ) (.up ℕ))
  (e : ∀ p q, (freeTerm O V p q ⟶ F) ≃+ (K.X p).X q)

/-- The genuine finite coefficient identification with the chosen original total. -/
def coefficientTotal (n : ℕ) : (freeTotal O V n ⟶ F) ≃+ (K.total (.up ℕ)).X n :=
  (freeTotalComponents O V F n).trans
    ((AddEquiv.piCongrRight fun pq : Diagonal n => e pq.val.1 pq.val.2).trans
      (totalCoordinates K n).toAddEquiv.symm)

theorem coefficientTotal_coordinates (n p q : ℕ) (h : p + q = n)
    (z : freeTotal O V n ⟶ F) :
    totalCoordinates K n (coefficientTotal O V F K e n z) ⟨(p, q), h⟩ =
      e p q (inclusion O V n p q h ≫ z) :=
  congrFun ((totalCoordinates K n).apply_symm_apply _) ⟨(p, q), h⟩

/-- Both actual component boundary laws imply the original signed total law. -/
theorem coefficientTotal_d
    (eh : ∀ p q (z : freeTerm O V p q ⟶ F),
      e (p + 1) q (horizontalBoundary O V p q ≫ z) = ((K.d p (p + 1)).f q).hom (e p q z))
    (ev : ∀ p q (z : freeTerm O V p q ⟶ F),
      e p (q + 1) (verticalBoundary O V p q ≫ z) = ((K.X p).d q (q + 1)).hom (e p q z))
    (n : ℕ) (z : freeTotal O V n ⟶ F) :
    coefficientTotal O V F K e (n + 1) (totalBoundary O V n ≫ z) =
      ((K.total (.up ℕ)).d n (n + 1)).hom (coefficientTotal O V F K e n z) := by
  apply (totalCoordinates K (n + 1)).injective
  funext pq
  rcases pq with ⟨⟨p, q⟩, h⟩
  rw [coefficientTotal_coordinates, totalCoordinates_apply]
  cases p with
  | zero =>
    have hn : q = n + 1 := by omega
    subst q
    rw [← Category.assoc, boundary_left, Category.assoc, ev]
    change _ = ((K.total (.up ℕ)).d n (n + 1) ≫ projection K (n + 1) 0 (n + 1) _).hom _
    rw [differential_projection_left] 
    change _ = ((K.X 0).d n (n + 1)).hom ((projection K n 0 n _).hom _)
    rw [← totalCoordinates_apply, coefficientTotal_coordinates]
  | succ p =>
    cases q with
    | zero =>
      have hn : p = n := by omega
      subst p
      rw [← Category.assoc, boundary_bottom, Category.assoc, eh]
      change _ = ((K.total (.up ℕ)).d n (n + 1) ≫ projection K (n + 1) (n + 1) 0 _).hom _
      rw [differential_projection_bottom]
      change _ = ((K.d n (n + 1)).f 0).hom ((projection K n n 0 _).hom _)
      rw [← totalCoordinates_apply, coefficientTotal_coordinates]
    | succ q =>
      rw [← Category.assoc, boundary_mixed O V p q n h,
        Preadditive.add_comp, Linear.units_smul_comp, Category.assoc,
        map_add, addEquiv_units_smul]
      simp only [Category.assoc]
      rw [eh, ev]
      change _ = ((K.total (.up ℕ)).d n (n + 1) ≫ projection K (n + 1) (p + 1) (q + 1) _).hom _
      rw [differential_projection_mixed K n p q (by omega)]
      change _ = ((K.d p (p + 1)).f (q + 1)).hom ((projection K n p (q + 1) _).hom _) +
        ((-1 : ℤˣ) ^ (p + 1)) •
          ((K.X (p + 1)).d q (q + 1)).hom ((projection K n (p + 1) q _).hom _)
      rw [← totalCoordinates_apply, ← totalCoordinates_apply,
        coefficientTotal_coordinates, coefficientTotal_coordinates]

end ArithCoh.Mumford.DoubleCechFreeDifferential
