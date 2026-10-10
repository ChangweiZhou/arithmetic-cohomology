module

public import RequestProject.Mumford.CechTensorTotal
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! Finite coordinates on Mathlib's genuine natural-degree bicomplex total. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace ArithCoh.Mumford.NatBicomplexCoordinates

universe v

abbrev Diagonal (n : ℕ) := {pq : ℕ × ℕ // pq.1 + pq.2 = n}

instance diagonalFintype (n : ℕ) : Fintype (Diagonal n) :=
  Fintype.ofFinset (Finset.antidiagonal n) (fun pq => by simp; rfl)

variable {R : Type} [CommRing R]
  (K : HomologicalComplex₂ (ModuleCat.{v} R) (.up ℕ) (.up ℕ))

abbrev component (n : ℕ) (pq : Diagonal n) : ModuleCat.{v} R := (K.X pq.val.1).X pq.val.2

/-- The genuine total coproduct is the finite biproduct of its actual diagonal. -/
def totalBiproductIso (n : ℕ) : (⨁ component K n) ≅ (K.total (.up ℕ)).X n where
  hom := biproduct.desc fun pq => K.ιTotal (.up ℕ) pq.val.1 pq.val.2 n pq.property
  inv := K.totalDesc fun p q h => biproduct.ι (component K n) ⟨(p, q), h⟩
  hom_inv_id := by
    apply biproduct.hom_ext'
    intro pq
    simp only [biproduct.ι_desc_assoc, HomologicalComplex₂.ι_totalDesc,
      Category.comp_id]
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    simp only [HomologicalComplex₂.ι_totalDesc_assoc, biproduct.ι_desc,
      Category.comp_id]

/-- Coordinates retain the chosen genuine coproduct total. -/
def totalCoordinates (n : ℕ) :
    (K.total (.up ℕ)).X n ≃ₗ[R] (∀ pq : Diagonal n, component K n pq) :=
  ((totalBiproductIso K n).symm ≪≫ ModuleCat.biproductIsoPi (component K n)).toLinearEquiv

end ArithCoh.Mumford.NatBicomplexCoordinates
