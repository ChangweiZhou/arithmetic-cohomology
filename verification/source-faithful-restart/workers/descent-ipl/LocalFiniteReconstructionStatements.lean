/-
Exact upstream proof port for finite-link reconstruction.
Source: Iut/Frobenioid/Theoreticity.lean
Selection: Statements section only; exclude unrelated GlobalRealified/Wall proofs
Original Source/Actual carriers and declarations are reused; no model is replaced.
-/
import SourceFrobenioidDefs

namespace Iut.Frobenioid
open CategoryTheory
universe w₁ w₂ v₁ v₂ u₁ u₂ v₁' v₂' u₁' u₂'


variable {D₁ : Type u₁} [Category.{v₁} D₁] {Φ₁ : DivMonoid.{w₁} D₁}
  {C₁ : Type u₁'} [Category.{v₁'} C₁] (P₁ : C₁ ⥤ Elem Φ₁)
  {D₂ : Type u₂} [Category.{v₂} D₂] {Φ₂ : DivMonoid.{w₂} D₂}
  {C₂ : Type u₂'} [Category.{v₂'} C₂] (P₂ : C₂ ⥤ Elem Φ₂)

/-- **The conclusion of [FrdI], Theorem 3.4(iii)** for a functor `F : C₁ ⥤ C₂`: `F` preserves
(and reflects) the morphism types, and the Frobenius degree up to an automorphism of
`ℕ_{≥1}`. -/
def PreservesFrobeniusStructure (F : C₁ ⥤ C₂) : Prop :=
  (∀ {A B : C₁} (φ : A ⟶ B), IsFrobeniusType P₁ φ ↔ IsFrobeniusType P₂ (F.map φ)) ∧
  (∀ {A B : C₁} (φ : A ⟶ B), IsLinear P₁ φ ↔ IsLinear P₂ (F.map φ)) ∧
  (∀ {A B : C₁} (φ : A ⟶ B), IsBaseIso P₁ φ ↔ IsBaseIso P₂ (F.map φ)) ∧
  (∀ {A B : C₁} (φ : A ⟶ B), IsCoangular P₁ φ ↔ IsCoangular P₂ (F.map φ)) ∧
  (∀ {A B : C₁} (φ : A ⟶ B), IsPullback P₁ φ ↔ IsPullback P₂ (F.map φ)) ∧
  (∀ {A B : C₁} (φ : A ⟶ B), IsIsometric P₁ φ ↔ IsIsometric P₂ (F.map φ)) ∧
  (∀ {A B : C₁} (φ : A ⟶ B), IsLBInvertible P₁ φ ↔ IsLBInvertible P₂ (F.map φ)) ∧
  ∃ σ : ℕ+ ≃* ℕ+, ∀ {A B : C₁} (φ : A ⟶ B), degFr P₂ (F.map φ) = σ (degFr P₁ φ)

/-- **The conclusion of [FrdI], Theorem 3.4(v)**: a functor of base categories compatible with
`F` up to isomorphism. -/
def PreservesBase (F : C₁ ⥤ C₂) : Prop :=
  ∃ G : D₁ ⥤ D₂, Nonempty (F ⋙ P₂ ⋙ Elem.proj ≅ (P₁ ⋙ Elem.proj) ⋙ G)


end Iut.Frobenioid
