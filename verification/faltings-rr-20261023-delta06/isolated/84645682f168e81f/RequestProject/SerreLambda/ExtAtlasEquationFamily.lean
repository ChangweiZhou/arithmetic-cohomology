module

public import RequestProject.SerreLambda.ExtAtlasRestrictionEquations

/-! The literal atlas equation lists indexed by the common codimension.
Only the recorded list-length equality changes the finite index type. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

section List
variable {B : Type} [CommRing B]

/-- The original list, transported only along its known length. -/
def fixedLengthEquationFamily (rs : List B) (n : ℕ) (h : rs.length = n) : Fin n → B :=
  h ▸ rs.get

theorem fixedLengthEquationFamily_regular (rs : List B)
    (hr : RingTheory.Sequence.IsWeaklyRegular B rs) (n : ℕ) (h : rs.length = n) :
    RegularEquationFamily n (fixedLengthEquationFamily rs n h) := by
  subst n
  exact regularEquationFamily_of_isWeaklyRegular rs.get (by simpa using hr)

theorem fixedLengthEquationFamily_ideal (rs : List B) (n : ℕ) (h : rs.length = n) :
    familyIdeal (fixedLengthEquationFamily rs n h) = Ideal.ofList rs := by
  subst n
  change familyIdeal rs.get = Ideal.ofList rs
  rw [familyIdeal, ← ofList_ofFn_ideal, List.ofFn_get]

end List

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)

/-- The actual equations of a chart indexed by the atlas codimension. -/
def atlasEquationFamily (j : A.ι) : Fin c → Γ(Y, A.U j) :=
  fixedLengthEquationFamily (A.equations j) c (A.length j)

theorem atlasEquationFamily_regular (j : A.ι) :
    RegularEquationFamily c (atlasEquationFamily A j) :=
  fixedLengthEquationFamily_regular (A.equations j) (A.regular j) c (A.length j)

theorem atlasEquationFamily_ideal (j : A.ι) :
    familyIdeal (atlasEquationFamily A j) = A.ideal j :=
  (fixedLengthEquationFamily_ideal (A.equations j) c (A.length j)).trans (A.generates j)

/-- On a common affine open, the fixed-codimension family still consists
of the literal restricted original equations. -/
def atlasEquationFamilyOn (j : A.ι) {V : Y.Opens} (h : V ≤ A.U j) : Fin c → Γ(Y, V) :=
  (Y.presheaf.map (homOfLE h).op).hom ∘ atlasEquationFamily A j

theorem atlasEquationFamilyOn_regular (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    RegularEquationFamily c (atlasEquationFamilyOn A j h) :=
  affineRestrictedEquations_regular (A.affine j) hV h _ (atlasEquationFamily_regular A j)

theorem atlasEquationFamilyOn_ideal (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    familyIdeal (atlasEquationFamilyOn A j h) = RingHom.ker (i.app V).hom :=
  affineRestrictedEquations_ideal i (A.affine j) hV h _ (atlasEquationFamily_ideal A j)

end ArithCoh.SerreLambda
