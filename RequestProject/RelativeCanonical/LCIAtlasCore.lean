module

public import RequestProject.Round4E.ProjectiveCurve
public import Mathlib.RingTheory.Regular.RegularSequence

/-! Exact original regular-immersion atlas and arithmetic-curve records.
Prepared extraction, not yet checked. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
namespace ArithCoh.RelativeCanonical
universe u

/-- Local regular equations generating the actual embedding ideal. -/
structure RegularImmersionAtlas {X Y : Scheme.{u}} (i : X ⟶ Y) (c : ℕ) where
  ι : Type u
  U : ι → Y.Opens
  affine : ∀ j, IsAffineOpen (U j)
  cover : (⨆ j, i ⁻¹ᵁ U j) = ⊤
  equations : ∀ j, List Γ(Y, U j)
  length : ∀ j, (equations j).length = c
  regular : ∀ j, RingTheory.Sequence.IsWeaklyRegular Γ(Y, U j) (equations j)
  generates : ∀ j, Ideal.ofList (equations j) = RingHom.ker (i.app (U j)).hom

/-- The identity embedding has an actual empty regular-equation atlas. -/
def identityRegularImmersionAtlas (X : Scheme.{u}) :
    RegularImmersionAtlas (𝟙 X) 0 where
  ι := X.affineOpens
  U j := j.1
  affine j := j.2
  cover := by simpa using iSup_affineOpens_eq_top X
  equations _ := []
  length _ := rfl
  regular _ := RingTheory.Sequence.IsWeaklyRegular.nil _ _
  generates j := by
    ext x
    simp [Scheme.Hom.id_app, RingHom.mem_ker]
    rfl

/-- An explicit geometric refinement of the legacy arithmetic-surface structure.
No finiteness, canonical-line, trace or duality conclusion is a field. -/
structure LCIProjectiveFlatRelativeCurve (K : Type) [Field K] [NumberField K]
    extends ArithCoh.Curves.ProjectiveFlatRelativeCurve K where
  codimension : ℕ
  codimension_add_one : codimension + 1 = dimension
  regularImmersion : RegularImmersionAtlas embedding codimension


end ArithCoh.RelativeCanonical
