module

public import RequestProject.RelativeCanonical.LCIAtlasCore
public import RequestProject.RelativeCanonical.ListConormalBasis
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Original equation-normalized conormal chart modules and bases. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
namespace ArithCoh.RelativeCanonical
universe u

namespace RegularImmersionAtlas
variable {X Y : Scheme.{u}} {i : X ⟶ Y} {c : ℕ}
  (A : RegularImmersionAtlas i c)

/-- The ideal is the kernel of the actual map of affine coordinate rings. -/
abbrev ideal (j : A.ι) : Ideal Γ(Y, A.U j) := RingHom.ker (i.app (A.U j)).hom

/-- The actual conormal module, before gluing along the cover. -/
abbrev conormal (j : A.ι) := (A.ideal j).Cotangent

/-- The equation classes give a proved basis of the actual chart conormal module. -/
def conormalBasis (j : A.ι) :
    Module.Basis (Fin c) (Γ(Y, A.U j) ⧸ A.ideal j) (A.conormal j) := by
  have b := (listConormalBasis (A.equations j) (A.regular j)).reindex (finCongr (A.length j))
  change Module.Basis (Fin c) (_ ⧸ A.ideal j) (A.ideal j).Cotangent
  rw [show A.ideal j = Ideal.ofList (A.equations j) from (A.generates j).symm]
  exact b

theorem conormal_free (j : A.ι) :
    Module.Free (Γ(Y, A.U j) ⧸ A.ideal j) (A.conormal j) :=
  Module.Free.of_basis (A.conormalBasis j)

/-- The affine quotient sheaf associated to I/I². -/
def quotientConormalSheaf (j : A.ι) :
    (Spec (CommRingCat.of (Γ(Y, A.U j) ⧸ A.ideal j))).Modules :=
  AlgebraicGeometry.tilde (ModuleCat.of _ (A.conormal j))

variable [IsClosedImmersion i]

/-- The actual quotient coordinate ring is canonically the source chart ring. -/
def quotientRingEquiv (j : A.ι) :
    (Γ(Y, A.U j) ⧸ A.ideal j) ≃+* Γ(X, i ⁻¹ᵁ A.U j) :=
  RingHom.quotientKerEquivOfSurjective (i.app_surjective (A.U j) (A.affine j))

@[simp] theorem quotientRingEquiv_mk (j : A.ι) (a : Γ(Y, A.U j)) :
    A.quotientRingEquiv j (Ideal.Quotient.mk _ a) = (i.app (A.U j)).hom a :=
  RingHom.quotientKerEquivOfSurjective_apply_mk _ _

/-- Transport I/I² to an actual module sheaf on the inverse-image affine open. -/
def conormalSheaf (j : A.ι) : (i ⁻¹ᵁ A.U j).toScheme.Modules :=
  (Scheme.Modules.pullback
    (((A.affine j).preimage i).isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).obj
    (A.quotientConormalSheaf j)

end RegularImmersionAtlas

end ArithCoh.RelativeCanonical
