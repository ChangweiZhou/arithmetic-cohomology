module

public import RequestProject.Round4E.ProjectiveCurve
public import RequestProject.RelativeCanonical.ConormalFinite
public import RequestProject.RelativeCanonical.ConormalSheaf
public import RequestProject.RelativeCanonical.ListConormalBasis
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Honest regular-immersion charts for an arithmetic surface

The refinement contains equations for the kernel of the actual closed embedding,
not a purported canonical bundle or a cohomological duality assumption. The
weaker projective-flat geometry is unchanged. Empty inverse images are allowed,
so weak regularity is the appropriate chartwise condition.
-/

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

/-- Finite local equations give finite actual conormal modules. -/
theorem conormal_finite (j : A.ι) :
    Module.Finite (Γ(Y, A.U j) ⧸ A.ideal j) (A.conormal j) := by
  apply conormal_finite_of_fg
  rw [ideal, ← A.generates j]
  exact Submodule.fg_span (List.finite_toSet (A.equations j))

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

namespace LCIProjectiveFlatRelativeCurve
variable {K : Type} [Field K] [NumberField K]

/-- The conormal sheaf of the refined arithmetic surface's actual embedding. -/
def conormalSheaf (C : LCIProjectiveFlatRelativeCurve K) : C.X.Modules :=
  immersionConormalSheaf C.embedding

/-- Positivity is a consequence of the recorded geometric codimension relation. -/
theorem dimension_pos (C : LCIProjectiveFlatRelativeCurve K) : 0 < C.dimension := by
  rw [← C.codimension_add_one]
  exact Nat.zero_lt_succ _

end LCIProjectiveFlatRelativeCurve

end ArithCoh.RelativeCanonical
