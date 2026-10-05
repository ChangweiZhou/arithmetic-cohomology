module

public import RequestProject.SerreLambda.SerreSheafQuasiIsoOnBasis
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Literal evaluation/extension interchange for the common omega-dual
cochain maps. This is the positive-degree counterpart of the primal adapter;
all nonzero components are identities and zero components use mapZeroObject. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace ArithCoh.SerreLambda

section MapExtend
variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  (E : A ⥤ B) [E.PreservesZeroMorphisms] (D : CochainComplex A ℕ)

/-- Literal evaluation/extension interchange, including the actual zero term. -/
def serreDualMapExtendXIso (i : Option ℕ) :
    E.obj (HomologicalComplex.extend.X D i) ≅
      HomologicalComplex.extend.X
        ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj D) i :=
  match i with
  | some _ => Iso.refl _
  | none => E.mapZeroObject

theorem serreDualMapExtendXIso_d (i j : Option ℕ) :
    (serreDualMapExtendXIso E D i).hom ≫
      HomologicalComplex.extend.d
        ((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj D) i j =
      E.map (HomologicalComplex.extend.d D i j) ≫
        (serreDualMapExtendXIso E D j).hom := by
  cases i <;> cases j <;>
    simp [serreDualMapExtendXIso, HomologicalComplex.extend.d]

/-- The evaluation of the extended sheaf chain is the extension of its
actual evaluation, via the original nonzero components and a zero iso. -/
def serreDualMapExtendIso :
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (D.extend ComplexShape.embeddingUpNat)) ≅
      (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj D).extend
        ComplexShape.embeddingUpNat) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun j => serreDualMapExtendXIso E D (ComplexShape.embeddingUpNat.r j))
    (fun i j _ => serreDualMapExtendXIso_d E D
      (ComplexShape.embeddingUpNat.r i) (ComplexShape.embeddingUpNat.r j))

variable {D} {D' : CochainComplex A ℕ} (φ : D ⟶ D')

/-- This is the original evaluated chain map on every nonzero term. -/
theorem serreDualMapExtendIso_naturality :
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat)) ≫
        (serreDualMapExtendIso E D').hom =
      (serreDualMapExtendIso E D).hom ≫
        HomologicalComplex.extendMap
          ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)
          ComplexShape.embeddingUpNat := by
  apply HomologicalComplex.hom_ext
  intro j
  change E.map (HomologicalComplex.extend.mapX φ (ComplexShape.embeddingUpNat.r j)) ≫
      (serreDualMapExtendXIso E D' (ComplexShape.embeddingUpNat.r j)).hom =
    (serreDualMapExtendXIso E D (ComplexShape.embeddingUpNat.r j)).hom ≫
      HomologicalComplex.extend.mapX
        ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)
        (ComplexShape.embeddingUpNat.r j)
  cases ComplexShape.embeddingUpNat.r j <;>
    simp [serreDualMapExtendXIso, HomologicalComplex.extend.mapX]

/-- An already proved affine chain quasi-isomorphism passes through this
explicit extension interchange. No total comparison is a hypothesis. -/
theorem serreDualMapExtended_quasiIso
    (hφ : QuasiIso ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map φ)) :
    QuasiIso ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat)) := by
  letI := hφ
  let ψ := (E.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat)
  haveI : QuasiIso (ψ ≫ (serreDualMapExtendIso E D').hom) := by
    change QuasiIso (((E.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat)) ≫ _)
    rw [serreDualMapExtendIso_naturality]
    infer_instance
  exact quasiIso_of_comp_right ψ (serreDualMapExtendIso E D').hom

end MapExtend

end ArithCoh.SerreLambda
