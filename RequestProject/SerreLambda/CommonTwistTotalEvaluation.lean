module

public import RequestProject.SerreLambda.CommonTwistTotalSheafResolution

/-! The actual affine evaluation of the negative-degree extension.
The extension/evaluation comparison is computed on Option-indexed terms;
no preservation of sheaf homology by evaluation is asserted. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open ArithCoh.Projective ArithCoh.TwistGeneration ArithCoh.PNSerre ArithCoh.PNCoh

namespace ArithCoh.SerreLambda

section MapExtend
variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  (E : A ⥤ B) [E.PreservesZeroMorphisms] (D : ChainComplex A ℕ)

/-- Literal evaluation/extension interchange, including the actual zero term. -/
def commonTwistTotalMapExtendXIso (i : Option ℕ) :
    E.obj (HomologicalComplex.extend.X D i) ≅
      HomologicalComplex.extend.X
        ((E.mapHomologicalComplex (ComplexShape.down ℕ)).obj D) i :=
  match i with
  | some _ => Iso.refl _
  | none => E.mapZeroObject

theorem commonTwistTotalMapExtendXIso_d (i j : Option ℕ) :
    (commonTwistTotalMapExtendXIso E D i).hom ≫
      HomologicalComplex.extend.d
        ((E.mapHomologicalComplex (ComplexShape.down ℕ)).obj D) i j =
      E.map (HomologicalComplex.extend.d D i j) ≫
        (commonTwistTotalMapExtendXIso E D j).hom := by
  cases i <;> cases j <;>
    simp [commonTwistTotalMapExtendXIso, HomologicalComplex.extend.d]

/-- The evaluation of the extended sheaf chain is the extension of its
actual evaluation, via the original nonzero components and a zero iso. -/
def commonTwistTotalMapExtendIso :
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (D.extend ComplexShape.embeddingDownNat)) ≅
      (((E.mapHomologicalComplex (ComplexShape.down ℕ)).obj D).extend
        ComplexShape.embeddingDownNat) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun j => commonTwistTotalMapExtendXIso E D (ComplexShape.embeddingDownNat.r j))
    (fun i j _ => commonTwistTotalMapExtendXIso_d E D
      (ComplexShape.embeddingDownNat.r i) (ComplexShape.embeddingDownNat.r j))

variable {D} {D' : ChainComplex A ℕ} (φ : D ⟶ D')

/-- This is the original evaluated chain map on every nonzero term. -/
theorem commonTwistTotalMapExtendIso_naturality :
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat)) ≫
        (commonTwistTotalMapExtendIso E D').hom =
      (commonTwistTotalMapExtendIso E D).hom ≫
        HomologicalComplex.extendMap
          ((E.mapHomologicalComplex (ComplexShape.down ℕ)).map φ)
          ComplexShape.embeddingDownNat := by
  apply HomologicalComplex.hom_ext
  intro j
  change E.map (HomologicalComplex.extend.mapX φ (ComplexShape.embeddingDownNat.r j)) ≫
      (commonTwistTotalMapExtendXIso E D' (ComplexShape.embeddingDownNat.r j)).hom =
    (commonTwistTotalMapExtendXIso E D (ComplexShape.embeddingDownNat.r j)).hom ≫
      HomologicalComplex.extend.mapX
        ((E.mapHomologicalComplex (ComplexShape.down ℕ)).map φ)
        (ComplexShape.embeddingDownNat.r j)
  cases ComplexShape.embeddingDownNat.r j <;>
    simp [commonTwistTotalMapExtendXIso, HomologicalComplex.extend.mapX]

/-- An already proved affine chain quasi-isomorphism passes through this
explicit extension interchange. No total comparison is a hypothesis. -/
theorem commonTwistTotalMapExtended_quasiIso
    (hφ : QuasiIso ((E.mapHomologicalComplex (ComplexShape.down ℕ)).map φ)) :
    QuasiIso ((E.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat)) := by
  letI := hφ
  let ψ := (E.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat)
  haveI : QuasiIso (ψ ≫ (commonTwistTotalMapExtendIso E D').hom) := by
    change QuasiIso (((E.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNat)) ≫ _)
    rw [commonTwistTotalMapExtendIso_naturality]
    infer_instance
  exact quasiIso_of_comp_right ψ (commonTwistTotalMapExtendIso E D').hom

end MapExtend

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (V : (space R N).Opens)

local instance commonTwistTotalEvaluation_evaluationAdditiveExplicit : Functor.Additive (C := (space R N).Modules)
    (SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)) where
  map_add := rfl

local instance commonTwistTotalEvaluation_evaluationAdditive :
    (SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)).Additive where
  map_add := rfl

/-- Evaluation identifies the actual common sheaf chain with its constructed
section resolution. The maps are identity on the original sections. -/
def commonTwistTotalSectionIso :
    (((SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (commonTwistTotalSheafChain R N F G f)) ≅
        commonTwistSectionComplex R N F G f V := by
  refine HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) ?_
  intro i j _
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  by_cases hij : i = j + 1
  · subst i
    rw [Functor.mapHomologicalComplex_obj_d, commonTwistTotalSheafChain_d,
      commonTwistSectionComplex_d]
    rfl
  · rw [(((SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (commonTwistTotalSheafChain R N F G f)).shape i j
          (by simpa [eq_comm] using hij),
      (commonTwistSectionComplex R N F G f V).shape i j (by simpa [eq_comm] using hij)]

/-- The corresponding identity-coordinate comparison for the original S3B row. -/
def s3bTotalSectionIso (H : (space R N).Modules) [H.IsFinitePresentation] :
    (((SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (s3bTotalSheafChain R N H)) ≅
        s3bAffineSectionComplex R N H V := by
  refine HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) ?_
  intro i j _
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  by_cases hij : i = j + 1
  · subst i
    rw [Functor.mapHomologicalComplex_obj_d, s3bTotalSheafChain_d,
      s3bAffineSectionComplex_d]
    rfl
  · rw [(((SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (s3bTotalSheafChain R N H)).shape i j
          (by simpa [eq_comm] using hij),
      (s3bAffineSectionComplex R N H V).shape i j (by simpa [eq_comm] using hij)]

/-- The evaluated common-left map is literally the accepted affine comparison. -/
theorem commonTwistTotalSectionIso_left :
    (((SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.down ℕ)).map (commonTwistTotalSheafLeftNat R N F G f)) ≫
        (s3bTotalSectionIso R N V F).hom =
      (commonTwistTotalSectionIso R N F G f V).hom ≫ commonTwistSectionLeft R N F G f V := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    commonTwistTotalSectionIso, s3bTotalSectionIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    Iso.refl_hom, Category.id_comp, Category.comp_id]
  rfl

/-- The evaluated common-right map is literally the accepted affine comparison. -/
theorem commonTwistTotalSectionIso_right :
    (((SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.down ℕ)).map (commonTwistTotalSheafRightNat R N F G f)) ≫
        (s3bTotalSectionIso R N V G).hom =
      (commonTwistTotalSectionIso R N F G f V).hom ≫ commonTwistSectionRight R N F G f V := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    commonTwistTotalSectionIso, s3bTotalSectionIso, HomologicalComplex.Hom.isoOfComponents_hom_f,
    Iso.refl_hom, Category.id_comp, Category.comp_id]
  rfl

end ArithCoh.SerreLambda
