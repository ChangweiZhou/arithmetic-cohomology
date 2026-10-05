module

public import RequestProject.SerreLambda.CommonTwistAffineComparison
public import RequestProject.SerreLambda.CommonTwistCechComparison
public import RequestProject.SerreLambda.S3BSerreCechQuasiIso
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! The actual primal common and S3B sheaf chain complexes and their
extension to the original nonpositive cochain columns. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open ArithCoh.Projective ArithCoh.TwistGeneration ArithCoh.PNSerre ArithCoh.PNCoh

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G)

/-- No replacement is made: these are the actual common terms and sheaf differentials. -/
def commonTwistTotalSheafChain : ChainComplex (space R N).Modules ℕ :=
  ChainComplex.of (commonTwistTerm R N F G f) (commonTwistDifferential R N F G f)
    (commonTwistDifferential_comp R N F G f)

@[simp] theorem commonTwistTotalSheafChain_d (n : ℕ) :
    (commonTwistTotalSheafChain R N F G f).d (n + 1) n =
      commonTwistDifferential R N F G f n :=
  ChainComplex.of_d _ _ _ n

/-- The original S3B primal terms and differentials, before degree extension. -/
def s3bTotalSheafChain (H : (space R N).Modules) [H.IsFinitePresentation] :
    ChainComplex (space R N).Modules ℕ :=
  ChainComplex.of (resolutionTerm R N H) (s3bTwistDifferential R N H)
    (s3bTwistDifferential_comp R N H)

@[simp] theorem s3bTotalSheafChain_d (H : (space R N).Modules)
    [H.IsFinitePresentation] (n : ℕ) :
    (s3bTotalSheafChain R N H).d (n + 1) n = s3bTwistDifferential R N H n :=
  ChainComplex.of_d _ _ _ n

/-- The actual left comparison before extension by zero. -/
def commonTwistTotalSheafLeftNat :
    commonTwistTotalSheafChain R N F G f ⟶ s3bTotalSheafChain R N F where
  f n := (commonTwistStage R N F G f n).leftTermMap
  comm' i j _ := by
    by_cases hij : i = j + 1
    · subst i
      rw [commonTwistTotalSheafChain_d, s3bTotalSheafChain_d]
      exact (commonTwist_left_chain R N F G f j).symm
    · rw [(commonTwistTotalSheafChain R N F G f).shape i j
        (by simpa [eq_comm] using hij),
        (s3bTotalSheafChain R N F).shape i j (by simpa [eq_comm] using hij)]
      simp

/-- The actual right comparison before extension by zero. -/
def commonTwistTotalSheafRightNat :
    commonTwistTotalSheafChain R N F G f ⟶ s3bTotalSheafChain R N G where
  f n := (commonTwistStage R N F G f n).rightTermMap
  comm' i j _ := by
    by_cases hij : i = j + 1
    · subst i
      rw [commonTwistTotalSheafChain_d, s3bTotalSheafChain_d]
      exact (commonTwist_right_chain R N F G f j).symm
    · rw [(commonTwistTotalSheafChain R N F G f).shape i j
        (by simpa [eq_comm] using hij),
        (s3bTotalSheafChain R N G).shape i j (by simpa [eq_comm] using hij)]
      simp

/-- Extension places term n in column -n, as in the frozen Laurent total. -/
abbrev commonTwistTotalSheafComplex : CochainComplex (space R N).Modules ℤ :=
  (commonTwistTotalSheafChain R N F G f).extend ComplexShape.embeddingDownNat

abbrev s3bTotalSheafComplex (H : (space R N).Modules) [H.IsFinitePresentation] :
    CochainComplex (space R N).Modules ℤ :=
  (s3bTotalSheafChain R N H).extend ComplexShape.embeddingDownNat

/-- The original left comparison in all integer sheaf degrees. -/
def commonTwistTotalSheafLeft :
    commonTwistTotalSheafComplex R N F G f ⟶ s3bTotalSheafComplex R N F :=
  HomologicalComplex.extendMap (commonTwistTotalSheafLeftNat R N F G f)
    ComplexShape.embeddingDownNat

/-- The original right comparison in all integer sheaf degrees. -/
def commonTwistTotalSheafRight :
    commonTwistTotalSheafComplex R N F G f ⟶ s3bTotalSheafComplex R N G :=
  HomologicalComplex.extendMap (commonTwistTotalSheafRightNat R N F G f)
    ComplexShape.embeddingDownNat

/-- Literal common augmentation before extension. -/
def commonTwistTotalSheafAugmentationNat :
    commonTwistTotalSheafChain R N F G f ⟶
      (ChainComplex.single₀ (space R N).Modules).obj F :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨commonTwistAugmentation R N F G f, by
      rw [commonTwistTotalSheafChain_d]
      simp only [commonTwistDifferential, commonTwistAugmentation, Category.assoc,
        kernel.condition, CategoryTheory.Limits.comp_zero]⟩

/-- Literal original S3B augmentation before extension. -/
def s3bTotalSheafAugmentationNat (H : (space R N).Modules) [H.IsFinitePresentation] :
    s3bTotalSheafChain R N H ⟶ (ChainComplex.single₀ (space R N).Modules).obj H :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨resolutionπ R N H 0, by
      rw [s3bTotalSheafChain_d, s3bTwistDifferential_comp_presentation]⟩

/-- The genuine common left augmentation square holds as sheaf chain maps. -/
theorem commonTwistTotalSheafLeftNat_augmentation :
    commonTwistTotalSheafLeftNat R N F G f ≫ s3bTotalSheafAugmentationNat R N F =
      commonTwistTotalSheafAugmentationNat R N F G f := by
  apply HomologicalComplex.to_single_hom_ext
  change (commonTwistStage R N F G f 0).leftTermMap ≫ resolutionπ R N F 0 =
    commonTwistAugmentation R N F G f
  exact commonTwist_left_augmentation R N F G f

/-- The right augmentation square retains the originally supplied morphism f. -/
theorem commonTwistTotalSheafRightNat_augmentation :
    commonTwistTotalSheafRightNat R N F G f ≫ s3bTotalSheafAugmentationNat R N G =
      commonTwistTotalSheafAugmentationNat R N F G f ≫
        (ChainComplex.single₀ (space R N).Modules).map f := by
  apply HomologicalComplex.to_single_hom_ext
  change (commonTwistStage R N F G f 0).rightTermMap ≫ resolutionπ R N G 0 =
    commonTwistAugmentation R N F G f ≫ f
  exact commonTwist_right_augmentation R N F G f

end ArithCoh.SerreLambda
