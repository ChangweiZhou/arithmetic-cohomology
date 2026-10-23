module

public import RequestProject.SerreLambda.CommonTwistAffineResolution

/-! The two strict common-resolution maps are actual morphisms of affine
projective resolutions. Their augmentations are the identity and the
original source morphism, so they preserve the original Ext classes. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open ArithCoh.Projective ArithCoh.TwistGeneration ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (V : (space R N).Opens)

/-- The actual strict left comparison on all affine section terms. -/
def commonTwistSectionLeft :
    commonTwistSectionComplex R N F G f V ⟶ s3bAffineSectionComplex R N F V where
  f n := s3bAffineSectionMap V (commonTwistStage R N F G f n).leftTermMap
  comm' i j _ := by
    by_cases hij : i = j + 1
    · subst i
      rw [commonTwistSectionComplex_d, s3bAffineSectionComplex_d,
        ← s3bAffineSectionMap_comp, ← s3bAffineSectionMap_comp,
        commonTwist_left_chain]
    · rw [(commonTwistSectionComplex R N F G f V).shape i j (by simpa [eq_comm] using hij),
        (s3bAffineSectionComplex R N F V).shape i j (by simpa [eq_comm] using hij)]
      simp

/-- The actual strict right comparison on all affine section terms. -/
def commonTwistSectionRight :
    commonTwistSectionComplex R N F G f V ⟶ s3bAffineSectionComplex R N G V where
  f n := s3bAffineSectionMap V (commonTwistStage R N F G f n).rightTermMap
  comm' i j _ := by
    by_cases hij : i = j + 1
    · subst i
      rw [commonTwistSectionComplex_d, s3bAffineSectionComplex_d,
        ← s3bAffineSectionMap_comp, ← s3bAffineSectionMap_comp,
        commonTwist_right_chain]
    · rw [(commonTwistSectionComplex R N F G f V).shape i j (by simpa [eq_comm] using hij),
        (s3bAffineSectionComplex R N G V).shape i j (by simpa [eq_comm] using hij)]
      simp

variable (hV : IsAffineOpen V) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)

/-- The left common comparison lies over the actual identity of the source. -/
def commonTwistSectionLeftHom :
    ProjectiveResolution.Hom (commonTwistSectionResolution R N F G f V hV a ha)
      (s3bAffineSectionResolution R N F V hV a ha)
      (𝟙 (ModuleCat.of ((space R N).presheaf.obj (op V)) Γ(F, V))) where
  hom := commonTwistSectionLeft R N F G f V
  hom_f_zero_comp_π_f_zero := by
    change s3bAffineSectionMap V (commonTwistStage R N F G f 0).leftTermMap ≫
        s3bAffineSectionMap V (resolutionπ R N F 0) =
      s3bAffineSectionMap V (commonTwistAugmentation R N F G f) ≫ 𝟙 _
    rw [← s3bAffineSectionMap_comp, commonTwist_left_augmentation, Category.comp_id]

/-- The right common comparison lies over the original source section map. -/
def commonTwistSectionRightHom :
    ProjectiveResolution.Hom (commonTwistSectionResolution R N F G f V hV a ha)
      (s3bAffineSectionResolution R N G V hV a ha) (s3bAffineSectionMap V f) where
  hom := commonTwistSectionRight R N F G f V
  hom_f_zero_comp_π_f_zero := by
    change s3bAffineSectionMap V (commonTwistStage R N F G f 0).rightTermMap ≫
        s3bAffineSectionMap V (resolutionπ R N G 0) =
      s3bAffineSectionMap V (commonTwistAugmentation R N F G f) ≫ s3bAffineSectionMap V f
    rw [← s3bAffineSectionMap_comp, commonTwist_right_augmentation, s3bAffineSectionMap_comp]

include hV a ha in
/-- The actual left comparison is a quasi-isomorphism, without discarding
the common augmentation or any section cokernel. -/
theorem commonTwistSectionLeft_quasiIso : QuasiIso (commonTwistSectionLeft R N F G f V) := by
  let φ := commonTwistSectionLeftHom R N F G f V hV a ha
  haveI : QuasiIso (φ.hom ≫ (s3bAffineSectionResolution R N F V hV a ha).π) := by
    rw [φ.hom_comp_π]
    infer_instance
  exact quasiIso_of_comp_right φ.hom (s3bAffineSectionResolution R N F V hV a ha).π

include hV a ha in
/-- If the original source morphism is an isomorphism, the actual right
comparison is also a quasi-isomorphism. -/
theorem commonTwistSectionRight_quasiIso [IsIso f] :
    QuasiIso (commonTwistSectionRight R N F G f V) := by
  haveI : IsIso (s3bAffineSectionMap V f) := by
    change IsIso ((SheafOfModules.evaluation (space R N).ringCatSheaf (op V)).map f)
    infer_instance
  let φ := commonTwistSectionRightHom R N F G f V hV a ha
  haveI : QuasiIso (φ.hom ≫ (s3bAffineSectionResolution R N G V hV a ha).π) := by
    rw [φ.hom_comp_π]
    infer_instance
  exact quasiIso_of_comp_right φ.hom (s3bAffineSectionResolution R N G V hV a ha).π

end ArithCoh.SerreLambda
