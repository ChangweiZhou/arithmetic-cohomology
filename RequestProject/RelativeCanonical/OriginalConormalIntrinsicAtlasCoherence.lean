module

public import RequestProject.RelativeCanonical.OriginalConormalIntrinsicExterior

@[expose] public section

/-!
# Strict coherence of the intrinsic conormal determinant under atlas changes

The preceding file identifies each determinant-cocycle line of an
actual locally free sheaf with the SAME intrinsic sheafified exterior
power. Consequently the change-of-atlas maps are forced: there is
only one possible inverse--forward comparison via that intrinsic line.

We prove their literal identity and 2-step cocycle laws AS SHEAF
MORPHISM EQUALITIES, rather than only matching Picard classes.
This explicitly cancels the intermediate normalization, even when
the two atlases have unrelated indices or frames.

The comparisons use the checked original intrinsic-exterior isomorphism.
They compare atlases of the same original module sheaf.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.RelativeCanonical

namespace ArithCoh.Mumford.OriginalConormal

variable {X : Scheme.{0}} {F : X.Modules} {n : ℕ}
  {ι : Type} (U : ι → X.Opens)
  (A : ∀ i, ModuleRankFrameOn F (U i) n)
  (hU : (⨆ i, U i) = ⊤)

/-- Atlas comparison does literally nothing for the same original
sheaf free-frame atlas: no unit is left undetermined. -/
theorem determinantLineChangeAtlas_id :
    (determinantLineChangeAtlas U A U A hU hU).hom =
      𝟙 (determinantLine U A) := by
  change (determinantLineIntrinsicExteriorIso U A hU).inv ≫
      (determinantLineIntrinsicExteriorIso U A hU).hom = 𝟙 _
  exact (determinantLineIntrinsicExteriorIso U A hU).inv_hom_id

/-- For any three independently constructed original free-frame atlases,
the two successive actual SHEAF maps are the same as direct
change-of-atlas. This is the Cech/descent coherence needed when
the conormal regular equations are replaced by a different atlas. -/
theorem determinantLineChangeAtlas_comp
    {κ ν : Type}
    (V : κ → X.Opens) (B : ∀ j, ModuleRankFrameOn F (V j) n)
    (W : ν → X.Opens) (D : ∀ k, ModuleRankFrameOn F (W k) n)
    (hV : (⨆ j, V j) = ⊤) (hW : (⨆ k, W k) = ⊤) :
    (determinantLineChangeAtlas U A V B hU hV).hom ≫
      (determinantLineChangeAtlas V B W D hV hW).hom =
      (determinantLineChangeAtlas U A W D hU hW).hom := by
  change (determinantLineIntrinsicExteriorIso U A hU).inv ≫
      (determinantLineIntrinsicExteriorIso V B hV).hom ≫
      ((determinantLineIntrinsicExteriorIso V B hV).inv ≫
        (determinantLineIntrinsicExteriorIso W D hW).hom) =
      (determinantLineIntrinsicExteriorIso U A hU).inv ≫
        (determinantLineIntrinsicExteriorIso W D hW).hom
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp]

/-- In particular changing atlases and changing back is the literal
identity of the original determinant SHEAF; no spurious
nonzero rational scalar or finite-place divisor appears. -/
theorem determinantLineChangeAtlas_inverse
    {κ : Type} (V : κ → X.Opens)
    (B : ∀ j, ModuleRankFrameOn F (V j) n)
    (hV : (⨆ j, V j) = ⊤) :
    (determinantLineChangeAtlas U A V B hU hV).hom ≫
      (determinantLineChangeAtlas V B U A hV hU).hom =
      𝟙 (determinantLine U A) := by
  rw [determinantLineChangeAtlas_comp U A hU V B U A hV hU]
  exact determinantLineChangeAtlas_id U A hU

/-- Compare the actual arithmetic determinant to another frame atlas of
exactly the same original conormal sheaf. -/
def arithmeticConormalChangeAtlas
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) {κ : Type}
    (V : κ → C.X.Opens)
    (B : ∀ j, ModuleRankFrameOn (immersionConormalSheaf C.embedding) (V j) C.codimension)
    (hV : (⨆ j, V j) = ⊤) :
    arithmeticConormalDeterminant C ≅ determinantLine V B :=
  determinantLineChangeAtlas (conormalCover C) (conormalCoordinates C)
    V B C.regularImmersion.cover hV

/-- The actual arithmetic change-of-atlas maps compose literally, without
an undetermined unit, for atlases of the same original conormal sheaf. -/
theorem arithmeticConormalChangeAtlas_comp
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) {κ ν : Type}
    (V : κ → C.X.Opens)
    (B : ∀ j, ModuleRankFrameOn (immersionConormalSheaf C.embedding) (V j) C.codimension)
    (W : ν → C.X.Opens)
    (D : ∀ j, ModuleRankFrameOn (immersionConormalSheaf C.embedding) (W j) C.codimension)
    (hV : (⨆ j, V j) = ⊤) (hW : (⨆ j, W j) = ⊤) :
    (arithmeticConormalChangeAtlas C V B hV).hom ≫
      (determinantLineChangeAtlas V B W D hV hW).hom =
      (arithmeticConormalChangeAtlas C W D hW).hom :=
  determinantLineChangeAtlas_comp (conormalCover C) (conormalCoordinates C)
    C.regularImmersion.cover V B W D hV hW

end ArithCoh.Mumford.OriginalConormal
