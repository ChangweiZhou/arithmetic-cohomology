module

public import RequestProject.SerreLambda.DualConormalFrame
public import RequestProject.RelativeCanonical.ConormalExteriorFrames
public import RequestProject.RelativeCanonical.DeterminantCocycle

/-!
# The actual dual exterior coordinates and the S5B inverse-determinant line

On any open contained in a conormal frame, the dual of the top exterior power
of the actual section module identifies with sections of the already glued
normal determinant. The comparison is independent of the frame on overlaps.
This is a comparison of existing modules, not a definition of top Ext. Its
application to Ext awaits the actual regular-immersion resolution comparison.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ArithCoh.SerreLambda

open ArithCoh.RelativeCanonical ArithCoh.Geom

variable {X : Scheme.{0}} {F : X.Modules} {n : ℕ} {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleRankFrameOn F (U i) n)

/-- Actual dual exterior coordinates transform by the inverse of the
conormal transition determinant, with the S5B frame orientation. -/
theorem conormalDualExteriorFrame_transition (i j : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j)
    (φ : Module.Dual Γ(X, W) (⋀[Γ(X, W)]^n Γ(F, W))) :
    dualDeterminantFrame (sectionFrameBasis U A i W hi) φ =
      (frameTransitionMatrix U A j i W hj hi).det *
        dualDeterminantFrame (sectionFrameBasis U A j W hj) φ := by
  rw [frameTransitionMatrix_eq_basisMatrix]
  exact dualDeterminantFrame_change_basis _ _ φ

/-- The same law expressed using the exact inverse-determinant cocycle
already defining the chosen-embedding normal determinant line. -/
theorem conormalDualExteriorFrame_cocycle (i j : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j)
    (φ : Module.Dual Γ(X, W) (⋀[Γ(X, W)]^n Γ(F, W))) :
    dualDeterminantFrame (sectionFrameBasis U A i W hi) φ =
      resO (le_inf hi hj) ((normalDeterminantCocycle U A).transition i j) *
        dualDeterminantFrame (sectionFrameBasis U A j W hj) φ := by
  change _ = resO (le_inf hi hj)
    (frameTransitionMatrix U A j i (U i ⊓ U j) inf_le_right inf_le_left).det * _
  rw [frameTransitionDet_res]
  exact conormalDualExteriorFrame_transition U A i j W hi hj φ

/-- Equation-normalized dual generators have precisely the scalar gluing
law required by the normal determinant. -/
theorem conormalDualGenerator_transition (i j : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) :
    normalizedDualGenerator (sectionFrameBasis U A j W hj) =
      resO (le_inf hi hj) ((normalDeterminantCocycle U A).transition i j) •
        normalizedDualGenerator (sectionFrameBasis U A i W hi) := by
  change _ = resO (le_inf hi hj)
    (frameTransitionMatrix U A j i (U i ⊓ U j) inf_le_right inf_le_left).det • _
  rw [frameTransitionDet_res, frameTransitionMatrix_eq_basisMatrix]
  exact normalizedDualGenerator_change_basis _ _

/-- The comparison between actual local dual-exterior sections and sections
of the actual S5B normal determinant. -/
def normalDeterminantSectionEquiv (i : ι) (W : X.Opens) (hi : W ≤ U i) :
    Module.Dual Γ(X, W) (⋀[Γ(X, W)]^n Γ(F, W)) ≃ₗ[Γ(X, W)]
      Γ(normalDeterminantLine U A, W) :=
  (dualDeterminantFrame (sectionFrameBasis U A i W hi)).trans
    (chartSections (normalDeterminantCocycle U A) i hi).symm

@[simp] theorem normalDeterminantSectionEquiv_coordinates (i : ι) (W : X.Opens)
    (hi : W ≤ U i) (φ : Module.Dual Γ(X, W) (⋀[Γ(X, W)]^n Γ(F, W))) :
    chartSections (normalDeterminantCocycle U A) i hi
      (normalDeterminantSectionEquiv U A i W hi φ) =
        dualDeterminantFrame (sectionFrameBasis U A i W hi) φ :=
  (chartSections (normalDeterminantCocycle U A) i hi).apply_symm_apply _

@[simp] theorem normalDeterminantSectionEquiv_generator (i : ι) (W : X.Opens)
    (hi : W ≤ U i) :
    normalDeterminantSectionEquiv U A i W hi
      (normalizedDualGenerator (sectionFrameBasis U A i W hi)) =
        (chartSections (normalDeterminantCocycle U A) i hi).symm 1 := by
  apply (chartSections (normalDeterminantCocycle U A) i hi).injective
  rw [normalDeterminantSectionEquiv_coordinates,
    dualDeterminantFrame_normalizedDualGenerator, LinearEquiv.apply_symm_apply]

/-- The actual comparison maps agree on any common subopen. No independent
frame-choice or comparison isomorphism is part of the hypotheses. -/
theorem normalDeterminantSectionEquiv_independent (i j : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) :
    normalDeterminantSectionEquiv U A i W hi =
      normalDeterminantSectionEquiv U A j W hj := by
  apply LinearEquiv.ext
  intro φ
  apply (chartSections (normalDeterminantCocycle U A) i hi).injective
  rw [normalDeterminantSectionEquiv_coordinates]
  rw [chartSections_transition (normalDeterminantCocycle U A) i j (le_inf hi hj)]
  rw [normalDeterminantSectionEquiv_coordinates]
  exact conormalDualExteriorFrame_cocycle U A i j W hi hj φ

end ArithCoh.SerreLambda
