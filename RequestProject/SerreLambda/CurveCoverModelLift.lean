module

public import RequestProject.SerreLambda.CurveCoverModelComparison

/-! An actual finite model on one cover gives a finite model on any other
cover without changing either finite projective term or its differential.
Only the augmentation is lifted through the genuine common refinement. -/

@[expose] public section
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory ArithCoh.Curves

namespace ArithCoh.SerreLambda
variable {X : Scheme.{u}} [X.IsSeparated] {R : Type u} [CommRing R]
  (L : X.Modules) [L.IsQuasicoherent] (φ : R →+* Γ(X, ⊤))
  {𝔘 : FiniteAffineCover X} (𝔙 : FiniteAffineCover X)
  (M : FiniteProjectiveModel R (cechComplexR φ L 𝔘))

/-- Projectivity lifts the original model augmentation through actual
section restriction to the common cover. -/
theorem curveCoverModelLift_exists :
    ∃ f : TwoTermHom M.d (cechComplexR φ L 𝔙),
      Nonempty (TwoTermHomotopy
        ((cechRefineR φ (𝔘 := 𝔙) (𝔙 := affineCommonRefinement 𝔘 𝔙) Prod.snd
          (fun _ => inf_le_right)).comp f)
        ((cechRefineR φ (𝔘 := 𝔘) (𝔙 := affineCommonRefinement 𝔘 𝔙) Prod.fst
          (fun _ => inf_le_left)).comp M.toC)) :=
  exists_lift_of_quasiIso
    ((cechRefineR φ (𝔘 := 𝔘) (𝔙 := affineCommonRefinement 𝔘 𝔙)
      Prod.fst (fun _ => inf_le_left)).comp M.toC)
    (cechRefineR φ (𝔘 := 𝔙) (𝔙 := affineCommonRefinement 𝔘 𝔙)
      Prod.snd (fun _ => inf_le_right))
    (quasicoherentCechRefineR_isQuasiIso L φ (𝔘 := 𝔙)
      (𝔙 := affineCommonRefinement 𝔘 𝔙) Prod.snd (fun _ => inf_le_right))

def curveCoverModelLiftMap : TwoTermHom M.d (cechComplexR φ L 𝔙) :=
  (curveCoverModelLift_exists L φ 𝔙 M).choose

def curveCoverModelLiftHomotopy : TwoTermHomotopy
    ((cechRefineR φ (𝔘 := 𝔙) (𝔙 := affineCommonRefinement 𝔘 𝔙) Prod.snd
      (fun _ => inf_le_right)).comp (curveCoverModelLiftMap L φ 𝔙 M))
    ((cechRefineR φ (𝔘 := 𝔘) (𝔙 := affineCommonRefinement 𝔘 𝔙) Prod.fst
      (fun _ => inf_le_left)).comp M.toC) :=
  (curveCoverModelLift_exists L φ 𝔙 M).choose_spec.some

theorem curveCoverModelLiftMap_isQuasiIso : IsQuasiIso (curveCoverModelLiftMap L φ 𝔙 M) :=
  isQuasiIso_of_comp_homotopy
    ((quasicoherentCechRefineR_isQuasiIso L φ (𝔘 := 𝔘)
      (𝔙 := affineCommonRefinement 𝔘 𝔙) Prod.fst (fun _ => inf_le_left)).comp M.quasiIso)
    (quasicoherentCechRefineR_isQuasiIso L φ (𝔘 := 𝔙)
      (𝔙 := affineCommonRefinement 𝔘 𝔙) Prod.snd (fun _ => inf_le_right))
    (curveCoverModelLiftMap L φ 𝔙 M) (curveCoverModelLiftHomotopy L φ 𝔙 M)

/-- The finite terms and the differential are literally retained. -/
def curveCoverModelLift : FiniteProjectiveModel R (cechComplexR φ L 𝔙) where
  P0 := M.P0
  P1 := M.P1
  d := M.d
  toC := curveCoverModelLiftMap L φ 𝔙 M
  quasiIso := curveCoverModelLiftMap_isQuasiIso L φ 𝔙 M

/-- The finite identity itself certifies the relation between the old and
lifted models; this prevents a separately chosen cohomology/formality model. -/
def curveCoverModelLift_witness : CurveCoverComparisonWitness L φ M
    (curveCoverModelLift L φ 𝔙 M) (TwoTermHom.id M.d) where
  cover := affineCommonRefinement 𝔘 𝔙
  sourceIndex := Prod.fst
  targetIndex := Prod.snd
  source_le _ := inf_le_left
  target_le _ := inf_le_right
  homotopy := curveCoverModelLiftHomotopy L φ 𝔙 M

/-- The general common-cover comparison to the retained-complex lift is
homotopic to the finite identity. -/
theorem curveCoverModelLift_comparison : Nonempty (TwoTermHomotopy (TwoTermHom.id M.d)
    (curveCoverModelComparison L φ M (curveCoverModelLift L φ 𝔙 M))) :=
  curveCoverModelComparison_unique L φ M _ _ (curveCoverModelLift_witness L φ 𝔙 M)

end ArithCoh.SerreLambda
