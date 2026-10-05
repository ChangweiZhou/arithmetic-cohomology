module

public import RequestProject.SerreLambda.QuasicoherentCoverDeterminant

/-! Finite models on different genuine affine covers are compared through
actual section restrictions on a common refinement. The original finite
complexes are retained. All route independence is proved by actual chain
homotopies after a further common refinement. -/

@[expose] public section
noncomputable section
universe u v
open AlgebraicGeometry CategoryTheory ArithCoh.Curves ArithCoh.SheafCoh

namespace ArithCoh.SerreLambda
variable {X : Scheme.{u}} [X.IsSeparated] {R : Type u} [CommRing R]
  (L : X.Modules) [L.IsQuasicoherent] (φ : R →+* Γ(X, ⊤))
  {𝔘 𝔙 𝔗 : FiniteAffineCover X}
  (M : FiniteProjectiveModel R (cechComplexR φ L 𝔘))
  (N : FiniteProjectiveModel R (cechComplexR φ L 𝔙))
  (T : FiniteProjectiveModel R (cechComplexR φ L 𝔗))

/-- Refining a model changes only its actual augmentation map. -/
def curveRefineModel {𝔚 : FiniteAffineCover X}
    (τ : 𝔚.ι → 𝔙.ι) (hτ : ∀ j, 𝔚.U j ≤ 𝔙.U (τ j)) :
    FiniteProjectiveModel R (cechComplexR φ L 𝔚) where
  P0 := N.P0
  P1 := N.P1
  d := N.d
  toC := (cechRefineR φ τ hτ).comp N.toC
  quasiIso := (quasicoherentCechRefineR_isQuasiIso L φ τ hτ).comp N.quasiIso

/-- A certificate that a finite chain map lifts the geometric identity on
some genuine common refinement. The two restriction maps are explicit data. -/
structure CurveCoverComparisonWitness (f : TwoTermHom M.d N.d) where
  cover : FiniteAffineCover X
  sourceIndex : cover.ι → 𝔘.ι
  targetIndex : cover.ι → 𝔙.ι
  source_le : ∀ j, cover.U j ≤ 𝔘.U (sourceIndex j)
  target_le : ∀ j, cover.U j ≤ 𝔙.U (targetIndex j)
  homotopy : TwoTermHomotopy
    ((cechRefineR φ targetIndex target_le).comp (N.toC.comp f))
    ((cechRefineR φ sourceIndex source_le).comp M.toC)

variable {L φ M N T}

/-- A witness can be transported by the actual restriction to any refinement. -/
def CurveCoverComparisonWitness.refine {f : TwoTermHom M.d N.d}
    (w : CurveCoverComparisonWitness L φ M N f) {𝔚 : FiniteAffineCover X}
    (τ : 𝔚.ι → w.cover.ι) (hτ : ∀ j, 𝔚.U j ≤ w.cover.U (τ j)) :
    CurveCoverComparisonWitness L φ M N f where
  cover := 𝔚
  sourceIndex := w.sourceIndex ∘ τ
  targetIndex := w.targetIndex ∘ τ
  source_le j := (hτ j).trans (w.source_le (τ j))
  target_le j := (hτ j).trans (w.target_le (τ j))
  homotopy := by
    have h := w.homotopy.compLeft (e := cechRefineR φ τ hτ)
    change TwoTermHomotopy
      (((cechRefineR φ τ hτ).comp (cechRefineR φ w.targetIndex w.target_le)).comp
        (N.toC.comp f))
      (((cechRefineR φ τ hτ).comp (cechRefineR φ w.sourceIndex w.source_le)).comp M.toC) at h
    rw [cechRefineR_comp_actual, cechRefineR_comp_actual] at h
    exact h

/-- Two geometric lift certificates force homotopy of the finite chain maps.
This simultaneously removes all common-cover and refinement-index choices. -/
theorem CurveCoverComparisonWitness.unique {f g : TwoTermHom M.d N.d}
    (a : CurveCoverComparisonWitness L φ M N f)
    (b : CurveCoverComparisonWitness L φ M N g) :
    Nonempty (TwoTermHomotopy f g) := by
  let 𝔚 := affineCommonRefinement a.cover b.cover
  let a' := a.refine (𝔚 := 𝔚) Prod.fst (fun _ => inf_le_left)
  let b' := b.refine (𝔚 := 𝔚) Prod.snd (fun _ => inf_le_right)
  let q := (cechRefineR φ a'.targetIndex a'.target_le).comp N.toC
  have hq : IsQuasiIso q :=
    (quasicoherentCechRefineR_isQuasiIso L φ a'.targetIndex a'.target_le).comp N.quasiIso
  apply homotopy_of_comp_homotopy hq f g
  exact a'.homotopy.trans
    ((coverRefinementHomotopy φ a'.sourceIndex b'.sourceIndex a'.source_le b'.source_le).compRight.trans
      (b'.homotopy.symm.trans
        (coverRefinementHomotopy φ b'.targetIndex a'.targetIndex b'.target_le a'.target_le).compRight))

/-- Geometric lift certificates compose on the intersection of their actual
common covers. The middle-index discrepancy is the literal Čech homotopy. -/
def CurveCoverComparisonWitness.comp {f : TwoTermHom M.d N.d} {g : TwoTermHom N.d T.d}
    (b : CurveCoverComparisonWitness L φ N T g)
    (a : CurveCoverComparisonWitness L φ M N f) :
    CurveCoverComparisonWitness L φ M T (g.comp f) := by
  let 𝔚 := affineCommonRefinement a.cover b.cover
  let a' := a.refine (𝔚 := 𝔚) Prod.fst (fun _ => inf_le_left)
  let b' := b.refine (𝔚 := 𝔚) Prod.snd (fun _ => inf_le_right)
  exact
    { cover := 𝔚
      sourceIndex := a'.sourceIndex
      targetIndex := b'.targetIndex
      source_le := a'.source_le
      target_le := b'.target_le
      homotopy := b'.homotopy.compRight.trans
        ((coverRefinementHomotopy φ b'.sourceIndex a'.targetIndex
          b'.source_le a'.target_le).compRight.trans a'.homotopy) }

/-- The finite identity itself has a geometric certificate. -/
def CurveCoverComparisonWitness.refl :
    CurveCoverComparisonWitness L φ M M (TwoTermHom.id M.d) where
  cover := 𝔘
  sourceIndex := id
  targetIndex := id
  source_le _ := le_rfl
  target_le _ := le_rfl
  homotopy := TwoTermHomotopy.refl _

variable (L φ M N T)

/-- The canonical common-cover comparison retains exactly the two original
finite projective complexes, and lifts actual restriction on their product cover. -/
def curveCoverModelComparison : TwoTermHom M.d N.d :=
  modelComparisonAlong M
    (curveRefineModel L φ N (𝔚 := affineCommonRefinement 𝔘 𝔙)
      Prod.snd (fun _ => inf_le_right))
    (cechRefineR φ (𝔙 := affineCommonRefinement 𝔘 𝔙) Prod.fst (fun _ => inf_le_left))

/-- Its certificate is the finite-projective lift's actual chain homotopy. -/
def curveCoverModelComparison_witness :
    CurveCoverComparisonWitness L φ M N (curveCoverModelComparison L φ M N) where
  cover := affineCommonRefinement 𝔘 𝔙
  sourceIndex := Prod.fst
  targetIndex := Prod.snd
  source_le _ := inf_le_left
  target_le _ := inf_le_right
  homotopy := modelComparisonAlong_homotopy M
    (curveRefineModel L φ N (𝔚 := affineCommonRefinement 𝔘 𝔙)
      Prod.snd (fun _ => inf_le_right))
    (cechRefineR φ (𝔘 := 𝔘) (𝔙 := affineCommonRefinement 𝔘 𝔙)
      Prod.fst (fun _ => inf_le_left))

/-- The comparison is an actual integral quasi-isomorphism, including torsion. -/
theorem curveCoverModelComparison_isQuasiIso :
    IsQuasiIso (curveCoverModelComparison L φ M N) :=
  modelComparisonAlong_isQuasiIso M
    (curveRefineModel L φ N (𝔚 := affineCommonRefinement 𝔘 𝔙)
      Prod.snd (fun _ => inf_le_right))
    (cechRefineR φ (𝔘 := 𝔘) (𝔙 := affineCommonRefinement 𝔘 𝔙)
      Prod.fst (fun _ => inf_le_left))
    (quasicoherentCechRefineR_isQuasiIso L φ (𝔘 := 𝔘)
      (𝔙 := affineCommonRefinement 𝔘 𝔙) Prod.fst (fun _ => inf_le_left))

/-- Any comparison lifting the same actual restrictions gives the same homotopy class. -/
theorem curveCoverModelComparison_unique (f : TwoTermHom M.d N.d)
    (w : CurveCoverComparisonWitness L φ M N f) :
    Nonempty (TwoTermHomotopy f (curveCoverModelComparison L φ M N)) :=
  w.unique (curveCoverModelComparison_witness L φ M N)

/-- Three-cover transitivity is proved before passing to determinant lines. -/
theorem curveCoverModelComparison_comp :
    Nonempty (TwoTermHomotopy
      ((curveCoverModelComparison L φ N T).comp (curveCoverModelComparison L φ M N))
      (curveCoverModelComparison L φ M T)) :=
  curveCoverModelComparison_unique L φ M T _
    ((curveCoverModelComparison_witness L φ N T).comp
      (curveCoverModelComparison_witness L φ M N))

theorem curveCoverModelComparison_id :
    Nonempty (TwoTermHomotopy (TwoTermHom.id M.d) (curveCoverModelComparison L φ M M)) :=
  curveCoverModelComparison_unique L φ M M _ CurveCoverComparisonWitness.refl

section Determinants
variable {K : Type v} [Field K] [Algebra R K] [FaithfulSMul R K]
  (p0 : IntegralDeterminantData R K M.P0) (p1 : IntegralDeterminantData R K M.P1)
  (q0 : IntegralDeterminantData R K N.P0) (q1 : IntegralDeterminantData R K N.P1)
  (s0 : IntegralDeterminantData R K T.P0) (s1 : IntegralDeterminantData R K T.P1)

/-- Integral line comparison of the two original finite complexes. -/
def curveCoverModelDeterminant :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R] LambdaLine q0.lattice q1.lattice :=
  twoTermDetTransport p0 p1 q0 q1 (curveCoverModelComparison L φ M N)
    (curveCoverModelComparison_isQuasiIso L φ M N)

theorem curveCoverModelDeterminant_unique (f : TwoTermHom M.d N.d) (hf : IsQuasiIso f)
    (w : CurveCoverComparisonWitness L φ M N f) :
    twoTermDetTransport p0 p1 q0 q1 f hf = curveCoverModelDeterminant L φ M N p0 p1 q0 q1 := by
  obtain ⟨h⟩ := curveCoverModelComparison_unique L φ M N f w
  exact (twoTermDetTransport_homotopy p0 p1 q0 q1 h hf
    (curveCoverModelComparison_isQuasiIso L φ M N)).symm

theorem curveCoverModelDeterminant_comp :
    (curveCoverModelDeterminant L φ M N p0 p1 q0 q1).trans
      (curveCoverModelDeterminant L φ N T q0 q1 s0 s1) =
        curveCoverModelDeterminant L φ M T p0 p1 s0 s1 := by
  obtain ⟨h⟩ := curveCoverModelComparison_comp L φ M N T
  unfold curveCoverModelDeterminant
  rw [← twoTermDetTransport_comp p0 p1 q0 q1 s0 s1]
  exact (twoTermDetTransport_homotopy p0 p1 s0 s1 h
    ((curveCoverModelComparison_isQuasiIso L φ N T).comp
      (curveCoverModelComparison_isQuasiIso L φ M N))
    (curveCoverModelComparison_isQuasiIso L φ M T)).symm

theorem curveCoverModelDeterminant_id :
    curveCoverModelDeterminant L φ M M p0 p1 p0 p1 = LinearEquiv.refl R _ := by
  obtain ⟨h⟩ := curveCoverModelComparison_id L φ M
  exact (twoTermDetTransport_homotopy p0 p1 p0 p1 h (isQuasiIso_id M.d)
    (curveCoverModelComparison_isQuasiIso L φ M M)).trans (twoTermDetTransport_id p0 p1 M.d)

end Determinants
end ArithCoh.SerreLambda
