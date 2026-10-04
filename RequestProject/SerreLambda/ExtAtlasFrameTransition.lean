module

public import RequestProject.SerreLambda.ExtConormalFrameGenerators
public import RequestProject.SerreLambda.ExtConormalClassAlgebra
public import RequestProject.SerreLambda.NormalDeterminantComparison

/-! Actual equation matrices compute the transition of the existing global
conormal frames, hence the existing S5B inverse-determinant cocycle. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Geom

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c) [(immersionIdealSheaf i).IsQuasicoherent]

abbrev atlasConormalCover (j : A.ι) : X.Opens := i ⁻¹ᵁ A.U j

/-- Exactly the existing global conormal frames. -/
def atlasConormalCoordinates (j : A.ι) :
    ModuleRankFrameOn (immersionConormalSheaf i) (atlasConormalCover A j) c :=
  moduleRankFrameOfRestrictionIso (X := X) (F := immersionConormalSheaf i)
    (U := i ⁻¹ᵁ A.U j) (n := c) (A.globalConormalFrame j)

def atlasEquationIdealElement (j : A.ι) (b : Fin c) : A.ideal j :=
  atlasEquationKernel A j b

def atlasRestrictedIdealElement (j : A.ι) {V : Y.Opens} (h : V ≤ A.U j) (b : Fin c) :
    RingHom.ker (i.app V).hom := idealKernelCoeffMap i h (atlasEquationIdealElement A j b)

/-- Equation generators keep delta coordinates under actual restriction. -/
theorem atlasConormalCoordinates_equation_on (j : A.ι) {V : Y.Opens}
    (h : V ≤ A.U j) (b : Fin c) :
    (@ModuleRankFrameOn.e X (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) c
      (atlasConormalCoordinates A j)) (i ⁻¹ᵁ V) (i.preimage_mono h)
      (immersionConormalClassSection i V (atlasRestrictedIdealElement A j h b)) =
      Pi.single b 1 := by
  classical
  have hgen := globalConormalFrame_equation_coordinates A j b
  ext a
  have hr := @ModuleRankFrameOn.res X (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) c
    (atlasConormalCoordinates A j) (i ⁻¹ᵁ A.U j) (i ⁻¹ᵁ V)
    le_rfl (i.preimage_mono h)
    (immersionConormalClassSection i (A.U j) (atlasEquationIdealElement A j b)) a
  rw [← immersionConormalClassSection_restriction] at hr
  change _ = resO (i.preimage_mono h)
    ((@ModuleRankFrameOn.e X (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) c
      (atlasConormalCoordinates A j)) (i ⁻¹ᵁ A.U j) le_rfl
      (immersionConormalClassSection i (A.U j) (atlasEquationIdealElement A j b)) a) at hr
  conv_rhs at hr => dsimp only [atlasConormalCoordinates, atlasEquationIdealElement]
  rw [hgen] at hr
  have hdelta : resO (i.preimage_mono h)
      ((Pi.single b (1 : Γ(X, i ⁻¹ᵁ A.U j)) : Fin c → Γ(X, i ⁻¹ᵁ A.U j)) a) =
      (Pi.single b (1 : Γ(X, i ⁻¹ᵁ V)) : Fin c → Γ(X, i ⁻¹ᵁ V)) a := by
    by_cases hab : b = a <;> simp [Pi.single_apply, hab]
  exact hr.trans hdelta

/-- On a common affine refinement, the actual equation matrix gives the
actual conormal frame matrix, with the required transpose. -/
theorem atlasConormalFrameTransition_eq_matrix (j k : A.ι) {V : Y.Opens}
    (hj : V ≤ A.U j) (hk : V ≤ A.U k) (a : Matrix (Fin c) (Fin c) Γ(Y, V))
    (ha : ∀ b, atlasEquationFamilyOn A j hj b =
      ∑ d, a b d * atlasEquationFamilyOn A k hk d) :
    frameTransitionMatrix (atlasConormalCover A) (atlasConormalCoordinates A)
      k j (i ⁻¹ᵁ V) (i.preimage_mono hk) (i.preimage_mono hj) =
      a.transpose.map (i.app V).hom := by
  classical
  have hclass (b : Fin c) :
      immersionConormalClassSection i V (atlasRestrictedIdealElement A j hj b) =
      ∑ d, (i.app V).hom (a b d) •
        immersionConormalClassSection i V (atlasRestrictedIdealElement A k hk d) := by
    have hx : atlasRestrictedIdealElement A j hj b =
        ∑ d, a b d • atlasRestrictedIdealElement A k hk d := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] using ha b
    rw [hx, immersionConormalClassSection_sum_smul]
  ext r b
  rw [frameTransitionMatrix_apply]
  have hjb := (atlasConormalCoordinates_equation_on A j hj b)
  have hpre : ((@ModuleRankFrameOn.e X (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) c
      (atlasConormalCoordinates A j)) (i ⁻¹ᵁ V) (i.preimage_mono hj)).symm
      (Pi.single b 1) =
      immersionConormalClassSection i V (atlasRestrictedIdealElement A j hj b) := by
    exact (LinearEquiv.symm_apply_eq _).2 hjb.symm
  rw [hpre, hclass, map_sum]
  simp only [map_smul, atlasConormalCoordinates_equation_on, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply, Matrix.map_apply, Matrix.transpose_apply]
  simp

/-- The actual S5B inverse-determinant cocycle is the image of the
actual equation-change determinant, on each common affine refinement. -/
theorem atlasNormalDeterminantCocycle_equation_matrix (j k : A.ι) {V : Y.Opens}
    (hj : V ≤ A.U j) (hk : V ≤ A.U k) (a : Matrix (Fin c) (Fin c) Γ(Y, V))
    (ha : ∀ b, atlasEquationFamilyOn A j hj b =
      ∑ d, a b d * atlasEquationFamilyOn A k hk d) :
    resO (le_inf (i.preimage_mono hj) (i.preimage_mono hk))
      ((normalDeterminantCocycle (atlasConormalCover A) (atlasConormalCoordinates A)).transition j k) =
      (i.app V).hom a.det := by
  change resO _ (frameTransitionMatrix (atlasConormalCover A) (atlasConormalCoordinates A)
    k j _ inf_le_right inf_le_left).det = _
  rw [frameTransitionDet_res, atlasConormalFrameTransition_eq_matrix A j k hj hk a ha]
  simpa only [RingHom.mapMatrix_apply, Matrix.det_transpose] using
    ((i.app V).hom.map_det a.transpose).symm

end ArithCoh.SerreLambda
