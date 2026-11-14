module

public import RequestProject.Jorgenson.ForwardFlatTorusComplexC2

/-! Actual inverse transfer: genuine torus derivatives produce ordinary
first and second derivatives on the original complex covering plane. -/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

def flatTorusContinuousToComplex (a b : ℝ) (hb : b ≠ 0)
    (f : C(UnitAddTorus (Fin 2), ℂ)) : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ) :=
  f.comp ⟨flatComplexQuotientHomeomorph a b hb,
    (flatComplexQuotientHomeomorph a b hb).continuous⟩

theorem flatComplexQuotientHomeomorph_coverPoint (a b : ℝ) (hb : b ≠ 0) (x y : ℝ) :
    flatComplexQuotientHomeomorph a b hb (flatComplexCoverPoint a b hb x y) =
      ![(x : UnitAddCircle), (y : UnitAddCircle)] := by
  rw [← flatComplexQuotientHomeomorph_symm_vec, Homeomorph.apply_symm_apply]

theorem flatTorusContinuousToComplex_cover (a b : ℝ) (hb : b ≠ 0)
    (f : C(UnitAddTorus (Fin 2), ℂ)) (x y : ℝ) :
    flatTorusContinuousToComplex a b hb f (flatComplexCoverPoint a b hb x y) =
      f ![(x : UnitAddCircle), (y : UnitAddCircle)] := by
  change f (flatComplexQuotientHomeomorph a b hb (flatComplexCoverPoint a b hb x y)) = _
  rw [flatComplexQuotientHomeomorph_coverPoint]

theorem flatComplexContinuousToTorus_inverse (a b : ℝ) (hb : b ≠ 0)
    (f : C(UnitAddTorus (Fin 2), ℂ)) :
    flatComplexContinuousToTorus a b hb (flatTorusContinuousToComplex a b hb f) = f := by
  ext z
  change f ((flatComplexQuotientHomeomorph a b hb)
    ((flatComplexQuotientHomeomorph a b hb).symm z)) = f z
  rw [Homeomorph.apply_symm_apply]

theorem flatTorusContinuousToComplex_inverse (a b : ℝ) (hb : b ≠ 0)
    (f : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)) :
    flatTorusContinuousToComplex a b hb (flatComplexContinuousToTorus a b hb f) = f := by
  ext z
  change f ((flatComplexQuotientHomeomorph a b hb).symm
    ((flatComplexQuotientHomeomorph a b hb) z)) = f z
  rw [Homeomorph.symm_apply_apply]

/-- Original-cover derivatives are constructed, rather than supplied as a correspondence. -/
def FlatTorusC2Derivatives.toComplex {f : C(UnitAddTorus (Fin 2), ℂ)}
    (D : FlatTorusC2Derivatives f) (a b : ℝ) (hb : b ≠ 0) :
    FlatComplexC2Derivatives a b hb (flatTorusContinuousToComplex a b hb f) where
  dx := flatTorusContinuousToComplex a b hb D.dx
  dy := flatTorusContinuousToComplex a b hb D.dy
  dxx := flatTorusContinuousToComplex a b hb D.dxx
  dxy := flatTorusContinuousToComplex a b hb D.dxy
  dyy := flatTorusContinuousToComplex a b hb D.dyy
  has_dx := by
    intro y x
    simpa only [flatTorusContinuousToComplex_cover] using D.has_dx (y : UnitAddCircle) x
  has_dy := by
    intro x y
    simpa only [flatTorusContinuousToComplex_cover] using D.has_dy (x : UnitAddCircle) y
  has_dxx := by
    intro y x
    simpa only [flatTorusContinuousToComplex_cover] using D.has_dxx (y : UnitAddCircle) x
  has_dxy := by
    intro y x
    simpa only [flatTorusContinuousToComplex_cover] using D.has_dxy (y : UnitAddCircle) x
  has_dyy := by
    intro x y
    simpa only [flatTorusContinuousToComplex_cover] using D.has_dyy (x : UnitAddCircle) y

theorem flatComplexC2Laplacian_of_torus {f : C(UnitAddTorus (Fin 2), ℂ)}
    (D : FlatTorusC2Derivatives f) (a b : ℝ) (hb : b ≠ 0) :
    flatComplexC2Laplacian (D.toComplex a b hb) =
      flatTorusContinuousToComplex a b hb (flatTorusC2Laplacian a b D) := by
  ext z
  rfl

end ArithCoh.Jorgenson.ForwardFlatTorus
