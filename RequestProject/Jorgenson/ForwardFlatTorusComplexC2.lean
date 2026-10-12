module

public import RequestProject.Jorgenson.ForwardFlatTorusPeriodCell
public import RequestProject.Jorgenson.ForwardFlatTorusSmoothGraph

/-! Ordinary first and second derivatives of actual functions on the original
complex-period quotient, taken on its literal complex-plane covering map. -/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Coordinates on the genuine complex covering plane, followed by its quotient. -/
def flatComplexCoverPoint (a b : ℝ) (hb : b ≠ 0) (x y : ℝ) :
    ℂ ⧸ flatComplexPeriodLattice a b hb :=
  QuotientAddGroup.mk (flatPeriodCoordinate a b (x, y))

theorem flatComplexQuotientHomeomorph_symm_vec (a b : ℝ) (hb : b ≠ 0) (x y : ℝ) :
    (flatComplexQuotientHomeomorph a b hb).symm ![(x : UnitAddCircle), (y : UnitAddCircle)] =
      flatComplexCoverPoint a b hb x y := by
  apply (flatComplexQuotientHomeomorph a b hb).injective
  rw [Homeomorph.apply_symm_apply]
  change ![(x : UnitAddCircle), (y : UnitAddCircle)] =
    flatComplexCoordinatesHom a b hb (flatPeriodCoordinate a b (x, y))
  have h := flatComplexCoordinates_period_map a b hb ![x, y]
  have hc : flatUnitProjection ![x, y] = ![(x : UnitAddCircle), (y : UnitAddCircle)] := by
    funext i
    fin_cases i <;> rfl
  rw [hc] at h
  exact h.symm

/-- Actual continuous pullback from the complex quotient to its Fourier coordinates. -/
def flatComplexContinuousToTorus (a b : ℝ) (hb : b ≠ 0)
    (f : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)) : C(UnitAddTorus (Fin 2), ℂ) :=
  f.comp ⟨(flatComplexQuotientHomeomorph a b hb).symm,
    (flatComplexQuotientHomeomorph a b hb).symm.continuous⟩

theorem flatComplexContinuousToTorus_vec (a b : ℝ) (hb : b ≠ 0)
    (f : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)) (x y : ℝ) :
    flatComplexContinuousToTorus a b hb f ![(x : UnitAddCircle), (y : UnitAddCircle)] =
      f (flatComplexCoverPoint a b hb x y) := by
  change f ((flatComplexQuotientHomeomorph a b hb).symm _) = _
  rw [flatComplexQuotientHomeomorph_symm_vec]

/-- These are literal real derivatives on the original complex covering plane.
The two directions are the proved periods 1 and a+ib. -/
structure FlatComplexC2Derivatives (a b : ℝ) (hb : b ≠ 0)
    (f : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)) where
  dx : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)
  dy : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)
  dxx : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)
  dxy : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)
  dyy : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)
  has_dx : ∀ y x : ℝ, HasDerivAt (fun t : ℝ => f (flatComplexCoverPoint a b hb t y))
    (dx (flatComplexCoverPoint a b hb x y)) x
  has_dy : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => f (flatComplexCoverPoint a b hb x t))
    (dy (flatComplexCoverPoint a b hb x y)) y
  has_dxx : ∀ y x : ℝ, HasDerivAt (fun t : ℝ => dx (flatComplexCoverPoint a b hb t y))
    (dxx (flatComplexCoverPoint a b hb x y)) x
  has_dxy : ∀ y x : ℝ, HasDerivAt (fun t : ℝ => dy (flatComplexCoverPoint a b hb t y))
    (dxy (flatComplexCoverPoint a b hb x y)) x
  has_dyy : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => dy (flatComplexCoverPoint a b hb x t))
    (dyy (flatComplexCoverPoint a b hb x y)) y

theorem flatComplexPartial0_transfer (a b : ℝ) (hb : b ≠ 0)
    (f g : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ))
    (h : ∀ y x : ℝ, HasDerivAt (fun t : ℝ => f (flatComplexCoverPoint a b hb t y))
      (g (flatComplexCoverPoint a b hb x y)) x) :
    FlatTorusHasPartial0 (flatComplexContinuousToTorus a b hb f)
      (flatComplexContinuousToTorus a b hb g) := by
  intro y x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective y
  simpa only [flatComplexContinuousToTorus_vec] using h s x

theorem flatComplexPartial1_transfer (a b : ℝ) (hb : b ≠ 0)
    (f g : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ))
    (h : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => f (flatComplexCoverPoint a b hb x t))
      (g (flatComplexCoverPoint a b hb x y)) y) :
    FlatTorusHasPartial1 (flatComplexContinuousToTorus a b hb f)
      (flatComplexContinuousToTorus a b hb g) := by
  intro x y
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  simpa only [flatComplexContinuousToTorus_vec] using h s y

/-- The coordinate C2 data are produced from actual original-cover derivatives. -/
def FlatComplexC2Derivatives.toTorus {a b : ℝ} {hb : b ≠ 0}
    {f : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)} (D : FlatComplexC2Derivatives a b hb f) :
    FlatTorusC2Derivatives (flatComplexContinuousToTorus a b hb f) where
  dx := flatComplexContinuousToTorus a b hb D.dx
  dy := flatComplexContinuousToTorus a b hb D.dy
  dxx := flatComplexContinuousToTorus a b hb D.dxx
  dxy := flatComplexContinuousToTorus a b hb D.dxy
  dyy := flatComplexContinuousToTorus a b hb D.dyy
  has_dx := flatComplexPartial0_transfer a b hb f D.dx D.has_dx
  has_dy := flatComplexPartial1_transfer a b hb f D.dy D.has_dy
  has_dxx := flatComplexPartial0_transfer a b hb D.dx D.dxx D.has_dxx
  has_dxy := flatComplexPartial0_transfer a b hb D.dy D.dxy D.has_dxy
  has_dyy := flatComplexPartial1_transfer a b hb D.dy D.dyy D.has_dyy

/-- The inverse Gram coefficients of the actual Euclidean period metric. -/
def flatComplexC2Laplacian {a b : ℝ} {hb : b ≠ 0}
    {f : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)} (D : FlatComplexC2Derivatives a b hb f) :
    C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ) :=
  (-((b : ℂ) ^ 2)⁻¹) •
    ((((a : ℂ) ^ 2 + (b : ℂ) ^ 2) • D.dxx - (2 * (a : ℂ)) • D.dxy) + D.dyy)

theorem flatComplexC2Laplacian_toTorus {a b : ℝ} {hb : b ≠ 0}
    {f : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)} (D : FlatComplexC2Derivatives a b hb f) :
    flatComplexContinuousToTorus a b hb (flatComplexC2Laplacian D) =
      flatTorusC2Laplacian a b D.toTorus := by
  ext z
  rfl

/-- At every actual covering-plane point this is the literal differential expression. -/
theorem flatComplexC2Laplacian_cover {a b : ℝ} {hb : b ≠ 0}
    {f : C(ℂ ⧸ flatComplexPeriodLattice a b hb, ℂ)} (D : FlatComplexC2Derivatives a b hb f)
    (x y : ℝ) :
    flatTorusLaplacian a b (fun s t => f (flatComplexCoverPoint a b hb s t)) x y =
      flatComplexC2Laplacian D (flatComplexCoverPoint a b hb x y) := by
  have hf : flatTorusPullback (flatComplexContinuousToTorus a b hb f) =
      (fun s t => f (flatComplexCoverPoint a b hb s t)) := by
    funext s t
    rw [flatTorusPullback_eq_vec, flatComplexContinuousToTorus_vec]
  rw [← hf, flatTorusC2Laplacian_pullback a b D.toTorus,
    ← flatComplexC2Laplacian_toTorus D, flatComplexContinuousToTorus_vec]

end ArithCoh.Jorgenson.ForwardFlatTorus
