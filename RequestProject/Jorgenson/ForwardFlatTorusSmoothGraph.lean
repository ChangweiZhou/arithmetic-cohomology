module

public import RequestProject.Jorgenson.ForwardFlatTorusFourierDerivatives
public import RequestProject.Jorgenson.ForwardFlatTorusClosedLaplacian

/-! Actual C2 coordinate derivatives map into the previously constructed
closed differential graph. All derivative hypotheses below are ordinary
real HasDerivAt equations on actual circle slices, not spectral data. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance flatSmoothGraphMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance flatSmoothGraphProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev FlatTorusHasPartial0 (f g : C(UnitAddTorus (Fin 2), ℂ)) : Prop :=
  ∀ y : UnitAddCircle, ∀ x : ℝ,
    HasDerivAt (fun z : ℝ => f ![(z : UnitAddCircle), y])
      (g ![(x : UnitAddCircle), y]) x

abbrev FlatTorusHasPartial1 (f g : C(UnitAddTorus (Fin 2), ℂ)) : Prop :=
  ∀ x : UnitAddCircle, ∀ y : ℝ,
    HasDerivAt (fun z : ℝ => f ![x, (z : UnitAddCircle)])
      (g ![x, (y : UnitAddCircle)]) y

/-- The ordinary continuous first and second coordinate derivatives. -/
structure FlatTorusC2Derivatives (f : C(UnitAddTorus (Fin 2), ℂ)) where
  dx : C(UnitAddTorus (Fin 2), ℂ)
  dy : C(UnitAddTorus (Fin 2), ℂ)
  dxx : C(UnitAddTorus (Fin 2), ℂ)
  dxy : C(UnitAddTorus (Fin 2), ℂ)
  dyy : C(UnitAddTorus (Fin 2), ℂ)
  has_dx : FlatTorusHasPartial0 f dx
  has_dy : FlatTorusHasPartial1 f dy
  has_dxx : FlatTorusHasPartial0 dx dxx
  has_dxy : FlatTorusHasPartial0 dy dxy
  has_dyy : FlatTorusHasPartial1 dy dyy

/-- The continuous differential value constructed from actual derivatives. -/
def flatTorusC2Laplacian (a b : ℝ) {f : C(UnitAddTorus (Fin 2), ℂ)}
    (D : FlatTorusC2Derivatives f) : C(UnitAddTorus (Fin 2), ℂ) :=
  (-((b : ℂ) ^ 2)⁻¹) •
    ((((a : ℂ) ^ 2 + (b : ℂ) ^ 2) • D.dxx - (2 * (a : ℂ)) • D.dxy) + D.dyy)

theorem flatTorusPullback_eq_vec (f : UnitAddTorus (Fin 2) → ℂ) (x y : ℝ) :
    flatTorusPullback f x y = f ![(x : UnitAddCircle), (y : UnitAddCircle)] := by
  unfold flatTorusPullback
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The constructed value is the literal real-coordinate differential expression. -/
theorem flatTorusC2Laplacian_pullback (a b : ℝ)
    {f : C(UnitAddTorus (Fin 2), ℂ)} (D : FlatTorusC2Derivatives f) (x y : ℝ) :
    flatTorusLaplacian a b (flatTorusPullback f) x y =
      flatTorusC2Laplacian a b D ![(x : UnitAddCircle), (y : UnitAddCircle)] := by
  have hx (s t : ℝ) : deriv (fun r : ℝ => f ![(r : UnitAddCircle), (t : UnitAddCircle)]) s =
      D.dx ![(s : UnitAddCircle), (t : UnitAddCircle)] := (D.has_dx _ _).deriv
  have hy (s t : ℝ) : deriv (fun r : ℝ => f ![(s : UnitAddCircle), (r : UnitAddCircle)]) t =
      D.dy ![(s : UnitAddCircle), (t : UnitAddCircle)] := (D.has_dy _ _).deriv
  unfold flatTorusLaplacian
  simp_rw [flatTorusPullback_eq_vec, hx, hy]
  rw [(D.has_dxx _ _).deriv, (D.has_dxy _ _).deriv, (D.has_dyy _ _).deriv]
  rfl

/-- At every quotient point this is the original representative-defined value. -/
theorem flatTorusC2Laplacian_eq_differentialValue (a b : ℝ)
    {f : C(UnitAddTorus (Fin 2), ℂ)} (D : FlatTorusC2Derivatives f)
    (z : UnitAddTorus (Fin 2)) :
    flatTorusDifferentialValue a b f z = flatTorusC2Laplacian a b D z := by
  unfold flatTorusDifferentialValue
  rw [flatTorusC2Laplacian_pullback a b D]
  congr 1
  funext i
  fin_cases i <;> simp [flatTorusRealLift_spec]

theorem flatTorus_fourierCoeff_eq_inner (f : C(UnitAddTorus (Fin 2), ℂ))
    (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff f k =
      inner ℂ (UnitAddTorus.mFourierLp 2 k) (ContinuousMap.toLp 2 volume ℂ f) := by
  rw [← UnitAddTorus.mFourierCoeff_toLp, ← UnitAddTorus.mFourierBasis_repr,
    HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis]

private theorem coeff_smul (c : ℂ) (f : C(UnitAddTorus (Fin 2), ℂ)) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (c • f) k = c * UnitAddTorus.mFourierCoeff f k := by
  rw [flatTorus_fourierCoeff_eq_inner, flatTorus_fourierCoeff_eq_inner]
  simp only [map_smul, inner_smul_right]

private theorem coeff_add (f g : C(UnitAddTorus (Fin 2), ℂ)) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (f + g) k =
      UnitAddTorus.mFourierCoeff f k + UnitAddTorus.mFourierCoeff g k := by
  rw [flatTorus_fourierCoeff_eq_inner, flatTorus_fourierCoeff_eq_inner,
    flatTorus_fourierCoeff_eq_inner]
  simp only [map_add, inner_add_right]

private theorem coeff_sub (f g : C(UnitAddTorus (Fin 2), ℂ)) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (f - g) k =
      UnitAddTorus.mFourierCoeff f k - UnitAddTorus.mFourierCoeff g k := by
  rw [flatTorus_fourierCoeff_eq_inner, flatTorus_fourierCoeff_eq_inner,
    flatTorus_fourierCoeff_eq_inner]
  simp only [map_sub, inner_sub_right]

/-- The multiplier is derived for every actual C2 coordinate function. -/
theorem flatTorusC2Laplacian_fourierCoeff (a b : ℝ)
    {f : C(UnitAddTorus (Fin 2), ℂ)} (D : FlatTorusC2Derivatives f) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (flatTorusC2Laplacian a b D) k =
      (flatTorusEigenvalue a b (k 0) (k 1) : ℂ) * UnitAddTorus.mFourierCoeff f k := by
  simp only [flatTorusC2Laplacian, coeff_smul, coeff_add, coeff_sub]
  rw [flatTorus_fourierCoeff_partial0 D.dx D.dxx D.has_dxx,
    flatTorus_fourierCoeff_partial0 f D.dx D.has_dx,
    flatTorus_fourierCoeff_partial0 D.dy D.dxy D.has_dxy,
    flatTorus_fourierCoeff_partial1 D.dy D.dyy D.has_dyy,
    flatTorus_fourierCoeff_partial1 f D.dy D.has_dy]
  unfold flatTorusEigenvalue
  push_cast
  ring_nf
  simp [Complex.I_sq] <;> ring

/-- Actual C2 differential pairs belong to the actual finite-core closure. -/
theorem flatTorusC2Laplacian_mem_closed_graph (a b : ℝ)
    {f : C(UnitAddTorus (Fin 2), ℂ)} (D : FlatTorusC2Derivatives f) :
    (ContinuousMap.toLp 2 volume ℂ f,
      ContinuousMap.toLp 2 volume ℂ (flatTorusC2Laplacian a b D)) ∈
      (flatTorusClosedLaplacian a b).graph := by
  rw [flatTorusClosedLaplacian_mem_graph]
  intro k
  rw [← flatTorus_fourierCoeff_eq_inner, ← flatTorus_fourierCoeff_eq_inner]
  exact flatTorusC2Laplacian_fourierCoeff a b D k

end ArithCoh.Jorgenson.ForwardFlatTorus
