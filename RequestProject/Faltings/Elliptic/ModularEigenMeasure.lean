module

public import RequestProject.Faltings.Elliptic.ModularEigen
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# `dx dy / b` on a fundamental parallelogram and orthonormality of `φ_{n,m}` (row E06, M20a)

For `τ = a + ib` with `b > 0`, the real-linear period map `L(s + it) = s + tτ` has determinant
`b`, so for every `g`,
`(1/b) ∫_{P} g(x + iy) dx dy = ∫_{(0,1]²} g(s + tτ) ds dt`
over the fundamental parallelogram `P = L((0,1]²)` of `⟨1, τ⟩`
(`faltingsElliptic_integral_parallelogram`). Consequently the `φ_{n,m}` are orthonormal in
`L²(P, dx dy/b)` (`faltingsEllipticEigenfunction_orthonormal`), and `dx dy/b` on `X` corresponds
to the Haar probability measure in the coordinates of `ModularEigen.lean`.
-/

@[expose] public noncomputable section

open Complex MeasureTheory
open scoped Real ComplexConjugate

namespace ArithCoh.Faltings.Elliptic

/-- The real-linear period map `s + it ↦ s + tτ`. -/
def faltingsEllipticPeriodMap (τ : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (1 : ℂ) + imCLM.smulRight τ

theorem faltingsEllipticPeriodMap_apply (τ w : ℂ) :
    faltingsEllipticPeriodMap τ w = (w.re : ℂ) + (w.im : ℂ) * τ := by
  simp [faltingsEllipticPeriodMap, Complex.real_smul]

/-- The unit square `(0,1] + i(0,1]`. -/
def faltingsEllipticUnitSquare : Set ℂ :=
  Complex.measurableEquivPi.symm '' Set.univ.pi fun _ : Fin 2 => Set.Ioc (0 : ℝ) 1

/-- The fundamental parallelogram `{s + tτ : s, t ∈ (0, 1]}` of `⟨1, τ⟩`. -/
def faltingsEllipticParallelogram (τ : ℂ) : Set ℂ :=
  faltingsEllipticPeriodMap τ '' faltingsEllipticUnitSquare

theorem faltingsEllipticPeriodMap_injective {τ : ℂ} (hτ : τ.im ≠ 0) :
    Function.Injective (faltingsEllipticPeriodMap τ) := by
  intro w w' h
  rw [faltingsEllipticPeriodMap_apply, faltingsEllipticPeriodMap_apply] at h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, zero_add, add_re, mul_re,
    sub_zero] at him hre
  have h1 : w.im = w'.im := by
    have := mul_right_cancel₀ hτ (by linarith : w.im * τ.im = w'.im * τ.im)
    exact this
  have h2 : w.re = w'.re := by rw [h1] at hre; linarith
  exact Complex.ext h2 h1

theorem faltingsEllipticPeriodMap_det (τ : ℂ) : (faltingsEllipticPeriodMap τ).det = τ.im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    faltingsEllipticPeriodMap_apply]

theorem faltingsEllipticUnitSquare_measurableSet : MeasurableSet faltingsEllipticUnitSquare := by
  unfold faltingsEllipticUnitSquare
  rw [MeasurableEquiv.image_symm]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).preimage
    Complex.measurableEquivPi.measurable

/-- **Change of variables**: `(1/b) ∫_P g dx dy = ∫_{(0,1]²} g(s + tτ) ds dt`. -/
theorem faltingsElliptic_integral_parallelogram {τ : ℂ} (hτ : 0 < τ.im) (g : ℂ → ℂ) :
    (1 / τ.im) • ∫ z in faltingsEllipticParallelogram τ, g z =
      ∫ x, g ((x 0 : ℂ) + (x 1 : ℂ) * τ) ∂(ArithCoh.Theta.cubeMeasure (Fin 2)) := by
  unfold faltingsEllipticParallelogram
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume
    faltingsEllipticUnitSquare_measurableSet
    (fun x _ => (faltingsEllipticPeriodMap τ).hasFDerivAt.hasFDerivWithinAt)
    (faltingsEllipticPeriodMap_injective hτ.ne').injOn g]
  rw [faltingsEllipticPeriodMap_det, abs_of_pos hτ, integral_smul, smul_smul,
    one_div_mul_cancel hτ.ne', one_smul]
  unfold faltingsEllipticUnitSquare
  rw [(MeasurePreserving.symm Complex.measurableEquivPi
    Complex.volume_preserving_equiv_pi).setIntegral_image_emb
    Complex.measurableEquivPi.symm.measurableEmbedding _ _]
  rw [volume_pi, Measure.restrict_pi_pi]
  congr 1
  funext x
  rw [faltingsEllipticPeriodMap_apply, Complex.measurableEquivPi_symm_apply]
  simp

/-- **Orthonormality** of `φ_{n,m}` in `L²(P, dx dy / b)`. -/
theorem faltingsEllipticEigenfunction_orthonormal {τ : ℂ} (hτ : 0 < τ.im) (n m n' m' : ℤ) :
    (1 / τ.im) • ∫ z in faltingsEllipticParallelogram τ,
        faltingsEllipticEigenfunction τ n m z * conj (faltingsEllipticEigenfunction τ n' m' z) =
      if n = n' ∧ m = m' then 1 else 0 := by
  rw [faltingsElliptic_integral_parallelogram hτ]
  have hint : (fun x : Fin 2 → ℝ =>
      faltingsEllipticEigenfunction τ n m ((x 0 : ℂ) + (x 1 : ℂ) * τ) *
        conj (faltingsEllipticEigenfunction τ n' m' ((x 0 : ℂ) + (x 1 : ℂ) * τ))) =
      ArithCoh.Theta.fourierChar ![m - m', n - n'] := by
    funext x
    rw [faltingsEllipticEigenfunction_real_add hτ.ne', faltingsEllipticEigenfunction_real_add
      hτ.ne', ← Complex.exp_conj, ← Complex.exp_add]
    unfold ArithCoh.Theta.fourierChar
    congr 1
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  rw [hint, ArithCoh.Theta.integral_fourierChar]
  congr 1
  apply propext
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      sub_eq_zero] at h0 h1
    exact ⟨h1, h0⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    fin_cases i <;> simp

/-! ### Comparison with the Haar measure of `(ℝ/ℤ)²` -/

/-- The Haar probability measure on `(ℝ/ℤ)²` (the measure of `faltingsEllipticEigenBasis`). -/
abbrev faltingsEllipticTorusMeasure : Measure (UnitAddTorus (Fin 2)) :=
  Measure.pi fun _ : Fin 2 => (AddCircle.haarAddCircle : Measure UnitAddCircle)

theorem faltingsElliptic_measurePreserving_mk :
    MeasurePreserving (fun x : ℝ => (x : UnitAddCircle)) (volume.restrict (Set.Ioc 0 1))
      (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have h := UnitAddCircle.measurePreserving_mk 0
  rw [zero_add, AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at h
  exact h

theorem faltingsElliptic_measurePreserving_cube :
    MeasurePreserving (fun (x : Fin 2 → ℝ) (i : Fin 2) => (x i : UnitAddCircle))
      (ArithCoh.Theta.cubeMeasure (Fin 2)) faltingsEllipticTorusMeasure :=
  measurePreserving_pi _ _ fun _ => faltingsElliptic_measurePreserving_mk

/-- `∫_{(0,1]²} f(s, t) ds dt = ∫_{(ℝ/ℤ)²} f` for `f` on the torus. -/
theorem faltingsElliptic_integral_cube_eq_torus (f : UnitAddTorus (Fin 2) → ℂ)
    (hf : AEStronglyMeasurable f faltingsEllipticTorusMeasure) :
    ∫ x, f (fun i => (x i : UnitAddCircle)) ∂(ArithCoh.Theta.cubeMeasure (Fin 2)) =
      ∫ y, f y ∂faltingsEllipticTorusMeasure := by
  have hmp := faltingsElliptic_measurePreserving_cube
  rw [← hmp.map_eq] at hf ⊢
  rw [integral_map hmp.measurable.aemeasurable hf]

/-- **`dx dy / b` on `X` is the Haar measure in the coordinates `faltingsEllipticTorusCoord`**:
for `f` on `(ℝ/ℤ)²`, `(1/b) ∫_P f(coord z) dx dy = ∫_{(ℝ/ℤ)²} f`. In particular pulling back
along the coordinates is an isometry `L²((ℝ/ℤ)²) → L²(P, dx dy/b)`, carrying the Hilbert basis
`faltingsEllipticEigenBasis` to the `φ_{n,m}`. -/
theorem faltingsElliptic_integral_parallelogram_eq_torus {τ : ℂ} (hτ : 0 < τ.im)
    (f : UnitAddTorus (Fin 2) → ℂ) (hf : AEStronglyMeasurable f faltingsEllipticTorusMeasure) :
    (1 / τ.im) • ∫ z in faltingsEllipticParallelogram τ, f (faltingsEllipticTorusCoord τ z) =
      ∫ y, f y ∂faltingsEllipticTorusMeasure := by
  rw [faltingsElliptic_integral_parallelogram hτ, ← faltingsElliptic_integral_cube_eq_torus f hf]
  congr 1
  funext x
  rw [faltingsEllipticTorusCoord_real_add hτ.ne']
  congr 1
  funext i
  fin_cases i <;> rfl

end ArithCoh.Faltings.Elliptic
