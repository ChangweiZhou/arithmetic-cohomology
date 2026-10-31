import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Algebra.Module.ZLattice.Covolume

/-! # R08 (X01 core): real Jacobians and covolume under linear maps (worker wF2)

* `frrR08_covolume_smul`: `covol(L, a•μ) = a·covol(L, μ)`.
* `frrR08_covolume_comap_symm`: `covol(T L, μ) = |det T|·covol(L, μ)` for a linear automorphism `T`
  (`T L = ZLattice.comap ℝ L T⁻¹`).
* `frrR08MatrixMap A`: a `K`-matrix acting on `(K ⊗ ℝ)^r` (`Fin r → mixedSpace K`), and
  **`frrR08MatrixMap_det`**: `|det_ℝ| = |N_{K/ℚ}(det A)|`
  (`LinearMap.det_restrictScalars` in the integral basis).
-/
noncomputable section
open NumberField MeasureTheory Module
open scoped BigOperators Matrix

namespace ArithCoh.Deligne.FRR

section Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem frrR08_covolume_smul (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (a : ℝ) (ha : 0 < a) :
    ZLattice.covolume L (ENNReal.ofReal a • μ) = a * ZLattice.covolume L μ := by
  letI : Measure.IsAddHaarMeasure (ENNReal.ofReal a • μ) :=
    Measure.IsAddHaarMeasure.smul μ (ENNReal.ofReal_ne_zero_iff.mpr ha) ENNReal.ofReal_ne_top
  let b := Module.Free.chooseBasis ℤ L
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L (ENNReal.ofReal a • μ)
      (ZLattice.isAddFundamentalDomain b (ENNReal.ofReal a • μ)),
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal ha.le,
    ← ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ)]

/-- The image `T L` of a lattice under a linear automorphism has covolume `|det T| · covol L`. -/
theorem frrR08_covolume_comap_symm (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (T : E ≃L[ℝ] E) :
    ZLattice.covolume (ZLattice.comap ℝ L T.symm.toLinearMap) μ =
      |LinearMap.det (T.toLinearMap)| * ZLattice.covolume L μ := by
  have hdet : LinearMap.det (T.toLinearMap) ≠ 0 := by
    have := LinearEquiv.isUnit_det' T.toLinearEquiv
    exact this.ne_zero
  have hpos : 0 < |LinearMap.det (T.toLinearMap)| := abs_pos.mpr hdet
  letI : Measure.IsAddHaarMeasure (ENNReal.ofReal |LinearMap.det (T.toLinearMap)| • μ) :=
    Measure.IsAddHaarMeasure.smul μ (ENNReal.ofReal_ne_zero_iff.mpr hpos) ENNReal.ofReal_ne_top
  have hsymm : LinearMap.det (T.symm.toLinearMap) = (LinearMap.det (T.toLinearMap))⁻¹ := by
    have h1 : LinearMap.det (T.symm.toLinearMap) * LinearMap.det (T.toLinearMap) = 1 := by
      rw [← LinearMap.det_comp]
      have : (T.symm.toLinearMap : E →ₗ[ℝ] E) ∘ₗ T.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [this, LinearMap.det_id]
    exact eq_inv_of_mul_eq_one_left h1
  have hmp : MeasurePreserving T.symm μ (ENNReal.ofReal |LinearMap.det (T.toLinearMap)| • μ) := by
    refine ⟨T.symm.continuous.measurable, ?_⟩
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar μ
      (f := (T.symm.toLinearMap : E →ₗ[ℝ] E)) (by rw [hsymm]; exact inv_ne_zero hdet)
    rw [hsymm, inv_inv] at h
    exact h
  rw [ZLattice.covolume_comap L _ μ hmp, frrR08_covolume_smul L μ _ hpos]

end Measure

variable {K : Type*} [Field K] [NumberField K]

/-- `(K ⊗ ℝ)^r`, the mixed coordinate space of rank `r`. -/
abbrev frrR08MixedPi (K : Type*) [Field K] [NumberField K] (r : ℕ) :=
  Fin r → mixedEmbedding.mixedSpace K

/-- The real-linear map of a `K`-matrix acting on `(K ⊗ ℝ)^r`. -/
def frrR08MatrixMap {r : ℕ} (A : Matrix (Fin r) (Fin r) K) :
    frrR08MixedPi K r →ₗ[ℝ] frrR08MixedPi K r :=
  (Matrix.toLin' (A.map (mixedEmbedding K))).restrictScalars ℝ

theorem frrR08MatrixMap_apply {r : ℕ} (A : Matrix (Fin r) (Fin r) K) (x : frrR08MixedPi K r) :
    frrR08MatrixMap A x = (A.map (mixedEmbedding K)) *ᵥ x := rfl

/-- **Real Jacobian**: `|det_ℝ A| = |N_{K/ℚ}(det A)|`. -/
theorem frrR08MatrixMap_det {r : ℕ} (A : Matrix (Fin r) (Fin r) K) :
    |LinearMap.det (frrR08MatrixMap A)| = |((Algebra.norm ℚ A.det : ℚ) : ℝ)| := by
  classical
  let bQ := Pi.basis fun _ : Fin r => integralBasis K
  let bR := Pi.basis fun _ : Fin r => mixedEmbedding.latticeBasis K
  have hm : LinearMap.toMatrix bR bR (frrR08MatrixMap A) =
      (LinearMap.toMatrix bQ bQ ((Matrix.toLin' A).restrictScalars ℚ)).map
        (algebraMap ℚ ℝ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [LinearMap.toMatrix_apply', bR, bQ, Pi.basis_repr,
      Pi.basis_apply, frrR08MatrixMap, LinearMap.restrictScalars_apply,
      Matrix.toLin'_apply, Matrix.map_apply]
    have hr : ((A.map (mixedEmbedding K)) *ᵥ
        Pi.single j (mixedEmbedding.latticeBasis K l)) i =
        mixedEmbedding K (A i j * integralBasis K l) := by
      simp [Matrix.mulVec, map_mul]
    have hq : (A *ᵥ Pi.single j (integralBasis K l)) i =
        A i j * integralBasis K l := by
      simp [Matrix.mulVec]
    rw [hr, hq, mixedEmbedding.latticeBasis_repr_apply]
    rfl
  rw [← LinearMap.det_toMatrix bR, hm, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    LinearMap.det_toMatrix, LinearMap.det_restrictScalars, LinearMap.det_toLin']
  rfl

end ArithCoh.Deligne.FRR
