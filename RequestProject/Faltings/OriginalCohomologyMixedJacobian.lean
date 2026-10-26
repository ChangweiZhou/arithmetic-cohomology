import FaltingsRiemannRochBaseChange
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! The finite real Jacobian calculation on the original arithmetic sheaf
cohomology coordinates. This is the actual mixed embedding, not a supplied
comparison map or determinant-volume hypothesis. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open scoped TensorProduct BigOperators Matrix

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)

abbrev originalHRRank (q : ℕ) :=
  Module.finrank K (K ⊗[𝓞 K] HR (baseHom C.f) L q)

abbrev originalHRMixedSpace (q : ℕ) :=
  Fin (originalHRRank C L q) → mixedEmbedding.mixedSpace K

/-- The Borel structure of the mixed coordinate space, fixed once. In the consolidated
environment instance search inside later proofs reaches `Countable` of the real places
through an unrelated category instance and then fails to unify. -/
instance originalHRMixedSpace_borelSpace (q : ℕ) : BorelSpace (originalHRMixedSpace C L q) :=
  Pi.borelSpace

/-- Real coordinate map of an actual generic cohomology change of frame. -/
def originalHRMixedCoordinateMap (q : ℕ)
    (A : Matrix (Fin (originalHRRank C L q)) (Fin (originalHRRank C L q)) K) :
    originalHRMixedSpace C L q →ₗ[ℝ] originalHRMixedSpace C L q :=
  (Matrix.toLin' (A.map (mixedEmbedding K))).restrictScalars ℝ

/-- Restriction of scalars in the actual mixed realization. The rational
matrix in the integral number-field basis is carried entrywise to the real
matrix in `mixedEmbedding.latticeBasis`; hence every complex place has
multiplicity two, without postulating a Jacobian or determinant norm. -/
theorem originalHRMixedCoordinateMap_det (q : ℕ)
    (A : Matrix (Fin (originalHRRank C L q)) (Fin (originalHRRank C L q)) K) :
    |LinearMap.det (originalHRMixedCoordinateMap C L q A)| =
      ∏ w : InfinitePlace K, (w A.det) ^ w.mult := by
  classical
  let bQ := Pi.basis fun _ : Fin (originalHRRank C L q) => integralBasis K
  let bR := Pi.basis fun _ : Fin (originalHRRank C L q) => mixedEmbedding.latticeBasis K
  have hm : LinearMap.toMatrix bR bR (originalHRMixedCoordinateMap C L q A) =
      (LinearMap.toMatrix bQ bQ ((Matrix.toLin' A).restrictScalars ℚ)).map
        (algebraMap ℚ ℝ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [LinearMap.toMatrix_apply', bR, bQ, Pi.basis_repr,
      Pi.basis_apply, originalHRMixedCoordinateMap, LinearMap.restrictScalars_apply,
      Matrix.toLin'_apply, Matrix.map_apply]
    have hr : ((A.map (mixedEmbedding K)) *ᵥ
        Pi.single j (mixedEmbedding.latticeBasis K l)) i =
        mixedEmbedding K (A i j * integralBasis K l) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply,
        mixedEmbedding.latticeBasis_apply, mul_ite, map_mul]
    have hq : (A *ᵥ Pi.single j (integralBasis K l)) i =
        A i j * integralBasis K l := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
    rw [hr, hq, mixedEmbedding.latticeBasis_repr_apply]
    rfl
  rw [← LinearMap.det_toMatrix bR, hm, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    LinearMap.det_toMatrix, LinearMap.det_restrictScalars, LinearMap.det_toLin']
  change |((Algebra.norm ℚ A.det : ℚ) : ℝ)| = _
  rw [← Rat.cast_abs, ← mixedEmbedding.norm_eq_norm, mixedEmbedding.norm_apply]
  simp only [mixedEmbedding.normAtPlace_apply]

end ArithCoh.Faltings.RiemannRochConstruction
