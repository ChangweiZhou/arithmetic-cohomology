import RequestProject.Faltings.OriginalSupportedQuotientFlagMixedRow

/-! The real determinant of the SAME actual flag-row matrix. Restriction of
scalars is evaluated using the existing number-field lattice basis and norm
identities; every complex place retains multiplicity two. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct Matrix BigOperators Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (i : Fin (originalSupportedQDetData C E N hN).rank)

theorem originalQuotientFlagMatrix_det :
    (originalQuotientFlagMatrix C E N hN i).det = originalQuotientFlagDetScalar C E N hN i := by
  change (LinearMap.toMatrix (originalQuotientFlagProductBasis C E N hN i)
    (originalQuotientFlagDetData C E N hN (i.val + 1)).basis
    (originalQuotientFlagGenericSplit C E N hN i).toLinearMap).det =
      determinantScalar (originalQuotientFlagProductBasis C E N hN i)
        (originalQuotientFlagDetData C E N hN (i.val + 1)).basis
        (originalQuotientFlagGenericSplit C E N hN i)
  unfold determinantScalar
  rw [Basis.det_apply]
  apply congrArg Matrix.det
  ext j k
  exact LinearMap.toMatrix_apply _ _ _ j k

/-- This is the actual row scalar, not a scalar supplied to a covolume theorem. -/
theorem originalQuotientFlag_matrix_jacobian :
    |LinearMap.det (originalQuotientFlagMixedCoordinateMap C E N hN i)| =
      ∏ w : InfinitePlace K, (w (originalQuotientFlagDetScalar C E N hN i)) ^ w.mult := by
  let A := originalQuotientFlagMatrix C E N hN i
  let r := (originalQuotientFlagDetData C E N hN (i.val + 1)).rank
  let bQ := Pi.basis fun _ : Fin r => integralBasis K
  let bR := Pi.basis fun _ : Fin r => mixedEmbedding.latticeBasis K
  have hm : LinearMap.toMatrix bR bR (originalQuotientFlagMixedCoordinateMap C E N hN i) =
      (LinearMap.toMatrix bQ bQ ((Matrix.toLin' A).restrictScalars ℚ)).map
        (algebraMap ℚ ℝ) := by
    ext ⟨j, k⟩ ⟨l, m⟩
    simp only [LinearMap.toMatrix_apply', bR, bQ, Pi.basis_repr,
      Pi.basis_apply, originalQuotientFlagMixedCoordinateMap, LinearMap.restrictScalars_apply,
      Matrix.toLin'_apply, Matrix.map_apply]
    have hr : ((A.map (mixedEmbedding K)) *ᵥ
        Pi.single l (mixedEmbedding.latticeBasis K m)) j =
        mixedEmbedding K (A j l * integralBasis K m) := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply,
        mixedEmbedding.latticeBasis_apply, mul_ite, map_mul]
    have hq : (A *ᵥ Pi.single l (integralBasis K m)) j =
        A j l * integralBasis K m := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
    change (mixedEmbedding.latticeBasis K).repr
      (((A.map (mixedEmbedding K)) *ᵥ Pi.single l (mixedEmbedding.latticeBasis K m)) j) k =
      (algebraMap ℚ ℝ) ((integralBasis K).repr
        ((A *ᵥ Pi.single l (integralBasis K m)) j) k)
    rw [hr, hq, mixedEmbedding.latticeBasis_repr_apply]
    rfl
  rw [← LinearMap.det_toMatrix bR, hm, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    LinearMap.det_toMatrix, LinearMap.det_restrictScalars, LinearMap.det_toLin']
  change |((Algebra.norm ℚ A.det : ℚ) : ℝ)| = _
  rw [← Rat.cast_abs, ← mixedEmbedding.norm_eq_norm, mixedEmbedding.norm_apply]
  simp only [mixedEmbedding.normAtPlace_apply, A, originalQuotientFlagMatrix_det]

#print axioms originalQuotientFlagMatrix_det
#print axioms originalQuotientFlag_matrix_jacobian
end ArithCoh.Faltings.RiemannRochConstruction
