import FaltingsRiemannRochBaseChange
import RequestProject.DRR.Divisor.RelativeCartierCore
import RequestProject.TwistGeneration.KernelSequences
import RequestProject.TwistGeneration.KernelLinearSequencesCore
import RequestProject.DRR.Divisor.SupportedQuotientH1
import RequestProject.Faltings.ActualArithmeticChiCanonicalSections
import RequestProject.Faltings.OriginalCohomologyMixedJacobian

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! CONDITIONAL DIAGNOSTIC, NOT AN RR ENDPOINT.
This compiler bisection retains the literal original quotient cohomology Q,
restriction arrow and new middle-row lattice-image application. Only the two
existing geometric finite/projective instance applications are outside this
file's diagnostic boundary. No generic theorem has been copied or replaced,
and no volume identity is assumed. The full actual source is unchanged.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
open scoped nonZeroDivisors TensorProduct Matrix BigOperators
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private abbrev originalInsertionAbelianSequence :=
  ArithCoh.TwistGeneration.abelianKernelSequence
    ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)

private theorem originalInsertionRestriction_comm (r : 𝓞 K) :
    baseAct (baseHom C.f) N r ≫ (originalInsertionAbelianSequence C E N).g =
      (originalInsertionAbelianSequence C E N).g ≫
        baseAct (baseHom C.f) (restrictQuot E.ι N) r :=
  ArithCoh.TwistGeneration.module_baseAct_naturality (baseHom C.f)
    ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N) r

private def originalInsertionRestriction (i : ℕ) :
    HR (baseHom C.f) N i →ₗ[𝓞 K] HR (baseHom C.f) (restrictQuot E.ι N) i :=
  H'mapR (baseAction (baseHom C.f) N)
    (baseAction (baseHom C.f) (restrictQuot E.ι N))
    (originalInsertionAbelianSequence C E N).g
    (originalInsertionRestriction_comm C E N) i ⊤

private abbrev originalInsertionJsat :=
  ActualRR.saturatedBoundaries (originalInsertionRestriction C E N 0)
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

private abbrev originalMiddleQ := HR (baseHom C.f) (restrictQuot E.ι N) 0
private abbrev originalMiddleKfree :=
  ActualRR.integralH1Free (originalInsertionRestriction C E N 0)

-- CONDITIONAL DIAGNOSTIC BOUNDARY ONLY. These are the two exact geometric
-- instance applications excluded from this compiler bisection. The full actual
-- source retains their accepted geometric proofs unchanged.
variable [Module.Finite (𝓞 K) (originalMiddleQ C E N)]
  [Module.Projective (𝓞 K) (originalMiddleQ C E N)]

include hN in
private theorem originalMiddleQ_finite : Module.Finite (𝓞 K) (originalMiddleQ C E N) :=
  inferInstance

include hN in
private theorem originalMiddleQ_projective :
    Module.Projective (𝓞 K) (originalMiddleQ C E N) :=
  inferInstance

private def originalMiddleIntegralSplit :
    (originalInsertionJsat C E N × originalMiddleKfree C E N) ≃ₗ[𝓞 K]
      originalMiddleQ C E N := by
  letI := originalMiddleQ_finite C E N hN
  letI := originalMiddleQ_projective C E N hN
  exact (ActualRR.cohomologyFreeRow (originalInsertionRestriction C E N 0)).split
    (ActualRR.actualFreeRowSection (originalInsertionRestriction C E N 0))

private def originalMiddleGenericSplit :=
  genericRowSplit (K := K) (originalMiddleIntegralSplit C E N hN)

private theorem originalMiddle_generic_lattices :
    ((canLattice (𝓞 K) K (originalInsertionJsat C E N)).prod
      (canLattice (𝓞 K) K (originalMiddleKfree C E N))).map
        ((originalMiddleGenericSplit C E N hN).toLinearMap.restrictScalars (𝓞 K)) =
      canLattice (𝓞 K) K (originalMiddleQ C E N) :=
  genericRowSplit_lattices (K := K) (originalMiddleIntegralSplit C E N hN)

private abbrev originalMiddleJrank :=
  Module.finrank K (K ⊗[𝓞 K] originalInsertionJsat C E N)
private abbrev originalMiddleKrank :=
  Module.finrank K (K ⊗[𝓞 K] originalMiddleKfree C E N)

private def originalMiddleJbasis :
    Module.Basis (Fin (originalMiddleJrank C E N)) K
      (K ⊗[𝓞 K] originalInsertionJsat C E N) := by
  letI := originalMiddleQ_finite C E N hN
  exact Module.finBasis K _

private def originalMiddleKbasis :
    Module.Basis (Fin (originalMiddleKrank C E N)) K
      (K ⊗[𝓞 K] originalMiddleKfree C E N) := by
  letI := originalMiddleQ_finite C E N hN
  exact Module.finBasis K _

private def originalMiddleQbasis :
    Module.Basis (Fin (originalHRRank C (restrictQuot E.ι N) 0)) K
      (K ⊗[𝓞 K] originalMiddleQ C E N) := by
  letI := originalMiddleQ_finite C E N hN
  exact Module.finBasis K _

include hN in
private theorem originalMiddle_rank : originalMiddleJrank C E N +
    originalMiddleKrank C E N = originalHRRank C (restrictQuot E.ι N) 0 := by
  have h := Fintype.card_congr
    ((finProdBasis (originalMiddleJbasis C E N hN) (originalMiddleKbasis C E N hN)).indexEquiv
      ((originalMiddleQbasis C E N hN).map (originalMiddleGenericSplit C E N hN).symm))
  simpa only [Fintype.card_fin] using h

private def originalMiddleProductBasis :=
  (finProdBasis (originalMiddleJbasis C E N hN) (originalMiddleKbasis C E N hN)).reindex
    (finCongr (originalMiddle_rank C E N hN))

/-- The literal matrix of this generic splitting, not a supplied Jacobian. -/
private def originalMiddleMatrix :
    Matrix (Fin (originalHRRank C (restrictQuot E.ι N) 0))
      (Fin (originalHRRank C (restrictQuot E.ι N) 0)) K :=
  LinearMap.toMatrix (originalMiddleProductBasis C E N hN) (originalMiddleQbasis C E N hN)
    (originalMiddleGenericSplit C E N hN).toLinearMap

private def originalMiddleMixedJ : originalInsertionJsat C E N →ₗ[ℤ]
    (Fin (originalMiddleJrank C E N) → mixedEmbedding.mixedSpace K) :=
  LinearMap.pi fun i =>
    (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
      ((((Finsupp.lapply i).comp (originalMiddleJbasis C E N hN).repr.toLinearMap).restrictScalars ℤ).comp
          ((TensorProduct.mk (𝓞 K) K (originalInsertionJsat C E N) 1).restrictScalars ℤ))

private def originalMiddleMixedK : originalMiddleKfree C E N →ₗ[ℤ]
    (Fin (originalMiddleKrank C E N) → mixedEmbedding.mixedSpace K) :=
  LinearMap.pi fun i =>
    (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
      ((((Finsupp.lapply i).comp (originalMiddleKbasis C E N hN).repr.toLinearMap).restrictScalars ℤ).comp
          ((TensorProduct.mk (𝓞 K) K (originalMiddleKfree C E N) 1).restrictScalars ℤ))

private def originalMiddleMixedQ : originalMiddleQ C E N →ₗ[ℤ]
    originalHRMixedSpace C (restrictQuot E.ι N) 0 :=
  LinearMap.pi fun i =>
    (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
      ((((Finsupp.lapply i).comp (originalMiddleQbasis C E N hN).repr.toLinearMap).restrictScalars ℤ).comp
          ((TensorProduct.mk (𝓞 K) K (originalMiddleQ C E N) 1).restrictScalars ℤ))

/-- Merely the ordered product-coordinate permutation, in the same order
as `finProdBasis`, followed by its proved rank equality. -/
private def originalMiddleMixedConcat :
    ((Fin (originalMiddleJrank C E N) → mixedEmbedding.mixedSpace K) ×
      (Fin (originalMiddleKrank C E N) → mixedEmbedding.mixedSpace K)) →ₗ[ℝ]
      originalHRMixedSpace C (restrictQuot E.ι N) 0 where
  toFun x i := Sum.elim x.1 x.2
    (finSumFinEquiv.symm ((finCongr (originalMiddle_rank C E N hN)).symm i))
  map_add' x y := by
    funext i
    change Sum.elim (fun j => x.1 j + y.1 j) (fun j => x.2 j + y.2 j)
        (finSumFinEquiv.symm ((finCongr (originalMiddle_rank C E N hN)).symm i)) =
      Sum.elim x.1 x.2
        (finSumFinEquiv.symm ((finCongr (originalMiddle_rank C E N hN)).symm i)) +
      Sum.elim y.1 y.2
        (finSumFinEquiv.symm ((finCongr (originalMiddle_rank C E N hN)).symm i))
    cases finSumFinEquiv.symm ((finCongr (originalMiddle_rank C E N hN)).symm i) <;> rfl
  map_smul' r x := by
    funext i
    change Sum.elim (fun j => r • x.1 j) (fun j => r • x.2 j)
        (finSumFinEquiv.symm ((finCongr (originalMiddle_rank C E N hN)).symm i)) =
      r • Sum.elim x.1 x.2
        (finSumFinEquiv.symm ((finCongr (originalMiddle_rank C E N hN)).symm i))
    cases finSumFinEquiv.symm ((finCongr (originalMiddle_rank C E N hN)).symm i) <;> rfl

private def originalMiddleMixedSplit :=
  (originalHRMixedCoordinateMap C (restrictQuot E.ι N) 0
    (originalMiddleMatrix C E N hN)).comp (originalMiddleMixedConcat C E N hN)

private theorem originalMiddleMixedConcat_integral
    (j : originalInsertionJsat C E N) (k : originalMiddleKfree C E N) :
    originalMiddleMixedConcat C E N hN
        (originalMiddleMixedJ C E N hN j, originalMiddleMixedK C E N hN k) =
      fun i => mixedEmbedding K ((originalMiddleProductBasis C E N hN).repr
        ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k) i) := by
  funext i
  simp only [originalMiddleProductBasis, finProdBasis, Module.Basis.repr_reindex_apply]
  change Sum.elim _ _
      (finSumFinEquiv.symm ((finCongr (originalMiddle_rank C E N hN)).symm i)) = _
  cases finSumFinEquiv.symm ((finCongr (originalMiddle_rank C E N hN)).symm i) <;> rfl

/-- The real row map on every actual integral pair is precisely the mixed
image of its original integral split. -/
private theorem originalMiddleMixedSplit_integral
    (j : originalInsertionJsat C E N) (k : originalMiddleKfree C E N) :
    originalMiddleMixedSplit C E N hN
        (originalMiddleMixedJ C E N hN j, originalMiddleMixedK C E N hN k) =
      originalMiddleMixedQ C E N hN (originalMiddleIntegralSplit C E N hN (j,k)) := by
  change (originalHRMixedCoordinateMap C (restrictQuot E.ι N) 0
    (originalMiddleMatrix C E N hN))
      (originalMiddleMixedConcat C E N hN
        (originalMiddleMixedJ C E N hN j, originalMiddleMixedK C E N hN k)) = _
  rw [originalMiddleMixedConcat_integral]
  funext i
  change ((originalMiddleMatrix C E N hN).map (mixedEmbedding K) *ᵥ
    (fun i => mixedEmbedding K ((originalMiddleProductBasis C E N hN).repr
      ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k) i))) i = _
  calc
    _ = mixedEmbedding K (((originalMiddleMatrix C E N hN) *ᵥ
        (fun a => (originalMiddleProductBasis C E N hN).repr
          ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k) a)) i) := by
      simpa only [Function.comp_def] using
        (RingHom.map_mulVec (mixedEmbedding K) (originalMiddleMatrix C E N hN)
          (fun a => (originalMiddleProductBasis C E N hN).repr
            ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k) a) i).symm
    _ = mixedEmbedding K ((originalMiddleQbasis C E N hN).repr
        (originalMiddleGenericSplit C E N hN
          ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k)) i) := by
      exact congrArg
        (fun v : Fin (originalHRRank C (restrictQuot E.ι N) 0) → K => mixedEmbedding K (v i))
        (LinearMap.toMatrix_mulVec_repr (originalMiddleProductBasis C E N hN)
          (originalMiddleQbasis C E N hN) (originalMiddleGenericSplit C E N hN).toLinearMap
          ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k))
    _ = mixedEmbedding K ((originalMiddleQbasis C E N hN).repr
        ((1 : K) ⊗ₜ[𝓞 K] originalMiddleIntegralSplit C E N hN (j,k)) i) := by
      exact congrArg
        (fun z : K ⊗[𝓞 K] originalMiddleQ C E N =>
          mixedEmbedding K ((originalMiddleQbasis C E N hN).repr z i))
        (genericRowSplit_tmul (R := 𝓞 K) (K := K)
          (A := originalInsertionJsat C E N) (B := originalMiddleQ C E N)
          (C := originalMiddleKfree C E N) (originalMiddleIntegralSplit C E N hN)
          (1 : K) j k)
    _ = _ := rfl

/-- The requested middle-row leaf, with all maps on the original integral
carriers. Its two image directions use the retained actual integral splitting. -/
private theorem originalMiddle_mixed_lattice_image :
    Set.range (originalMiddleMixedQ C E N hN) =
      originalMiddleMixedSplit C E N hN ''
        (Set.range (originalMiddleMixedJ C E N hN) ×ˢ
          Set.range (originalMiddleMixedK C E N hN)) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    let jk := (originalMiddleIntegralSplit C E N hN).symm q
    refine ⟨(originalMiddleMixedJ C E N hN jk.1,
      originalMiddleMixedK C E N hN jk.2),
      ⟨⟨jk.1, rfl⟩, ⟨jk.2, rfl⟩⟩, ?_⟩
    rw [originalMiddleMixedSplit_integral]
    exact congrArg (originalMiddleMixedQ C E N hN)
      ((originalMiddleIntegralSplit C E N hN).apply_symm_apply q)
  · rintro ⟨⟨u,v⟩, ⟨⟨j,rfl⟩,⟨k,rfl⟩⟩, rfl⟩
    exact ⟨originalMiddleIntegralSplit C E N hN (j,k),
      (originalMiddleMixedSplit_integral C E N hN j k).symm⟩

/-- The very same middle-row matrix has the already-checked actual-HR
Jacobian. No replacement determinant or volume equality is assumed. -/
private theorem originalMiddle_matrix_jacobian :
    |LinearMap.det (originalHRMixedCoordinateMap C (restrictQuot E.ι N) 0
      (originalMiddleMatrix C E N hN))| =
        ∏ w : InfinitePlace K, (w (originalMiddleMatrix C E N hN).det) ^ w.mult :=
  originalHRMixedCoordinateMap_det C (restrictQuot E.ι N) 0 (originalMiddleMatrix C E N hN)

#print axioms originalMiddleMixedSplit_integral
#print axioms originalMiddle_mixed_lattice_image
#print axioms originalMiddle_matrix_jacobian

end ArithCoh.Faltings.RiemannRochConstruction
