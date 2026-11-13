import RequestProject.Faltings.OriginalInsertionLastIntegralSplit
import RequestProject.Faltings.OriginalInsertionLastBoundaryCoordinates
import RequestProject.Faltings.OriginalH1FreeGenericCoordinates

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY final original row matrix/image application. The S frame is
transported from the SAME middle Kfree frame. Af and Bf use precisely the original
H1 frames carried by their actual quotient projections; no new basis is chosen. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct nonZeroDivisors Matrix BigOperators Classical
local macro "lastImageCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "lastImageDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "lastImageActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private def originalLastSbasis :
    Basis (Fin ((lastImageDiagnostic% originalMiddleKrank) C E N)) K
      (K ⊗[𝓞 K] originalLastS C E N hN) := by
  letI := (lastImageActual% actualMiddleQ_finite) C E N hN
  letI := (lastImageActual% actualMiddleQ_projective) C E N hN
  exact originalLastSameImageBasis C E N hN

private abbrev originalLastAfbasis := originalH1FreeGenericBasis C (twistDown E.ι N)
  (locallyRankOne_twistDown E.ι N E.cartier hN)
private abbrev originalLastBfbasis := originalH1FreeGenericBasis C N hN

private def originalLastMixedS : originalLastS C E N hN →ₗ[ℤ]
    (Fin ((lastImageDiagnostic% originalMiddleKrank) C E N) → mixedEmbedding.mixedSpace K) :=
  LinearMap.pi fun i =>
    (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
      ((((Finsupp.lapply i).comp (originalLastSbasis C E N hN).repr.toLinearMap).restrictScalars ℤ).comp
        ((TensorProduct.mk (𝓞 K) K (originalLastS C E N hN) 1).restrictScalars ℤ))

private def originalLastMixedAf : originalLastAf C E N →ₗ[ℤ]
    originalHRMixedSpace C (twistDown E.ι N) 1 :=
  LinearMap.pi fun i =>
    (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
      ((((Finsupp.lapply i).comp (originalLastAfbasis C E N hN).repr.toLinearMap).restrictScalars ℤ).comp
        ((TensorProduct.mk (𝓞 K) K (originalLastAf C E N) 1).restrictScalars ℤ))

private def originalLastMixedBf : originalLastBf C N →ₗ[ℤ]
    originalHRMixedSpace C N 1 :=
  LinearMap.pi fun i =>
    (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
      ((((Finsupp.lapply i).comp (originalLastBfbasis C N hN).repr.toLinearMap).restrictScalars ℤ).comp
        ((TensorProduct.mk (𝓞 K) K (originalLastBf C N) 1).restrictScalars ℤ))

include hN in
private theorem originalLast_rank : ((lastImageDiagnostic% originalMiddleKrank) C E N) +
    originalHRRank C N 1 = originalHRRank C (twistDown E.ι N) 1 := by
  have h := Fintype.card_congr
    ((finProdBasis (originalLastSbasis C E N hN) (originalLastBfbasis C N hN)).indexEquiv
      ((originalLastAfbasis C E N hN).map (originalLastGenericSplit C E N hN).symm))
  simpa only [Fintype.card_fin] using h

private def originalLastProductBasis :=
  (finProdBasis (originalLastSbasis C E N hN) (originalLastBfbasis C N hN)).reindex
    (finCongr (originalLast_rank C E N hN))

/-- The literal matrix of this generic splitting, not a supplied Jacobian. -/
private def originalLastMatrix :
    Matrix (Fin (originalHRRank C (twistDown E.ι N) 1))
      (Fin (originalHRRank C (twistDown E.ι N) 1)) K :=
  LinearMap.toMatrix (originalLastProductBasis C E N hN) (originalLastAfbasis C E N hN)
    (originalLastGenericSplit C E N hN).toLinearMap

/-- Merely the ordered product-coordinate permutation, in the same order
as `finProdBasis`, followed by its proved rank equality. -/
private def originalLastMixedConcat :
    ((Fin (((lastImageDiagnostic% originalMiddleKrank) C E N)) → mixedEmbedding.mixedSpace K) ×
      (Fin (originalHRRank C N 1) → mixedEmbedding.mixedSpace K)) →ₗ[ℝ]
      originalHRMixedSpace C (twistDown E.ι N) 1 where
  toFun x i := Sum.elim x.1 x.2
    (finSumFinEquiv.symm ((finCongr (originalLast_rank C E N hN)).symm i))
  map_add' x y := by
    funext i
    change Sum.elim (fun j => x.1 j + y.1 j) (fun j => x.2 j + y.2 j)
        (finSumFinEquiv.symm ((finCongr (originalLast_rank C E N hN)).symm i)) =
      Sum.elim x.1 x.2
        (finSumFinEquiv.symm ((finCongr (originalLast_rank C E N hN)).symm i)) +
      Sum.elim y.1 y.2
        (finSumFinEquiv.symm ((finCongr (originalLast_rank C E N hN)).symm i))
    cases finSumFinEquiv.symm ((finCongr (originalLast_rank C E N hN)).symm i) <;> rfl
  map_smul' r x := by
    funext i
    change Sum.elim (fun j => r • x.1 j) (fun j => r • x.2 j)
        (finSumFinEquiv.symm ((finCongr (originalLast_rank C E N hN)).symm i)) =
      r • Sum.elim x.1 x.2
        (finSumFinEquiv.symm ((finCongr (originalLast_rank C E N hN)).symm i))
    cases finSumFinEquiv.symm ((finCongr (originalLast_rank C E N hN)).symm i) <;> rfl

private def originalLastMixedSplit :=
  (originalHRMixedCoordinateMap C (twistDown E.ι N) 1
    (originalLastMatrix C E N hN)).comp (originalLastMixedConcat C E N hN)

private theorem originalLastMixedConcat_integral
    (j : originalLastS C E N hN) (k : originalLastBf C N) :
    originalLastMixedConcat C E N hN
        (originalLastMixedS C E N hN j, originalLastMixedBf C N hN k) =
      fun i => mixedEmbedding K ((originalLastProductBasis C E N hN).repr
        ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k) i) := by
  funext i
  simp only [originalLastProductBasis, finProdBasis, Module.Basis.repr_reindex_apply]
  change Sum.elim _ _
      (finSumFinEquiv.symm ((finCongr (originalLast_rank C E N hN)).symm i)) = _
  cases finSumFinEquiv.symm ((finCongr (originalLast_rank C E N hN)).symm i) <;> rfl

/-- The real row map on every actual integral pair is precisely the mixed
image of its original integral split. -/
private theorem originalLastMixedSplit_integral
    (j : originalLastS C E N hN) (k : originalLastBf C N) :
    originalLastMixedSplit C E N hN
        (originalLastMixedS C E N hN j, originalLastMixedBf C N hN k) =
      originalLastMixedAf C E N hN (originalLastIntegralSplit C E N hN (j,k)) := by
  change (originalHRMixedCoordinateMap C (twistDown E.ι N) 1
    (originalLastMatrix C E N hN))
      (originalLastMixedConcat C E N hN
        (originalLastMixedS C E N hN j, originalLastMixedBf C N hN k)) = _
  rw [originalLastMixedConcat_integral]
  funext i
  change ((originalLastMatrix C E N hN).map (mixedEmbedding K) *ᵥ
    (fun i => mixedEmbedding K ((originalLastProductBasis C E N hN).repr
      ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k) i))) i = _
  calc
    _ = mixedEmbedding K (((originalLastMatrix C E N hN) *ᵥ
        (fun a => (originalLastProductBasis C E N hN).repr
          ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k) a)) i) := by
      simpa only [Function.comp_def] using
        (RingHom.map_mulVec (mixedEmbedding K) (originalLastMatrix C E N hN)
          (fun a => (originalLastProductBasis C E N hN).repr
            ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k) a) i).symm
    _ = mixedEmbedding K ((originalLastAfbasis C E N hN).repr
        (originalLastGenericSplit C E N hN
          ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k)) i) := by
      exact congrArg
        (fun v : Fin (originalHRRank C (twistDown E.ι N) 1) → K => mixedEmbedding K (v i))
        (LinearMap.toMatrix_mulVec_repr (originalLastProductBasis C E N hN)
          (originalLastAfbasis C E N hN) (originalLastGenericSplit C E N hN).toLinearMap
          ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k))
    _ = mixedEmbedding K ((originalLastAfbasis C E N hN).repr
        ((1 : K) ⊗ₜ[𝓞 K] originalLastIntegralSplit C E N hN (j,k)) i) := by
      exact congrArg
        (fun z : K ⊗[𝓞 K] originalLastAf C E N =>
          mixedEmbedding K ((originalLastAfbasis C E N hN).repr z i))
        (genericRowSplit_tmul (R := 𝓞 K) (K := K)
          (A := originalLastS C E N hN) (B := originalLastAf C E N)
          (C := originalLastBf C N) (originalLastIntegralSplit C E N hN)
          (1 : K) j k)
    _ = _ := rfl

/-- The literal last-row image, with all maps on the original integral
carriers. Its two image directions use the retained actual integral splitting. -/
theorem originalLast_mixed_lattice_image :
    Set.range (originalLastMixedAf C E N hN) =
      originalLastMixedSplit C E N hN ''
        (Set.range (originalLastMixedS C E N hN) ×ˢ
          Set.range (originalLastMixedBf C N hN)) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    let jk := (originalLastIntegralSplit C E N hN).symm q
    refine ⟨(originalLastMixedS C E N hN jk.1,
      originalLastMixedBf C N hN jk.2),
      ⟨⟨jk.1, rfl⟩, ⟨jk.2, rfl⟩⟩, ?_⟩
    rw [originalLastMixedSplit_integral]
    exact congrArg (originalLastMixedAf C E N hN)
      ((originalLastIntegralSplit C E N hN).apply_symm_apply q)
  · rintro ⟨⟨u,v⟩, ⟨⟨j,rfl⟩,⟨k,rfl⟩⟩, rfl⟩
    exact ⟨originalLastIntegralSplit C E N hN (j,k),
      (originalLastMixedSplit_integral C E N hN j k).symm⟩

/-- The very same last-row matrix has the already-checked actual-HR
Jacobian. No replacement determinant or volume equality is assumed. -/
theorem originalLast_matrix_jacobian :
    |LinearMap.det (originalHRMixedCoordinateMap C (twistDown E.ι N) 1
      (originalLastMatrix C E N hN))| =
        ∏ w : InfinitePlace K, (w (originalLastMatrix C E N hN).det) ^ w.mult :=
  originalHRMixedCoordinateMap_det C (twistDown E.ι N) 1 (originalLastMatrix C E N hN)



/-- Quotienting original H1 does not alter a single retained mixed coordinate. -/
theorem originalLastMixedAf_projection
    (x : HR (baseHom C.f) (twistDown E.ι N) 1) :
    originalLastMixedAf C E N hN ((originalLastTorA C E N).mkQ x) =
      (lastImageCoordinates% originalHRMixedMap) C (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN) 1 x := by
  funext i
  change mixedEmbedding K ((originalH1FreeGenericBasis C (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN)).repr
        ((1 : K) ⊗ₜ[𝓞 K] (originalLastTorA C E N).mkQ x) i) = _
  rw [← originalH1FreeGenericEquiv_tmul, originalH1FreeGenericBasis_repr_projection]
  rfl

theorem originalLastMixedBf_projection (x : HR (baseHom C.f) N 1) :
    originalLastMixedBf C N hN ((originalLastTorB C N).mkQ x) =
      (lastImageCoordinates% originalHRMixedMap) C N hN 1 x := by
  funext i
  change mixedEmbedding K ((originalH1FreeGenericBasis C N hN).repr
    ((1 : K) ⊗ₜ[𝓞 K] (originalLastTorB C N).mkQ x) i) = _
  rw [← originalH1FreeGenericEquiv_tmul, originalH1FreeGenericBasis_repr_projection]
  rfl

/-- The last S coordinate on V is the original middle Kfree coordinate.
The saturation inclusion, not an unrelated coordinate volume, is used. -/
theorem originalLastMixedS_eq_middle
    (k : ActualRR.integralH1Free
      ((lastImageDiagnostic% originalInsertionRestriction) C E N 0)) :
    letI := (lastImageActual% actualMiddleQ_finite) C E N hN
    letI := (lastImageActual% actualMiddleQ_projective) C E N hN
    originalLastMixedS C E N hN
        (ActualRR.actualBoundaryInclusion (originalLastFreeConnecting C E N hN)
          (originalLastKfreeRangeEquiv C E N hN k)) =
      (lastImageDiagnostic% originalMiddleMixedK) C E N hN k := by
  letI := (lastImageActual% actualMiddleQ_finite) C E N hN
  letI := (lastImageActual% actualMiddleQ_projective) C E N hN
  let e := originalLastKfreeRangeEquiv C E N hN
  let g := LinearEquiv.baseChange (𝓞 K) K _ _ e
  let f := ActualRR.genericActualBoundaryEquiv (originalLastFreeConnecting C E N hN) K
  let b := (lastImageDiagnostic% originalMiddleKbasis) C E N hN
  have hz : (g.trans f) ((1 : K) ⊗ₜ[𝓞 K] k) =
      (1 : K) ⊗ₜ[𝓞 K]
        ActualRR.actualBoundaryInclusion (originalLastFreeConnecting C E N hN) (e k) := by
    change f (g ((1 : K) ⊗ₜ[𝓞 K] k)) = _
    rw [LinearEquiv.baseChange_tmul, ActualRR.genericActualBoundaryEquiv_tmul]
  funext i
  change mixedEmbedding K (b.repr ((g.trans f).symm
      ((1 : K) ⊗ₜ[𝓞 K]
        ActualRR.actualBoundaryInclusion (originalLastFreeConnecting C E N hN) (e k))) i) =
    mixedEmbedding K (b.repr ((1 : K) ⊗ₜ[𝓞 K] k) i)
  rw [← hz, LinearEquiv.symm_apply_apply]

/-- The actual lower free-H1 lattice is literally the image of original H1. -/
theorem originalLastMixedAf_range : Set.range (originalLastMixedAf C E N hN) =
    Set.range ((lastImageCoordinates% originalHRMixedMap) C (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN) 1) := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := (originalLastTorA C E N).mkQ_surjective a
    exact ⟨x, (originalLastMixedAf_projection C E N hN x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(originalLastTorA C E N).mkQ x, originalLastMixedAf_projection C E N hN x⟩

theorem originalLastMixedBf_range : Set.range (originalLastMixedBf C N hN) =
    Set.range ((lastImageCoordinates% originalHRMixedMap) C N hN 1) := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := (originalLastTorB C N).mkQ_surjective a
    exact ⟨x, (originalLastMixedBf_projection C N hN x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(originalLastTorB C N).mkQ x, originalLastMixedBf_projection C N hN x⟩

#print axioms originalLast_mixed_lattice_image
#print axioms originalLast_matrix_jacobian
#print axioms originalLastMixedAf_projection
#print axioms originalLastMixedBf_projection
#print axioms originalLastMixedS_eq_middle
#print axioms originalLastMixedAf_range
#print axioms originalLastMixedBf_range
end ArithCoh.Faltings.RiemannRochConstruction
