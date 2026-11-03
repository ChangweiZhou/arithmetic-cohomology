import FaltingsOriginalImageGenericRows
import RequestProject.Faltings.OriginalPointNormHaarCoordinates

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY actual first-row mixed image and identical-matrix Jacobian.
The original A0/B0 coordinates and the retained middle Jsat frame are used.
The first integral/generic split is imported unchanged; no new split is chosen. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct nonZeroDivisors Matrix BigOperators Classical
local macro "firstHaarCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "firstMiddleDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "firstMiddleActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private abbrev originalFirstA0basis :=
  (firstHaarCoordinates% originalHRBasis) C (twistDown E.ι N)
    (locallyRankOne_twistDown E.ι N E.cartier hN) 0
private abbrev originalFirstB0basis :=
  (firstHaarCoordinates% originalHRBasis) C N hN 0

/-- Transport exactly the middle Jsat frame back through the canonical
fraction-field extension of the integral boundary inclusion J→Jsat. -/
private def originalFirstJbasis :
    Basis (Fin ((firstMiddleDiagnostic% originalMiddleJrank) C E N)) K
      (K ⊗[𝓞 K] originalImageJ C E N) := by
  letI := (firstMiddleActual% actualMiddleQ_finite) C E N hN
  letI := (firstMiddleActual% actualMiddleQ_projective) C E N hN
  exact ((firstMiddleDiagnostic% originalMiddleJbasis) C E N hN).map
    (ActualRR.genericActualBoundaryEquiv (originalImageRestriction C E N) K).symm

include hN in
private theorem originalFirst_rank : originalHRRank C (twistDown E.ι N) 0 +
    ((firstMiddleDiagnostic% originalMiddleJrank) C E N) = originalHRRank C N 0 := by
  have h := Fintype.card_congr
    ((finProdBasis (originalFirstA0basis C E N hN) (originalFirstJbasis C E N hN)).indexEquiv
      ((originalFirstB0basis C N hN).map (originalImageFirstGenericSplit C E N hN).symm))
  simpa only [Fintype.card_fin] using h

private def originalFirstProductBasis :=
  (finProdBasis (originalFirstA0basis C E N hN) (originalFirstJbasis C E N hN)).reindex
    (finCongr (originalFirst_rank C E N hN))

/-- The literal matrix of this generic splitting, not a supplied Jacobian. -/
private def originalFirstMatrix :
    Matrix (Fin (originalHRRank C N 0))
      (Fin (originalHRRank C N 0)) K :=
  LinearMap.toMatrix (originalFirstProductBasis C E N hN) (originalFirstB0basis C N hN)
    (originalImageFirstGenericSplit C E N hN).toLinearMap

private abbrev originalFirstMixedA0 :=
  (firstHaarCoordinates% originalHRMixedMap) C (twistDown E.ι N)
    (locallyRankOne_twistDown E.ι N E.cartier hN) 0

private def originalFirstMixedJ : originalImageJ C E N →ₗ[ℤ]
    (Fin (((firstMiddleDiagnostic% originalMiddleJrank) C E N)) → mixedEmbedding.mixedSpace K) :=
  LinearMap.pi fun i =>
    (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
      ((((Finsupp.lapply i).comp (originalFirstJbasis C E N hN).repr.toLinearMap).restrictScalars ℤ).comp
          ((TensorProduct.mk (𝓞 K) K (originalImageJ C E N) 1).restrictScalars ℤ))

private abbrev originalFirstMixedB0 :=
  (firstHaarCoordinates% originalHRMixedMap) C N hN 0

/-- Merely the ordered product-coordinate permutation, in the same order
as `finProdBasis`, followed by its proved rank equality. -/
private def originalFirstMixedConcat :
    ((Fin (originalHRRank C (twistDown E.ι N) 0) → mixedEmbedding.mixedSpace K) ×
      (Fin (((firstMiddleDiagnostic% originalMiddleJrank) C E N)) → mixedEmbedding.mixedSpace K)) →ₗ[ℝ]
      originalHRMixedSpace C N 0 where
  toFun x i := Sum.elim x.1 x.2
    (finSumFinEquiv.symm ((finCongr (originalFirst_rank C E N hN)).symm i))
  map_add' x y := by
    funext i
    change Sum.elim (fun j => x.1 j + y.1 j) (fun j => x.2 j + y.2 j)
        (finSumFinEquiv.symm ((finCongr (originalFirst_rank C E N hN)).symm i)) =
      Sum.elim x.1 x.2
        (finSumFinEquiv.symm ((finCongr (originalFirst_rank C E N hN)).symm i)) +
      Sum.elim y.1 y.2
        (finSumFinEquiv.symm ((finCongr (originalFirst_rank C E N hN)).symm i))
    cases finSumFinEquiv.symm ((finCongr (originalFirst_rank C E N hN)).symm i) <;> rfl
  map_smul' r x := by
    funext i
    change Sum.elim (fun j => r • x.1 j) (fun j => r • x.2 j)
        (finSumFinEquiv.symm ((finCongr (originalFirst_rank C E N hN)).symm i)) =
      r • Sum.elim x.1 x.2
        (finSumFinEquiv.symm ((finCongr (originalFirst_rank C E N hN)).symm i))
    cases finSumFinEquiv.symm ((finCongr (originalFirst_rank C E N hN)).symm i) <;> rfl

private def originalFirstMixedSplit :=
  (originalHRMixedCoordinateMap C N 0
    (originalFirstMatrix C E N hN)).comp (originalFirstMixedConcat C E N hN)

private theorem originalFirstMixedConcat_integral
    (j : HR (baseHom C.f) (twistDown E.ι N) 0) (k : originalImageJ C E N) :
    originalFirstMixedConcat C E N hN
        (originalFirstMixedA0 C E N hN j, originalFirstMixedJ C E N hN k) =
      fun i => mixedEmbedding K ((originalFirstProductBasis C E N hN).repr
        ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k) i) := by
  funext i
  simp only [originalFirstProductBasis, finProdBasis, Module.Basis.repr_reindex_apply]
  change Sum.elim _ _
      (finSumFinEquiv.symm ((finCongr (originalFirst_rank C E N hN)).symm i)) = _
  cases finSumFinEquiv.symm ((finCongr (originalFirst_rank C E N hN)).symm i) <;> rfl

/-- The real row map on every actual integral pair is precisely the mixed
image of its original integral split. -/
private theorem originalFirstMixedSplit_integral
    (j : HR (baseHom C.f) (twistDown E.ι N) 0) (k : originalImageJ C E N) :
    originalFirstMixedSplit C E N hN
        (originalFirstMixedA0 C E N hN j, originalFirstMixedJ C E N hN k) =
      originalFirstMixedB0 C N hN (originalImageFirstIntegralSplit C E N hN (j,k)) := by
  change (originalHRMixedCoordinateMap C N 0
    (originalFirstMatrix C E N hN))
      (originalFirstMixedConcat C E N hN
        (originalFirstMixedA0 C E N hN j, originalFirstMixedJ C E N hN k)) = _
  rw [originalFirstMixedConcat_integral]
  funext i
  change ((originalFirstMatrix C E N hN).map (mixedEmbedding K) *ᵥ
    (fun i => mixedEmbedding K ((originalFirstProductBasis C E N hN).repr
      ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k) i))) i = _
  calc
    _ = mixedEmbedding K (((originalFirstMatrix C E N hN) *ᵥ
        (fun a => (originalFirstProductBasis C E N hN).repr
          ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k) a)) i) := by
      simpa only [Function.comp_def] using
        (RingHom.map_mulVec (mixedEmbedding K) (originalFirstMatrix C E N hN)
          (fun a => (originalFirstProductBasis C E N hN).repr
            ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k) a) i).symm
    _ = mixedEmbedding K ((originalFirstB0basis C N hN).repr
        (originalImageFirstGenericSplit C E N hN
          ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k)) i) := by
      exact congrArg
        (fun v : Fin (originalHRRank C N 0) → K => mixedEmbedding K (v i))
        (LinearMap.toMatrix_mulVec_repr (originalFirstProductBasis C E N hN)
          (originalFirstB0basis C N hN) (originalImageFirstGenericSplit C E N hN).toLinearMap
          ((1 : K) ⊗ₜ[𝓞 K] j, (1 : K) ⊗ₜ[𝓞 K] k))
    _ = mixedEmbedding K ((originalFirstB0basis C N hN).repr
        ((1 : K) ⊗ₜ[𝓞 K] originalImageFirstIntegralSplit C E N hN (j,k)) i) := by
      exact congrArg
        (fun z : K ⊗[𝓞 K] HR (baseHom C.f) N 0 =>
          mixedEmbedding K ((originalFirstB0basis C N hN).repr z i))
        (genericRowSplit_tmul (R := 𝓞 K) (K := K)
          (A := HR (baseHom C.f) (twistDown E.ι N) 0) (B := HR (baseHom C.f) N 0)
          (C := originalImageJ C E N) (originalImageFirstIntegralSplit C E N hN)
          (1 : K) j k)
    _ = _ := rfl

/-- The literal first-row image, with all maps on the original integral
carriers. Its two image directions use the retained actual integral splitting. -/
theorem originalFirst_mixed_lattice_image :
    Set.range (originalFirstMixedB0 C N hN) =
      originalFirstMixedSplit C E N hN ''
        (Set.range (originalFirstMixedA0 C E N hN) ×ˢ
          Set.range (originalFirstMixedJ C E N hN)) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    let jk := (originalImageFirstIntegralSplit C E N hN).symm q
    refine ⟨(originalFirstMixedA0 C E N hN jk.1,
      originalFirstMixedJ C E N hN jk.2),
      ⟨⟨jk.1, rfl⟩, ⟨jk.2, rfl⟩⟩, ?_⟩
    rw [originalFirstMixedSplit_integral]
    exact congrArg (originalFirstMixedB0 C N hN)
      ((originalImageFirstIntegralSplit C E N hN).apply_symm_apply q)
  · rintro ⟨⟨u,v⟩, ⟨⟨j,rfl⟩,⟨k,rfl⟩⟩, rfl⟩
    exact ⟨originalImageFirstIntegralSplit C E N hN (j,k),
      (originalFirstMixedSplit_integral C E N hN j k).symm⟩

/-- The very same first-row matrix has the already-checked actual-HR
Jacobian. No replacement determinant or volume equality is assumed. -/
theorem originalFirst_matrix_jacobian :
    |LinearMap.det (originalHRMixedCoordinateMap C N 0
      (originalFirstMatrix C E N hN))| =
        ∏ w : InfinitePlace K, (w (originalFirstMatrix C E N hN).det) ^ w.mult :=
  originalHRMixedCoordinateMap_det C N 0 (originalFirstMatrix C E N hN)


/-- The first J coordinate is literally the restriction of the middle Jsat
coordinate to the original boundary lattice. There is no change-of-frame scalar. -/
theorem originalFirstMixedJ_eq_middle
    (j : originalImageJ C E N) :
    letI := (firstMiddleActual% actualMiddleQ_finite) C E N hN
    letI := (firstMiddleActual% actualMiddleQ_projective) C E N hN
    originalFirstMixedJ C E N hN j =
      (firstMiddleDiagnostic% originalMiddleMixedJ) C E N hN
        (ActualRR.actualBoundaryInclusion (originalImageRestriction C E N) j) := by
  letI := (firstMiddleActual% actualMiddleQ_finite) C E N hN
  letI := (firstMiddleActual% actualMiddleQ_projective) C E N hN
  funext i
  change mixedEmbedding K
      (((firstMiddleDiagnostic% originalMiddleJbasis) C E N hN).repr
        (ActualRR.genericActualBoundaryEquiv (originalImageRestriction C E N) K
          ((1 : K) ⊗ₜ[𝓞 K] j)) i) = _
  rw [ActualRR.genericActualBoundaryEquiv_tmul]
  rfl

#print axioms originalFirst_mixed_lattice_image
#print axioms originalFirst_matrix_jacobian
#print axioms originalFirstMixedJ_eq_middle
end ArithCoh.Faltings.RiemannRochConstruction
