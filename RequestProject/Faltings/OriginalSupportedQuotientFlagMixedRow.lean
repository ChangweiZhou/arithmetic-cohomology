import RequestProject.Faltings.OriginalSupportedQuotientFlagDeterminant
import Mathlib.MeasureTheory.Constructions.Pi

/-! Literal mixed image of one actual supported-H0 flag row. The integral
section, normalized ideal coordinate, terminal bQ frame and row determinant
are the existing fixed data. No lattice-image or Jacobian equality is supplied. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct Matrix BigOperators Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

abbrev originalQuotientFlagMixedSpace (n : ℕ) :=
  Fin (originalQuotientFlagDetData C E N hN n).rank → mixedEmbedding.mixedSpace K

def originalQuotientFlagMixed (n : ℕ) : originalQuotientCoordinateFlag C E N hN n →ₗ[ℤ]
    originalQuotientFlagMixedSpace C E N hN n :=
  LinearMap.pi fun j => (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
    ((((Finsupp.lapply j).comp (originalQuotientFlagDetData C E N hN n).basis.repr.toLinearMap).restrictScalars ℤ).comp ((TensorProduct.mk (𝓞 K) K
        (originalQuotientCoordinateFlag C E N hN n) 1).restrictScalars ℤ))

def originalQuotientFlagMixedLattice (n : ℕ) :
    Submodule ℤ (originalQuotientFlagMixedSpace C E N hN n) :=
  LinearMap.range (originalQuotientFlagMixed C E N hN n)

variable (i : Fin (originalSupportedQDetData C E N hN).rank)

def originalQuotientFlagIdealMixed : originalQuotientFlagIdeal C E N hN i →ₗ[ℤ]
    (Fin 1 → mixedEmbedding.mixedSpace K) :=
  LinearMap.pi fun _ => (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
    ((originalQuotientFlagIdeal C E N hN i).subtype.restrictScalars ℤ)

private theorem originalQuotientFlagIdeal_repr
    (x : originalQuotientFlagIdeal C E N hN i) (j : Fin 1) :
    (originalQuotientFlagIdealDetData C E N hN i).basis.repr ((1 : K) ⊗ₜ[𝓞 K] x) j =
      (x : K) := by
  change (Basis.singleton (Fin 1) K).repr
    (originalQuotientFlagIdealGenericEquiv C E N hN i ((1 : K) ⊗ₜ[𝓞 K] x)) j = _
  rw [Basis.singleton_repr, originalQuotientFlagIdealGenericEquiv_tmul, one_mul]

def originalQuotientFlagIntegralSplit :=
  (originalQuotientFlagRow C E N hN i).split (originalQuotientFlagSection C E N hN i)

def originalQuotientFlagGenericSplit :=
  genericRowSplit (K := K) (originalQuotientFlagIntegralSplit C E N hN i)

private theorem originalQuotientFlagRowRank :
    (originalQuotientFlagDetData C E N hN i.val).rank + 1 =
      (originalQuotientFlagDetData C E N hN (i.val + 1)).rank :=
  rowRankEquality _ _ (originalQuotientFlagIdealDetData C E N hN i)
    (originalQuotientFlagRow C E N hN i) (originalQuotientFlagSection C E N hN i)

def originalQuotientFlagProductBasis :=
  (finProdBasis (originalQuotientFlagDetData C E N hN i.val).basis
    (originalQuotientFlagIdealDetData C E N hN i).basis).reindex
      (finCongr (originalQuotientFlagRowRank C E N hN i))

def originalQuotientFlagMatrix :=
  LinearMap.toMatrix (originalQuotientFlagProductBasis C E N hN i)
    (originalQuotientFlagDetData C E N hN (i.val + 1)).basis
    (originalQuotientFlagGenericSplit C E N hN i).toLinearMap

def originalQuotientFlagMixedConcat :
    (originalQuotientFlagMixedSpace C E N hN i.val × (Fin 1 → mixedEmbedding.mixedSpace K)) →ₗ[ℝ]
      originalQuotientFlagMixedSpace C E N hN (i.val + 1) where
  toFun x j := Sum.elim x.1 x.2
    (finSumFinEquiv.symm ((finCongr (originalQuotientFlagRowRank C E N hN i)).symm j))
  map_add' x y := by
    funext j
    change Sum.elim (fun k => x.1 k + y.1 k) (fun k => x.2 k + y.2 k)
        (finSumFinEquiv.symm ((finCongr (originalQuotientFlagRowRank C E N hN i)).symm j)) =
      Sum.elim x.1 x.2
        (finSumFinEquiv.symm ((finCongr (originalQuotientFlagRowRank C E N hN i)).symm j)) +
      Sum.elim y.1 y.2
        (finSumFinEquiv.symm ((finCongr (originalQuotientFlagRowRank C E N hN i)).symm j))
    cases finSumFinEquiv.symm ((finCongr (originalQuotientFlagRowRank C E N hN i)).symm j) <;> rfl
  map_smul' r x := by
    funext j
    change Sum.elim (fun k => r • x.1 k) (fun k => r • x.2 k)
        (finSumFinEquiv.symm ((finCongr (originalQuotientFlagRowRank C E N hN i)).symm j)) =
      r • Sum.elim x.1 x.2
        (finSumFinEquiv.symm ((finCongr (originalQuotientFlagRowRank C E N hN i)).symm j))
    cases finSumFinEquiv.symm ((finCongr (originalQuotientFlagRowRank C E N hN i)).symm j) <;> rfl

def originalQuotientFlagMixedCoordinateMap :=
  (Matrix.toLin' ((originalQuotientFlagMatrix C E N hN i).map (mixedEmbedding K))).restrictScalars ℝ

def originalQuotientFlagMixedSplit :=
  (originalQuotientFlagMixedCoordinateMap C E N hN i).comp
    (originalQuotientFlagMixedConcat C E N hN i)

private theorem originalQuotientFlagMixedConcat_integral
    (a : originalQuotientCoordinateFlag C E N hN i.val)
    (b : originalQuotientFlagIdeal C E N hN i) :
    originalQuotientFlagMixedConcat C E N hN i
        (originalQuotientFlagMixed C E N hN i.val a, originalQuotientFlagIdealMixed C E N hN i b) =
      fun j => mixedEmbedding K ((originalQuotientFlagProductBasis C E N hN i).repr
        ((1 : K) ⊗ₜ[𝓞 K] a, (1 : K) ⊗ₜ[𝓞 K] b) j) := by
  funext j
  simp only [originalQuotientFlagProductBasis, finProdBasis, Basis.repr_reindex_apply]
  change Sum.elim _ _
    (finSumFinEquiv.symm ((finCongr (originalQuotientFlagRowRank C E N hN i)).symm j)) = _
  cases finSumFinEquiv.symm ((finCongr (originalQuotientFlagRowRank C E N hN i)).symm j) with
  | inl k => rfl
  | inr k =>
    change mixedEmbedding K (b : K) = mixedEmbedding K
      ((originalQuotientFlagIdealDetData C E N hN i).basis.repr ((1 : K) ⊗ₜ[𝓞 K] b) k)
    rw [originalQuotientFlagIdeal_repr]

theorem originalQuotientFlagMixedSplit_integral
    (a : originalQuotientCoordinateFlag C E N hN i.val)
    (b : originalQuotientFlagIdeal C E N hN i) :
    originalQuotientFlagMixedSplit C E N hN i
        (originalQuotientFlagMixed C E N hN i.val a, originalQuotientFlagIdealMixed C E N hN i b) =
      originalQuotientFlagMixed C E N hN (i.val + 1)
        (originalQuotientFlagIntegralSplit C E N hN i (a,b)) := by
  change (originalQuotientFlagMixedCoordinateMap C E N hN i)
    (originalQuotientFlagMixedConcat C E N hN i
      (originalQuotientFlagMixed C E N hN i.val a, originalQuotientFlagIdealMixed C E N hN i b)) = _
  rw [originalQuotientFlagMixedConcat_integral]
  funext j
  change (((originalQuotientFlagMatrix C E N hN i).map (mixedEmbedding K)) *ᵥ
    (fun k => mixedEmbedding K ((originalQuotientFlagProductBasis C E N hN i).repr
      ((1 : K) ⊗ₜ[𝓞 K] a, (1 : K) ⊗ₜ[𝓞 K] b) k))) j = _
  calc
    _ = mixedEmbedding K (((originalQuotientFlagMatrix C E N hN i) *ᵥ
        (fun k => (originalQuotientFlagProductBasis C E N hN i).repr
          ((1 : K) ⊗ₜ[𝓞 K] a, (1 : K) ⊗ₜ[𝓞 K] b) k)) j) := by
      simpa only [Function.comp_def] using
        (RingHom.map_mulVec (mixedEmbedding K) (originalQuotientFlagMatrix C E N hN i)
          (fun k => (originalQuotientFlagProductBasis C E N hN i).repr
            ((1 : K) ⊗ₜ[𝓞 K] a, (1 : K) ⊗ₜ[𝓞 K] b) k) j).symm
    _ = mixedEmbedding K ((originalQuotientFlagDetData C E N hN (i.val + 1)).basis.repr
        (originalQuotientFlagGenericSplit C E N hN i
          ((1 : K) ⊗ₜ[𝓞 K] a, (1 : K) ⊗ₜ[𝓞 K] b)) j) := by
      exact congrArg (fun v : Fin (originalQuotientFlagDetData C E N hN (i.val + 1)).rank → K =>
        mixedEmbedding K (v j))
        (LinearMap.toMatrix_mulVec_repr (originalQuotientFlagProductBasis C E N hN i)
          (originalQuotientFlagDetData C E N hN (i.val + 1)).basis
          (originalQuotientFlagGenericSplit C E N hN i).toLinearMap
          ((1 : K) ⊗ₜ[𝓞 K] a, (1 : K) ⊗ₜ[𝓞 K] b))
    _ = mixedEmbedding K ((originalQuotientFlagDetData C E N hN (i.val + 1)).basis.repr
        ((1 : K) ⊗ₜ[𝓞 K] originalQuotientFlagIntegralSplit C E N hN i (a,b)) j) := by
      exact congrArg (fun z => mixedEmbedding K
        ((originalQuotientFlagDetData C E N hN (i.val + 1)).basis.repr z j))
        (genericRowSplit_tmul (K := K) (originalQuotientFlagIntegralSplit C E N hN i) (1 : K) a b)
    _ = _ := rfl

/-- Both directions use the retained actual integral split, not a volume hypothesis. -/
theorem originalQuotientFlag_mixed_lattice_image :
    Set.range (originalQuotientFlagMixed C E N hN (i.val + 1)) =
      originalQuotientFlagMixedSplit C E N hN i ''
        (Set.range (originalQuotientFlagMixed C E N hN i.val) ×ˢ
          Set.range (originalQuotientFlagIdealMixed C E N hN i)) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    let ab := (originalQuotientFlagIntegralSplit C E N hN i).symm q
    refine ⟨(originalQuotientFlagMixed C E N hN i.val ab.1,
      originalQuotientFlagIdealMixed C E N hN i ab.2),
      ⟨⟨ab.1, rfl⟩, ⟨ab.2, rfl⟩⟩, ?_⟩
    rw [originalQuotientFlagMixedSplit_integral]
    exact congrArg (originalQuotientFlagMixed C E N hN (i.val + 1))
      ((originalQuotientFlagIntegralSplit C E N hN i).apply_symm_apply q)
  · rintro ⟨⟨u,v⟩, ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩, rfl⟩
    exact ⟨originalQuotientFlagIntegralSplit C E N hN i (a,b),
      (originalQuotientFlagMixedSplit_integral C E N hN i a b).symm⟩

#print axioms originalQuotientFlagMixedSplit_integral
#print axioms originalQuotientFlag_mixed_lattice_image
end ArithCoh.Faltings.RiemannRochConstruction
