module

public import RequestProject.Mumford.TensorDeterminantCharacter

/-! Actual naturality of the tensor determinant comparison. This is kept
separate from the determinant-character and basis-independence construction. -/

@[expose] public section
noncomputable section
open scoped TensorProduct BigOperators
namespace ArithCoh.Mumford.TensorDeterminantCharacter
open InvolutionSplit EquivariantTensor TensorEigenspaceBasis
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Invertible (2 : K)]

/-- The actual dual exterior transport preserves coordinates in the transported frame. -/
theorem dualDeterminantFrame_transport {W W' : Type*} [AddCommGroup W] [Module K W]
    [AddCommGroup W'] [Module K W'] {m : ℕ} (b : Module.Basis (Fin m) K W)
    (e : W ≃ₗ[K] W') (φ : Module.Dual K (⋀[K]^m W)) :
    dualDeterminantFrame (b.map e) ((topExteriorEquiv m e).symm.dualMap φ) =
      dualDeterminantFrame b φ := by
  have hg : topExteriorEquiv m e ((determinantFrame b).symm 1) =
      (determinantFrame (b.map e)).symm 1 := by
    apply (determinantFrame (b.map e)).injective
    rw [determinantFrame_topExteriorEquiv, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  simp only [dualDeterminantFrame_apply, LinearEquiv.dualMap_apply]
  rw [← hg, LinearEquiv.symm_apply_apply]

/-- The actual exterior tensor square preserves the transported determinant coordinate. -/
theorem determinantSquareFrame_transport {n : ℕ} (b : Module.Basis (Fin n) K V)
    (f : V ≃ₗ[K] V) (t : (⋀[K]^n V) ⊗[K] (⋀[K]^n V)) :
    determinantSquareFrame (b.map f)
      (TensorProduct.congr (topExteriorEquiv n f) (topExteriorEquiv n f) t) =
        determinantSquareFrame b t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [(TensorProduct.congr (topExteriorEquiv n f) (topExteriorEquiv n f)).map_zero,
      (determinantSquareFrame (b.map f)).map_zero, (determinantSquareFrame b).map_zero]
  | tmul x y =>
    rw [TensorProduct.congr_tmul, determinantSquareFrame_tmul, determinantSquareFrame_tmul,
      determinantFrame_topExteriorEquiv, determinantFrame_topExteriorEquiv]
  | add x y hx hy =>
    simp only [(TensorProduct.congr (topExteriorEquiv n f) (topExteriorEquiv n f)).map_add,
      (determinantSquareFrame (b.map f)).map_add, (determinantSquareFrame b).map_add, hx, hy]

/-- The actual plus exterior action preserves the transported tensor-basis coordinate. -/
theorem tensorPlusDeterminantFrame_transport {n : ℕ} (b : Module.Basis (Fin n) K V)
    (f : V ≃ₗ[K] V)
    (x : ⋀[K]^(PlusDegree n) (plusSubmodule (tensorSwap (R := K) (M := V)))) :
    determinantFrame (plusFinBasis (b.map f))
      (topExteriorEquiv (PlusDegree n) (tensorPlusEquiv f) x) =
      determinantFrame (plusFinBasis b) x := by
  rw [← plusFinBasis_map]
  exact determinantFrame_topExteriorEquiv (plusFinBasis b) (tensorPlusEquiv f) x

/-- The actual inverse minus dual action preserves the transported dual coordinate. -/
theorem tensorMinusDualDeterminantFrame_transport {n : ℕ} (b : Module.Basis (Fin n) K V)
    (f : V ≃ₗ[K] V)
    (φ : Module.Dual K (⋀[K]^(MinusDegree n)
      (minusSubmodule (tensorSwap (R := K) (M := V))))) :
    dualDeterminantFrame (minusFinBasis (b.map f))
      ((topExteriorEquiv (MinusDegree n) (tensorMinusEquiv f)).symm.dualMap φ) =
      dualDeterminantFrame (minusFinBasis b) φ := by
  rw [← minusFinBasis_map]
  exact dualDeterminantFrame_transport (minusFinBasis b) (tensorMinusEquiv f) φ

/-- Pure tensors intertwine the actual exterior actions in a transported frame. -/
theorem tensorDeterminantRatioEquiv_transport_tmul {n : ℕ} (b : Module.Basis (Fin n) K V)
    (f : V ≃ₗ[K] V)
    (x : ⋀[K]^(PlusDegree n) (plusSubmodule (tensorSwap (R := K) (M := V))))
    (φ : Module.Dual K (⋀[K]^(MinusDegree n)
      (minusSubmodule (tensorSwap (R := K) (M := V))))) :
    tensorDeterminantRatioEquiv (b.map f)
      (TensorProduct.congr (topExteriorEquiv (PlusDegree n) (tensorPlusEquiv f))
        (topExteriorEquiv (MinusDegree n) (tensorMinusEquiv f)).symm.dualMap (x ⊗ₜ[K] φ)) =
      TensorProduct.congr (topExteriorEquiv n f) (topExteriorEquiv n f)
        (tensorDeterminantRatioEquiv b (x ⊗ₜ[K] φ)) := by
  apply (determinantSquareFrame (b.map f)).injective
  calc
    _ = determinantFrame (plusFinBasis (b.map f))
          (topExteriorEquiv (PlusDegree n) (tensorPlusEquiv f) x) *
        dualDeterminantFrame (minusFinBasis (b.map f))
          ((topExteriorEquiv (MinusDegree n) (tensorMinusEquiv f)).symm.dualMap φ) := by
      exact (congrArg (fun t => determinantSquareFrame (b.map f)
        (tensorDeterminantRatioEquiv (b.map f) t))
        (TensorProduct.congr_tmul
          (topExteriorEquiv (PlusDegree n) (tensorPlusEquiv f))
          (topExteriorEquiv (MinusDegree n) (tensorMinusEquiv f)).symm.dualMap x φ)).trans
            (tensorDeterminantRatioEquiv_coordinate (b.map f) _ _)
    _ = determinantFrame (plusFinBasis b) x *
        dualDeterminantFrame (minusFinBasis b) φ :=
      congrArg₂ (· * ·) (tensorPlusDeterminantFrame_transport b f x)
        (tensorMinusDualDeterminantFrame_transport b f φ)
    _ = determinantSquareFrame b (tensorDeterminantRatioEquiv b (x ⊗ₜ[K] φ)) :=
      (tensorDeterminantRatioEquiv_coordinate b x φ).symm
    _ = determinantSquareFrame (b.map f)
        (TensorProduct.congr (topExteriorEquiv n f) (topExteriorEquiv n f)
          (tensorDeterminantRatioEquiv b (x ⊗ₜ[K] φ))) :=
      (determinantSquareFrame_transport b f (tensorDeterminantRatioEquiv b (x ⊗ₜ[K] φ))).symm

/-- Pure-tensor compatibility extends to equality of the actual linear maps. -/
theorem tensorDeterminantRatioEquiv_transport {n : ℕ} (b : Module.Basis (Fin n) K V)
    (f : V ≃ₗ[K] V)
    (t : (⋀[K]^(PlusDegree n) (plusSubmodule (tensorSwap (R := K) (M := V)))) ⊗[K]
      Module.Dual K (⋀[K]^(MinusDegree n)
        (minusSubmodule (tensorSwap (R := K) (M := V))))) :
    tensorDeterminantRatioEquiv (b.map f)
      (TensorProduct.congr (topExteriorEquiv (PlusDegree n) (tensorPlusEquiv f))
        (topExteriorEquiv (MinusDegree n) (tensorMinusEquiv f)).symm.dualMap t) =
      TensorProduct.congr (topExteriorEquiv n f) (topExteriorEquiv n f)
        (tensorDeterminantRatioEquiv b t) := by
  have h : (tensorDeterminantRatioEquiv (b.map f)).toLinearMap.comp
      (TensorProduct.congr (topExteriorEquiv (PlusDegree n) (tensorPlusEquiv f))
        (topExteriorEquiv (MinusDegree n) (tensorMinusEquiv f)).symm.dualMap).toLinearMap =
      (TensorProduct.congr (topExteriorEquiv n f) (topExteriorEquiv n f)).toLinearMap.comp
        (tensorDeterminantRatioEquiv b).toLinearMap := by
    apply TensorProduct.ext'
    intro x φ
    exact tensorDeterminantRatioEquiv_transport_tmul b f x φ
  exact LinearMap.congr_fun h t

/-- The basis-independent determinant-ratio equivalence intertwines the actual actions.
The source dual transforms by precomposition with the inverse minus action. -/
theorem tensorDeterminantRatioEquiv_natural {n : ℕ} (b : Module.Basis (Fin n) K V)
    (f : V ≃ₗ[K] V)
    (t : (⋀[K]^(PlusDegree n) (plusSubmodule (tensorSwap (R := K) (M := V)))) ⊗[K]
      Module.Dual K (⋀[K]^(MinusDegree n)
        (minusSubmodule (tensorSwap (R := K) (M := V))))) :
    tensorDeterminantRatioEquiv b
      (TensorProduct.congr (topExteriorEquiv (PlusDegree n) (tensorPlusEquiv f))
        (topExteriorEquiv (MinusDegree n) (tensorMinusEquiv f)).symm.dualMap t) =
      TensorProduct.congr (topExteriorEquiv n f) (topExteriorEquiv n f)
        (tensorDeterminantRatioEquiv b t) := by
  exact (DFunLike.congr_fun (tensorDeterminantRatioEquiv_basis_independent b (b.map f))
    (TensorProduct.congr (topExteriorEquiv (PlusDegree n) (tensorPlusEquiv f))
      (topExteriorEquiv (MinusDegree n) (tensorMinusEquiv f)).symm.dualMap t)).trans
        (tensorDeterminantRatioEquiv_transport b f t)


end ArithCoh.Mumford.TensorDeterminantCharacter
