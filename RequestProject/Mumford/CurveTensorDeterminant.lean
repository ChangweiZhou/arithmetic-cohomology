module

public import RequestProject.Mumford.TensorDeterminantCharacter
public import RequestProject.Mumford.CurveTensorComplex
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Actual determinant comparison for the signed curve tensor complex

The source is the alternating product of the determinant ratios of the actual
plus and minus terms of `CurveTensorComplex`. Degree one contributes the inverse
ratio. The negative degree-two flip exchanges the two ordinary tensor kernels.
The proved tensor character, intrinsic mixed cancellation, and actual dual
evaluation give the square of the original two-term determinant line.

This is a finite-complex construction. Identifying this actual tensor complex
with geometric cohomology still requires a geometric Künneth comparison.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.CurveTensorDeterminant

open InvolutionSplit EquivariantTensor TensorDeterminantCharacter
open ArithCoh.RelativeCanonical

variable {K V W : Type*} [Field K] [Invertible (2 : K)]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

abbrev PlusZeroDet (r : ℕ) :=
  ⋀[K]^(PlusDegree r) (plusSubmodule (tensorSwap (R := K) (M := V)))
abbrev MinusZeroDet (r : ℕ) :=
  ⋀[K]^(MinusDegree r) (minusSubmodule (tensorSwap (R := K) (M := V)))
abbrev PlusOneDet (r s : ℕ) :=
  ⋀[K]^(r * s) (plusSubmodule (mixedTensorSwap (R := K) (M := V) (N := W)))
abbrev MinusOneDet (r s : ℕ) :=
  ⋀[K]^(r * s) (minusSubmodule (mixedTensorSwap (R := K) (M := V) (N := W)))
abbrev PlusTwoDet (s : ℕ) :=
  ⋀[K]^(MinusDegree s) (plusSubmodule (oddTensorSwap (R := K) (M := W)))
abbrev MinusTwoDet (s : ℕ) :=
  ⋀[K]^(PlusDegree s) (minusSubmodule (oddTensorSwap (R := K) (M := W)))

abbrev DegreeZeroRatio (r : ℕ) :=
  PlusZeroDet (K := K) (V := V) r ⊗[K] Module.Dual K (MinusZeroDet (K := K) (V := V) r)
abbrev DegreeOneInverseRatio (r s : ℕ) :=
  MinusOneDet (K := K) (V := V) (W := W) r s ⊗[K]
    Module.Dual K (PlusOneDet (K := K) (V := V) (W := W) r s)
abbrev DegreeTwoRatio (s : ℕ) :=
  PlusTwoDet (K := K) (W := W) s ⊗[K] Module.Dual K (MinusTwoDet (K := K) (W := W) s)

/-- The alternating product uses the actual signed tensor-complex terms. -/
abbrev SignedTensorDeterminant (r s : ℕ) :=
  (DegreeZeroRatio (K := K) (V := V) r ⊗[K]
    DegreeOneInverseRatio (K := K) (V := V) (W := W) r s) ⊗[K]
      DegreeTwoRatio (K := K) (W := W) s

/-- The genuine determinant line of the underlying two-term model. -/
abbrev CurveDeterminantLine (r s : ℕ) :=
  (⋀[K]^r V) ⊗[K] Module.Dual K (⋀[K]^s W)

/-- An odd invariant tensor is the same actual tensor in the ordinary minus kernel. -/
def oddPlusEquivMinus :
    plusSubmodule (oddTensorSwap (R := K) (M := W)) ≃ₗ[K]
      minusSubmodule (tensorSwap (R := K) (M := W)) where
  toFun x := ⟨x, by rw [← oddTensorSwap_plus]; exact x.property⟩
  invFun x := ⟨x, by rw [oddTensorSwap_plus]; exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An odd anti-invariant tensor is the same actual tensor in the ordinary plus kernel. -/
def oddMinusEquivPlus :
    minusSubmodule (oddTensorSwap (R := K) (M := W)) ≃ₗ[K]
      plusSubmodule (tensorSwap (R := K) (M := W)) where
  toFun x := ⟨x, by rw [← oddTensorSwap_minus]; exact x.property⟩
  invFun x := ⟨x, by rw [oddTensorSwap_minus]; exact x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Degree one cancels intrinsically through the actual negative and positive graphs. -/
def mixedInverseTrivialization {r s : ℕ}
    (b : Module.Basis (Fin r) K V) (c : Module.Basis (Fin s) K W) :
    DegreeOneInverseRatio (K := K) (V := V) (W := W) r s ≃ₗ[K] K :=
  determinantRatioEquiv
    ((mixedTensorBasis b c).map (pairMinusEquiv (TensorProduct.comm K V W)))
    ((pairMinusEquiv (TensorProduct.comm K V W)).symm.trans
      (pairPlusEquiv (TensorProduct.comm K V W)))

theorem mixedInverseTrivialization_basis_independent {r s : ℕ}
    (b b' : Module.Basis (Fin r) K V) (c c' : Module.Basis (Fin s) K W) :
    mixedInverseTrivialization b c = mixedInverseTrivialization b' c' :=
  determinantRatioEquiv_basis_independent _ _ _

section ReverseDual

variable {A B : Type*} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B]

/-- Intrinsic reversed-dual evaluation: `B ⊗ A*` is the dual of `A ⊗ B*`. -/
def reverseDualRatioEquiv : B ⊗[K] Module.Dual K A ≃ₗ[K]
    Module.Dual K (A ⊗[K] Module.Dual K B) :=
  (TensorProduct.comm K B (Module.Dual K A)).trans
    ((TensorProduct.congr (LinearEquiv.refl K (Module.Dual K A))
      (Module.evalEquiv K B)).trans
        (TensorProduct.dualDistribEquiv K A (Module.Dual K B)))

/-- The forward map is actual evaluation, so it has no choice of a line scalar. -/
theorem reverseDualRatioEquiv_tmul (y : B) (φ : Module.Dual K A)
    (x : A) (ψ : Module.Dual K B) :
    reverseDualRatioEquiv (y ⊗ₜ[K] φ) (x ⊗ₜ[K] ψ) = φ x * ψ y := by
  change TensorProduct.dualDistrib K A (Module.Dual K B)
    (φ ⊗ₜ[K] Module.Dual.eval K B y) (x ⊗ₜ[K] ψ) = φ x * ψ y
  rw [TensorProduct.dualDistrib_apply, Module.Dual.eval_apply]

/-- Exterior powers inherit the intrinsic reversed-dual comparison. -/
def reverseExteriorDualRatioEquiv (m n : ℕ) :
    (⋀[K]^n B) ⊗[K] Module.Dual K (⋀[K]^m A) ≃ₗ[K]
      Module.Dual K ((⋀[K]^m A) ⊗[K] Module.Dual K (⋀[K]^n B)) :=
  reverseDualRatioEquiv (K := K) (A := ⋀[K]^m A) (B := ⋀[K]^n B)

end ReverseDual

/-- The actual odd kernels exchange with the two ordinary kernels. -/
def oddKernelRatioEquiv {s : ℕ} :
    DegreeTwoRatio (K := K) (W := W) s ≃ₗ[K]
      MinusZeroDet (K := K) (V := W) s ⊗[K]
        Module.Dual K (PlusZeroDet (K := K) (V := W) s) :=
  TensorProduct.congr (topExteriorEquiv (MinusDegree s) (oddPlusEquivMinus (K := K) (W := W)))
    (topExteriorEquiv (PlusDegree s) (oddMinusEquivPlus (K := K) (W := W))).symm.dualMap

/-- Actual evaluation identifies the reversed ordinary ratio with its dual. -/
def normalReverseDualRatio (s : ℕ) :
    MinusZeroDet (K := K) (V := W) s ⊗[K]
      Module.Dual K (PlusZeroDet (K := K) (V := W) s) ≃ₗ[K]
      Module.Dual K (DegreeZeroRatio (K := K) (V := W) s) := by
  exact reverseExteriorDualRatioEquiv (K := K)
    (A := plusSubmodule (tensorSwap (R := K) (M := W)))
    (B := minusSubmodule (tensorSwap (R := K) (M := W)))
    (PlusDegree s) (MinusDegree s)

/-- The actual odd kernels give the dual of the ordinary determinant ratio. -/
def oddRatioToDualEven (s : ℕ) :
    DegreeTwoRatio (K := K) (W := W) s ≃ₗ[K]
      Module.Dual K (DegreeZeroRatio (K := K) (V := W) s) :=
  (oddKernelRatioEquiv (K := K) (W := W)).trans (normalReverseDualRatio s)

/-- Degree two is the square of the dual of the original degree-one determinant. -/
def oddDeterminantRatioEquiv {s : ℕ} (c : Module.Basis (Fin s) K W) :
    DegreeTwoRatio (K := K) (W := W) s ≃ₗ[K]
      Module.Dual K (⋀[K]^s W) ⊗[K] Module.Dual K (⋀[K]^s W) :=
  (oddRatioToDualEven s).trans
    (((tensorDeterminantRatioEquiv c).symm.dualMap).trans
      (TensorProduct.dualDistribEquiv K (⋀[K]^s W) (⋀[K]^s W)).symm)

theorem oddDeterminantRatioEquiv_basis_independent {s : ℕ}
    (c c' : Module.Basis (Fin s) K W) :
    oddDeterminantRatioEquiv c = oddDeterminantRatioEquiv c' := by
  unfold oddDeterminantRatioEquiv
  rw [tensorDeterminantRatioEquiv_basis_independent c c']

section Assembly

variable {A₀ A₁ A₂ D E : Type*}
  [AddCommMonoid A₀] [Module K A₀] [AddCommMonoid A₁] [Module K A₁]
  [AddCommMonoid A₂] [Module K A₂] [AddCommMonoid D] [Module K D]
  [AddCommMonoid E] [Module K E]

/-- Actual component equivalences assemble by the usual tensor symmetries. -/
def assembleRatios (e₀ : A₀ ≃ₗ[K] D ⊗[K] D) (e₁ : A₁ ≃ₗ[K] K)
    (e₂ : A₂ ≃ₗ[K] E ⊗[K] E) :
    (A₀ ⊗[K] A₁) ⊗[K] A₂ ≃ₗ[K] (D ⊗[K] E) ⊗[K] (D ⊗[K] E) :=
  (TensorProduct.congr (TensorProduct.congr e₀ e₁) e₂).trans
    ((TensorProduct.congr (TensorProduct.rid K (D ⊗[K] D))
      (LinearEquiv.refl K (E ⊗[K] E))).trans (TensorProduct.tensorTensorTensorComm K D D E E))

theorem assembleRatios_congr (e₀ e₀' : A₀ ≃ₗ[K] D ⊗[K] D) (e₁ e₁' : A₁ ≃ₗ[K] K)
    (e₂ e₂' : A₂ ≃ₗ[K] E ⊗[K] E) (h₀ : e₀ = e₀') (h₁ : e₁ = e₁') (h₂ : e₂ = e₂') :
    assembleRatios e₀ e₁ e₂ = assembleRatios e₀' e₁' e₂' := by
  cases h₀
  cases h₁
  cases h₂
  rfl

end Assembly

/-- The actual signed tensor determinant is the square of the two-term determinant line. -/
def curveTensorDeterminantEquiv {r s : ℕ}
    (b : Module.Basis (Fin r) K V) (c : Module.Basis (Fin s) K W) :
    SignedTensorDeterminant (K := K) (V := V) (W := W) r s ≃ₗ[K]
      CurveDeterminantLine (K := K) (V := V) (W := W) r s ⊗[K]
        CurveDeterminantLine (K := K) (V := V) (W := W) r s :=
  assembleRatios (tensorDeterminantRatioEquiv b) (mixedInverseTrivialization b c)
    (oddDeterminantRatioEquiv c)

/-- Every component map is already basis independent; reassociation introduces no choices. -/
theorem curveTensorDeterminantEquiv_basis_independent {r s : ℕ}
    (b b' : Module.Basis (Fin r) K V) (c c' : Module.Basis (Fin s) K W) :
    curveTensorDeterminantEquiv b c = curveTensorDeterminantEquiv b' c' := by
  unfold curveTensorDeterminantEquiv
  exact assembleRatios_congr _ _ _ _ _ _
    (tensorDeterminantRatioEquiv_basis_independent b b')
    (mixedInverseTrivialization_basis_independent b b' c c')
    (oddDeterminantRatioEquiv_basis_independent c c')

/-- The assembled comparison sends actual component tensors to the ordinary squared line. -/
theorem curveTensorDeterminantEquiv_component_tensors {r s : ℕ}
    (b : Module.Basis (Fin r) K V) (c : Module.Basis (Fin s) K W)
    (x y : ⋀[K]^r V) (φ ψ : Module.Dual K (⋀[K]^s W)) :
    curveTensorDeterminantEquiv b c
      (((tensorDeterminantRatioEquiv b).symm (x ⊗ₜ[K] y) ⊗ₜ[K]
        (mixedInverseTrivialization b c).symm 1) ⊗ₜ[K]
          (oddDeterminantRatioEquiv c).symm (φ ⊗ₜ[K] ψ)) =
      (x ⊗ₜ[K] φ) ⊗ₜ[K] (y ⊗ₜ[K] ψ) := by
  simp only [curveTensorDeterminantEquiv, assembleRatios, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply, TensorProduct.rid_tmul,
    one_smul, LinearEquiv.refl_apply, TensorProduct.tensorTensorTensorComm_tmul]

end ArithCoh.Mumford.CurveTensorDeterminant
