module

public import RequestProject.Mumford.EquivariantTensor
public import Mathlib.LinearAlgebra.Prod

/-!
# The actual signed tensor square of a two-term curve model

The differentials of a two-term model produce a three-term tensor complex.
The degree-zero swap, mixed degree-one swap, and negative degree-two swap
commute with its actual differentials. The plus and minus subcomplexes are
constructed by restriction. Geometric Künneth remains a separate comparison.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.CurveTensorComplex

open EquivariantTensor InvolutionSplit

variable {R V W : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

abbrev DegreeZero := V ⊗[R] V
abbrev DegreeOne := (V ⊗[R] W) × (W ⊗[R] V)
abbrev DegreeTwo := W ⊗[R] W

/-- Both degree-zero Leibniz terms have positive sign. -/
def differentialZero (d : V →ₗ[R] W) :
    DegreeZero (R := R) (V := V) →ₗ[R] DegreeOne (R := R) (V := V) (W := W) :=
  (d.lTensor V).prod (d.rTensor V)

/-- The degree-one Leibniz terms have opposite signs. -/
def differentialOne (d : V →ₗ[R] W) :
    DegreeOne (R := R) (V := V) (W := W) →ₗ[R] DegreeTwo (R := R) (W := W) :=
  (d.rTensor W).coprod (-(d.lTensor W))

@[simp] theorem differentialZero_tmul (d : V →ₗ[R] W) (a b : V) :
    differentialZero d (a ⊗ₜ[R] b) = (a ⊗ₜ[R] d b, d a ⊗ₜ[R] b) := rfl

@[simp] theorem differentialOne_apply (d : V →ₗ[R] W)
    (x : V ⊗[R] W) (y : W ⊗[R] V) :
    differentialOne d (x, y) = d.rTensor W x - d.lTensor W y := rfl

/-- This is an actual complex, proved from the tensor maps. -/
theorem differential_squared (d : V →ₗ[R] W) :
    (differentialOne d).comp (differentialZero d) = 0 := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [LinearMap.comp_apply, differentialZero_tmul, differentialOne_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, sub_self, LinearMap.zero_apply]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

theorem differentialZero_swap (d : V →ₗ[R] W) :
    (differentialZero d).comp tensorSwap = mixedTensorSwap.comp (differentialZero d) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

theorem differentialOne_swap (d : V →ₗ[R] W) :
    (differentialOne d).comp mixedTensorSwap = oddTensorSwap.comp (differentialOne d) := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  have hx : (d.lTensor W) ((TensorProduct.comm R V W) x) =
      tensorSwap ((d.rTensor W) x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  have hy : (d.rTensor W) ((TensorProduct.comm R W V) y) =
      tensorSwap ((d.lTensor W) y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  change (d.rTensor W) ((TensorProduct.comm R W V) y) -
      (d.lTensor W) ((TensorProduct.comm R V W) x) =
    -tensorSwap ((d.rTensor W) x - (d.lTensor W) y)
  rw [hx, hy, map_sub, neg_sub]

def plusDifferentialZero (d : V →ₗ[R] W) :
    plusSubmodule (tensorSwap (R := R) (M := V)) →ₗ[R]
      plusSubmodule (mixedTensorSwap (R := R) (M := V) (N := W)) :=
  plusMap _ _ (differentialZero d) (differentialZero_swap d)

def plusDifferentialOne (d : V →ₗ[R] W) :
    plusSubmodule (mixedTensorSwap (R := R) (M := V) (N := W)) →ₗ[R]
      plusSubmodule (oddTensorSwap (R := R) (M := W)) :=
  plusMap _ _ (differentialOne d) (differentialOne_swap d)

def minusDifferentialZero (d : V →ₗ[R] W) :
    minusSubmodule (tensorSwap (R := R) (M := V)) →ₗ[R]
      minusSubmodule (mixedTensorSwap (R := R) (M := V) (N := W)) :=
  minusMap _ _ (differentialZero d) (differentialZero_swap d)

def minusDifferentialOne (d : V →ₗ[R] W) :
    minusSubmodule (mixedTensorSwap (R := R) (M := V) (N := W)) →ₗ[R]
      minusSubmodule (oddTensorSwap (R := R) (M := W)) :=
  minusMap _ _ (differentialOne d) (differentialOne_swap d)

theorem plusDifferential_squared (d : V →ₗ[R] W) :
    (plusDifferentialOne d).comp (plusDifferentialZero d) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (differential_squared d) x.val

theorem minusDifferential_squared (d : V →ₗ[R] W) :
    (minusDifferentialOne d).comp (minusDifferentialZero d) = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact LinearMap.congr_fun (differential_squared d) x.val

end ArithCoh.Mumford.CurveTensorComplex
