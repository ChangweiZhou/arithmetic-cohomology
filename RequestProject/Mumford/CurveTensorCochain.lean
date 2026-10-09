module

public import RequestProject.Mumford.CurveTensorComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! The signed tensor square as an actual bounded cochain complex. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject

namespace ArithCoh.Mumford.CurveTensorComplex

universe u
variable {R V W : Type u} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

def tensorSquareObjects : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R (DegreeZero (R := R) (V := V))
  | 1 => ModuleCat.of R (DegreeOne (R := R) (V := V) (W := W))
  | 2 => ModuleCat.of R (DegreeTwo (R := R) (W := W))
  | _ + 3 => 0

def tensorSquareDifferential (d : V →ₗ[R] W) :
    ∀ q, tensorSquareObjects (R := R) (V := V) (W := W) q ⟶
      tensorSquareObjects (R := R) (V := V) (W := W) (q + 1)
  | 0 => ModuleCat.ofHom (differentialZero d)
  | 1 => ModuleCat.ofHom (differentialOne d)
  | _ + 2 => 0

/-- This retains the real degree-two module of the tensor square. -/
def tensorSquareCochain (d : V →ₗ[R] W) : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of _ (tensorSquareDifferential d) (fun q => by
    cases q with
    | zero =>
      apply ModuleCat.hom_ext
      exact differential_squared d
    | succ q => cases q <;> simp [tensorSquareDifferential])

@[simp] theorem tensorSquareCochain_d_zero (d : V →ₗ[R] W) :
    (tensorSquareCochain d).d 0 1 = ModuleCat.ofHom (differentialZero d) := by
  simp [tensorSquareCochain, CochainComplex.of, tensorSquareDifferential]

@[simp] theorem tensorSquareCochain_d_one (d : V →ₗ[R] W) :
    (tensorSquareCochain d).d 1 2 = ModuleCat.ofHom (differentialOne d) := by
  simp [tensorSquareCochain, CochainComplex.of, tensorSquareDifferential]

/-- Factor interchange is an actual chain map, including the Koszul sign. -/
def tensorSquareCochainSwap (d : V →ₗ[R] W) : tensorSquareCochain d ⟶ tensorSquareCochain d where
  f
    | 0 => ModuleCat.ofHom (EquivariantTensor.tensorSwap (M := V))
    | 1 => ModuleCat.ofHom (EquivariantTensor.mixedTensorSwap (M := V) (N := W))
    | 2 => ModuleCat.ofHom (EquivariantTensor.oddTensorSwap (M := W))
    | _ + 3 => 𝟙 _
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    cases i with
    | zero =>
      apply ModuleCat.hom_ext
      exact differentialZero_swap d
    | succ i =>
      cases i with
      | zero =>
        apply ModuleCat.hom_ext
        exact differentialOne_swap d
      | succ i =>
        simp [tensorSquareCochain, CochainComplex.of, tensorSquareDifferential]

theorem tensorSquareCochainSwap_squared (d : V →ₗ[R] W) :
    tensorSquareCochainSwap d ≫ tensorSquareCochainSwap d = 𝟙 (tensorSquareCochain d) := by
  apply HomologicalComplex.Hom.ext
  funext i
  cases i with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact EquivariantTensor.tensorSwap_involutive
  | succ i =>
    cases i with
    | zero =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact EquivariantTensor.mixedTensorSwap_involutive
    | succ i =>
      cases i with
      | zero =>
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        exact EquivariantTensor.oddTensorSwap_involutive
      | succ i => simp [tensorSquareCochainSwap]

/-- Its inverse is the same actual chain map. -/
def tensorSquareCochainSwapIso (d : V →ₗ[R] W) : tensorSquareCochain d ≅ tensorSquareCochain d where
  hom := tensorSquareCochainSwap d
  inv := tensorSquareCochainSwap d
  hom_inv_id := tensorSquareCochainSwap_squared d
  inv_hom_id := tensorSquareCochainSwap_squared d

end ArithCoh.Mumford.CurveTensorComplex
