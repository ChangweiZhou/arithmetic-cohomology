module

public import RequestProject.Mumford.CurveTensorCochain
public import RequestProject.SerreLambda.TwoTermCochainMaps
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Actual maps of the signed curve tensor complex

A genuine two-term cochain map induces a genuine three-term cochain map on its
signed tensor square. The maps commute with factor interchange, including the
negative degree-two flip. This construction uses the actual differentials and
retains the degree-two term; it assumes no geometric Künneth comparison.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject

namespace ArithCoh.Mumford.CurveTensorComplex

open EquivariantTensor

universe u
variable {R P0 P1 Q0 Q1 S0 S1 : Type u} [CommRing R]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}

def tensorMapZero (f : TwoTermHom dP dQ) :
    DegreeZero (R := R) (V := P0) →ₗ[R] DegreeZero (R := R) (V := Q0) :=
  TensorProduct.map f.f0 f.f0

def tensorMapOne (f : TwoTermHom dP dQ) :
    DegreeOne (R := R) (V := P0) (W := P1) →ₗ[R]
      DegreeOne (R := R) (V := Q0) (W := Q1) :=
  (TensorProduct.map f.f0 f.f1).prodMap (TensorProduct.map f.f1 f.f0)

def tensorMapTwo (f : TwoTermHom dP dQ) :
    DegreeTwo (R := R) (W := P1) →ₗ[R] DegreeTwo (R := R) (W := Q1) :=
  TensorProduct.map f.f1 f.f1

@[simp] theorem tensorMapZero_tmul (f : TwoTermHom dP dQ) (x y : P0) :
    tensorMapZero f (x ⊗ₜ[R] y) = f.f0 x ⊗ₜ[R] f.f0 y := rfl

@[simp] theorem tensorMapOne_apply (f : TwoTermHom dP dQ)
    (x : P0 ⊗[R] P1) (y : P1 ⊗[R] P0) :
    tensorMapOne f (x, y) = (TensorProduct.map f.f0 f.f1 x,
      TensorProduct.map f.f1 f.f0 y) := rfl

@[simp] theorem tensorMapTwo_tmul (f : TwoTermHom dP dQ) (x y : P1) :
    tensorMapTwo f (x ⊗ₜ[R] y) = f.f1 x ⊗ₜ[R] f.f1 y := rfl

theorem tensorMapZero_comm (f : TwoTermHom dP dQ) :
    (differentialZero dQ).comp (tensorMapZero f) =
      (tensorMapOne f).comp (differentialZero dP) := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply, tensorMapZero_tmul, differentialZero_tmul,
    tensorMapOne_apply, TensorProduct.map_tmul, f.comm_apply]

theorem tensorMapOne_comm (f : TwoTermHom dP dQ) :
    (differentialOne dQ).comp (tensorMapOne f) =
      (tensorMapTwo f).comp (differentialOne dP) := by
  have hx : (dQ.rTensor Q1).comp (TensorProduct.map f.f0 f.f1) =
      (TensorProduct.map f.f1 f.f1).comp (dP.rTensor P1) := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
      f.comm_apply]
  have hy : (dQ.lTensor Q1).comp (TensorProduct.map f.f1 f.f0) =
      (TensorProduct.map f.f1 f.f1).comp (dP.lTensor P1) := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
      f.comm_apply]
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change dQ.rTensor Q1 (TensorProduct.map f.f0 f.f1 x) -
      dQ.lTensor Q1 (TensorProduct.map f.f1 f.f0 y) =
    TensorProduct.map f.f1 f.f1 (dP.rTensor P1 x - dP.lTensor P1 y)
  rw [map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply, hx, hy]
  rfl

theorem tensorMapZero_swap (f : TwoTermHom dP dQ) :
    (tensorMapZero f).comp (tensorSwap (M := P0)) =
      (tensorSwap (M := Q0)).comp (tensorMapZero f) :=
  TensorProduct.map_comp_comm_eq f.f0 f.f0

theorem tensorMapOne_swap (f : TwoTermHom dP dQ) :
    (tensorMapOne f).comp (mixedTensorSwap (M := P0) (N := P1)) =
      (mixedTensorSwap (M := Q0) (N := Q1)).comp (tensorMapOne f) := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change (TensorProduct.map f.f0 f.f1 (TensorProduct.comm R P1 P0 y),
      TensorProduct.map f.f1 f.f0 (TensorProduct.comm R P0 P1 x)) =
    (TensorProduct.comm R Q1 Q0 (TensorProduct.map f.f1 f.f0 y),
      TensorProduct.comm R Q0 Q1 (TensorProduct.map f.f0 f.f1 x))
  rw [TensorProduct.map_comm, TensorProduct.map_comm]

theorem tensorMapTwo_swap (f : TwoTermHom dP dQ) :
    (tensorMapTwo f).comp (oddTensorSwap (M := P1)) =
      (oddTensorSwap (M := Q1)).comp (tensorMapTwo f) := by
  apply LinearMap.ext
  intro x
  change TensorProduct.map f.f1 f.f1 (-(TensorProduct.comm R P1 P1 x)) =
    -(TensorProduct.comm R Q1 Q1 (TensorProduct.map f.f1 f.f1 x))
  rw [map_neg, TensorProduct.map_comm]

/-- The actual signed tensor square of an actual two-term cochain map. -/
def tensorSquareCochainMap (f : TwoTermHom dP dQ) :
    tensorSquareCochain dP ⟶ tensorSquareCochain dQ where
  f
    | 0 => ModuleCat.ofHom (tensorMapZero f)
    | 1 => ModuleCat.ofHom (tensorMapOne f)
    | 2 => ModuleCat.ofHom (tensorMapTwo f)
    | _ + 3 => 0
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    cases i with
    | zero =>
      apply ModuleCat.hom_ext
      exact tensorMapZero_comm f
    | succ i =>
      cases i with
      | zero =>
        apply ModuleCat.hom_ext
        exact tensorMapOne_comm f
      | succ i =>
        simp [tensorSquareCochain, CochainComplex.of, tensorSquareDifferential]

@[simp] theorem tensorSquareCochainMap_zero (f : TwoTermHom dP dQ) :
    (tensorSquareCochainMap f).f 0 = ModuleCat.ofHom (tensorMapZero f) := rfl

@[simp] theorem tensorSquareCochainMap_one (f : TwoTermHom dP dQ) :
    (tensorSquareCochainMap f).f 1 = ModuleCat.ofHom (tensorMapOne f) := rfl

@[simp] theorem tensorSquareCochainMap_two (f : TwoTermHom dP dQ) :
    (tensorSquareCochainMap f).f 2 = ModuleCat.ofHom (tensorMapTwo f) := rfl

/-- Signed factor interchange is natural for the constructed cochain maps. -/
theorem tensorSquareCochainMap_swap (f : TwoTermHom dP dQ) :
    tensorSquareCochainMap f ≫ tensorSquareCochainSwap dQ =
      tensorSquareCochainSwap dP ≫ tensorSquareCochainMap f := by
  apply HomologicalComplex.Hom.ext
  funext i
  cases i with
  | zero =>
    apply ModuleCat.hom_ext
    exact (tensorMapZero_swap f).symm
  | succ i =>
    cases i with
    | zero =>
      apply ModuleCat.hom_ext
      exact (tensorMapOne_swap f).symm
    | succ i =>
      cases i with
      | zero =>
        apply ModuleCat.hom_ext
        exact (tensorMapTwo_swap f).symm
      | succ i => simp [tensorSquareCochainMap, tensorSquareCochainSwap]

@[simp] theorem tensorSquareCochainMap_id :
    tensorSquareCochainMap (TwoTermHom.id dP) = 𝟙 (tensorSquareCochain dP) := by
  apply HomologicalComplex.Hom.ext
  funext i
  cases i with
  | zero =>
    apply ModuleCat.hom_ext
    exact TensorProduct.map_id
  | succ i =>
    cases i with
    | zero =>
      apply ModuleCat.hom_ext
      change (TensorProduct.map (LinearMap.id : P0 →ₗ[R] P0)
        (LinearMap.id : P1 →ₗ[R] P1)).prodMap
        (TensorProduct.map (LinearMap.id : P1 →ₗ[R] P1)
          (LinearMap.id : P0 →ₗ[R] P0)) = LinearMap.id
      simp [tensorMapOne, TensorProduct.map_id, LinearMap.prodMap_id]
    | succ i =>
      cases i with
      | zero =>
        apply ModuleCat.hom_ext
        exact TensorProduct.map_id
      | succ i =>
        simp [tensorSquareCochainMap, tensorSquareCochain, CochainComplex.of,
          tensorSquareObjects]

@[simp] theorem tensorSquareCochainMap_comp (g : TwoTermHom dQ dS)
    (f : TwoTermHom dP dQ) :
    tensorSquareCochainMap (g.comp f) = tensorSquareCochainMap f ≫ tensorSquareCochainMap g := by
  apply HomologicalComplex.Hom.ext
  funext i
  cases i with
  | zero =>
    apply ModuleCat.hom_ext
    exact TensorProduct.map_comp _ _ _ _
  | succ i =>
    cases i with
    | zero =>
      apply ModuleCat.hom_ext
      change tensorMapOne (g.comp f) = (tensorMapOne g).comp (tensorMapOne f)
      simp only [tensorMapOne, TwoTermHom.comp_f0, TwoTermHom.comp_f1,
        TensorProduct.map_comp, LinearMap.prodMap_comp]
    | succ i =>
      cases i with
      | zero =>
        apply ModuleCat.hom_ext
        exact TensorProduct.map_comp _ _ _ _
      | succ i => simp [tensorSquareCochainMap]

section TensorHomotopy

variable {f g : TwoTermHom dP dQ}

/-- The degree-one-to-zero component of `h ⊗ f + g ⊗ h`. -/
def tensorHomotopyOne (H : TwoTermHomotopy f g) :
    DegreeOne (R := R) (V := P0) (W := P1) →ₗ[R] DegreeZero (R := R) (V := Q0) :=
  (TensorProduct.map g.f0 H.h).coprod (TensorProduct.map H.h f.f0)

/-- The second summand acquires the Koszul minus sign on degree-one first factors. -/
def tensorHomotopyTwo (H : TwoTermHomotopy f g) :
    DegreeTwo (R := R) (W := P1) →ₗ[R] DegreeOne (R := R) (V := Q0) (W := Q1) :=
  (TensorProduct.map H.h f.f1).prod (-(TensorProduct.map g.f1 H.h))

@[simp] theorem tensorHomotopyOne_apply (H : TwoTermHomotopy f g)
    (x : P0 ⊗[R] P1) (y : P1 ⊗[R] P0) :
    tensorHomotopyOne H (x, y) =
      TensorProduct.map g.f0 H.h x + TensorProduct.map H.h f.f0 y := rfl

@[simp] theorem tensorHomotopyTwo_tmul (H : TwoTermHomotopy f g) (x y : P1) :
    tensorHomotopyTwo H (x ⊗ₜ[R] y) =
      (H.h x ⊗ₜ[R] f.f1 y, -(g.f1 x ⊗ₜ[R] H.h y)) := rfl

theorem tensorHomotopy_zero (H : TwoTermHomotopy f g) :
    tensorMapZero f - tensorMapZero g = (tensorHomotopyOne H).comp (differentialZero dP) := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, tensorMapZero_tmul,
    differentialZero_tmul, tensorHomotopyOne_apply, TensorProduct.map_tmul]
  rw [← H.h0_apply x, ← H.h0_apply y, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

theorem tensorHomotopy_two (H : TwoTermHomotopy f g) :
    tensorMapTwo f - tensorMapTwo g = (differentialOne dQ).comp (tensorHomotopyTwo H) := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, tensorMapTwo_tmul,
    tensorHomotopyTwo_tmul, differentialOne_apply, LinearMap.rTensor_tmul,
    map_neg, LinearMap.lTensor_tmul, sub_neg_eq_add]
  rw [← H.h1_apply x, ← H.h1_apply y, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

theorem tensorHomotopy_one (H : TwoTermHomotopy f g) :
    tensorMapOne f - tensorMapOne g =
      (tensorHomotopyTwo H).comp (differentialOne dP) +
        (differentialZero dQ).comp (tensorHomotopyOne H) := by
  apply LinearMap.prod_ext
  · apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.sub_apply,
      LinearMap.add_apply, tensorMapOne_apply, differentialOne_apply,
      tensorHomotopyOne_apply, map_zero, sub_zero, add_zero,
      TensorProduct.map_tmul, LinearMap.rTensor_tmul,
      tensorHomotopyTwo_tmul, differentialZero_tmul]
    apply Prod.ext
    · change f.f0 x ⊗ₜ[R] f.f1 y - g.f0 x ⊗ₜ[R] g.f1 y =
        H.h (dP x) ⊗ₜ[R] f.f1 y + g.f0 x ⊗ₜ[R] dQ (H.h y)
      rw [← H.h0_apply x, ← H.h1_apply y, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    · change 0 = -(g.f1 (dP x) ⊗ₜ[R] H.h y) + dQ (g.f0 x) ⊗ₜ[R] H.h y
      rw [g.comm_apply, neg_add_cancel]
  · apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.sub_apply,
      LinearMap.add_apply, tensorMapOne_apply, differentialOne_apply,
      tensorHomotopyOne_apply, map_zero, zero_sub, zero_add,
      TensorProduct.map_tmul, LinearMap.lTensor_tmul, map_neg,
      tensorHomotopyTwo_tmul, differentialZero_tmul]
    apply Prod.ext
    · change 0 = -(H.h x ⊗ₜ[R] f.f1 (dP y)) + H.h x ⊗ₜ[R] dQ (f.f0 y)
      rw [f.comm_apply, neg_add_cancel]
    · simp only [Prod.snd_sub, Prod.snd_add, Prod.snd_neg, neg_neg]
      change f.f1 x ⊗ₜ[R] f.f0 y - g.f1 x ⊗ₜ[R] g.f0 y =
        g.f1 x ⊗ₜ[R] H.h (dP y) + dQ (H.h x) ⊗ₜ[R] f.f0 y
      rw [← H.h0_apply y, ← H.h1_apply x, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel

/-- The concrete tensor homotopy, packaged as an actual cochain homotopy. -/
def tensorSquareCochainHomotopy (H : TwoTermHomotopy f g) :
    Homotopy (tensorSquareCochainMap f) (tensorSquareCochainMap g) where
  hom
    | 1, 0 => ModuleCat.ofHom (tensorHomotopyOne H)
    | 2, 1 => ModuleCat.ofHom (tensorHomotopyTwo H)
    | _, _ => 0
  zero i j hij := by
    rcases i with _ | _ | _ | i
    · rfl
    · cases j with
      | zero => exact False.elim (hij rfl)
      | succ j => rfl
    · cases j with
      | zero => rfl
      | succ j => cases j with
        | zero => exact False.elim (hij rfl)
        | succ j => rfl
    · rfl
  comm i := by
    rcases i with _ | _ | _ | i
    · rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
        prevD_eq_zero _ 0 (by simp), add_zero, tensorSquareCochain_d_zero]
      apply ModuleCat.hom_ext
      change tensorMapZero f = (tensorHomotopyOne H).comp (differentialZero dP) + tensorMapZero g
      exact sub_eq_iff_eq_add.mp (tensorHomotopy_zero H)
    · rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 1 2 from rfl),
        prevD_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
        tensorSquareCochain_d_one, tensorSquareCochain_d_zero]
      apply ModuleCat.hom_ext
      change tensorMapOne f = (tensorHomotopyTwo H).comp (differentialOne dP) +
        (differentialZero dQ).comp (tensorHomotopyOne H) + tensorMapOne g
      exact sub_eq_iff_eq_add.mp (tensorHomotopy_one H)
    · rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 2 3 from rfl),
        prevD_eq _ (show (ComplexShape.up ℕ).Rel 1 2 from rfl), tensorSquareCochain_d_one]
      simp only [comp_zero, zero_add]
      apply ModuleCat.hom_ext
      change tensorMapTwo f = (differentialOne dQ).comp (tensorHomotopyTwo H) + tensorMapTwo g
      exact sub_eq_iff_eq_add.mp (tensorHomotopy_two H)
    · exact (isZero_zero (ModuleCat R)).eq_of_src _ _

end TensorHomotopy

/-- An actual homotopy equivalence of finite two-term models transports to their tensor squares. -/
def tensorSquareCochainHomotopyEquiv (e : TwoTermHomotopyEquiv dP dQ) :
    HomotopyEquiv (tensorSquareCochain dP) (tensorSquareCochain dQ) where
  hom := tensorSquareCochainMap e.hom
  inv := tensorSquareCochainMap e.inv
  homotopyHomInvId := by
    have H := tensorSquareCochainHomotopy e.homInvId
    simpa only [tensorSquareCochainMap_comp, tensorSquareCochainMap_id] using H
  homotopyInvHomId := by
    have H := tensorSquareCochainHomotopy e.invHomId
    simpa only [tensorSquareCochainMap_comp, tensorSquareCochainMap_id] using H

end ArithCoh.Mumford.CurveTensorComplex
