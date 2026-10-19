module

public import Mathlib.Data.Complex.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Actual graph algebra on a parameter point slice

For the actual graph map `g : A →ₐ[ℂ] R` and parameter evaluation
`b : R →ₐ[ℂ] ℂ`, the product ring is `A ⊗[ℂ] R`. Its parameter
action is the second tensor inclusion. Specializing by the literal `b`
gives the original first-factor algebra, and the graph quotient becomes
the original evaluation `b.comp g`.

This file constructs only the algebra comparisons and their quotient
square. It makes no flatness assumption on `b`, and contains no kernel,
sheaf, cohomology, or determinant comparison.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.GraphSlice

variable {A R : Type*} [CommRing A] [CommRing R]
  [Algebra ℂ A] [Algebra ℂ R]
  (g : A →ₐ[ℂ] R) (b : R →ₐ[ℂ] ℂ)

local notation "T" => A ⊗[ℂ] R

/-- The literal graph quotient, `a ⊗ r ↦ g(a) * r`. -/
def graphQuotient : T →ₐ[ℂ] R :=
  Algebra.TensorProduct.lift g (AlgHom.id ℂ R)
    (fun _ _ => Commute.all _ _)

theorem graphQuotient_tmul (a : A) (r : R) :
    graphQuotient g (a ⊗ₜ[ℂ] r) = g a * r := rfl

/-- The second tensor inclusion is a section of the graph quotient. -/
theorem graphQuotient_surjective : Function.Surjective (graphQuotient g) := by
  intro r
  exact ⟨(1 : A) ⊗ₜ[ℂ] r, by simp only [graphQuotient_tmul, map_one, one_mul]⟩

/-- The literal point slice, `a ⊗ r ↦ a * b(r)`. -/
def graphSlice : T →ₐ[ℂ] A :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ A)
    ((Algebra.ofId ℂ A).comp b) (fun _ _ => Commute.all _ _)

theorem graphSlice_tmul (a : A) (r : R) :
    graphSlice (A := A) b (a ⊗ₜ[ℂ] r) =
      a * algebraMap ℂ A (b r) := rfl

/-- Evaluation at the graph point induced by the original parameter point. -/
def pointEvaluation : A →ₐ[ℂ] ℂ := b.comp g

/-- The literal graph and slice ring maps form the evaluation square. -/
theorem pointEvaluation_comp_graphSlice :
    (pointEvaluation g b).comp (graphSlice (A := A) b) =
      b.comp (graphQuotient g) := by
  apply AlgHom.toLinearMap_injective
  apply TensorProduct.ext'
  intro a r
  change b (g (a * algebraMap ℂ A (b r))) = b (g a * r)
  simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- The parameter ring acts through the second factor, never the first. -/
local instance graphParameterAlgebra : Algebra R T :=
  Algebra.TensorProduct.rightAlgebra

local instance graphParameterSMul : SMul R T :=
  (graphParameterAlgebra (A := A) (R := R)).toSMul

local instance graphParameterModule : Module R T := Algebra.toModule

local instance graphParameterBaseTower : IsScalarTower ℂ R T :=
  Algebra.TensorProduct.right_isScalarTower

/-- The `T`-algebra on the quotient is induced by the actual graph map.
It is named explicitly because `g` cannot be inferred from the ring types. -/
def graphParameterQuotientAlgebra : Algebra T R :=
  (graphQuotient g).toRingHom.toAlgebra

/-- The graph quotient is an `R`-algebra map for the second-factor action. -/
def graphParameterQuotientTower :
    letI : Algebra T R := graphParameterQuotientAlgebra g
    IsScalarTower R T R := by
  letI : Algebra T R := graphParameterQuotientAlgebra g
  exact IsScalarTower.of_algebraMap_eq fun r => by
    change r = graphQuotient g ((1 : A) ⊗ₜ[ℂ] r)
    simp only [graphQuotient_tmul, map_one, one_mul]

/-- Specialization by the actual `b` identifies the product with `A`.
The inverse is the original first-factor tensor inclusion. -/
def graphSliceBaseChangeAlgebraEquiv :
    letI : Algebra R ℂ := b.toRingHom.toAlgebra
    (ℂ ⊗[R] T) ≃ₐ[ℂ] A := by
  letI : Algebra R ℂ := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R ℂ :=
    IsScalarTower.of_algebraMap_eq fun z => b.commutes z |>.symm
  let B := ℂ ⊗[R] T
  letI : Algebra T B := Algebra.TensorProduct.rightAlgebra
  let toRing : B →ₐ[ℂ] A := by
    letI : Algebra R A := ((algebraMap ℂ A).comp b.toRingHom).toAlgebra
    letI : SMul R A := (inferInstance : Algebra R A).toSMul
    letI : Module R A := Algebra.toModule
    letI : IsScalarTower R ℂ A := IsScalarTower.of_algebraMap_eq' rfl
    let slice : T →ₐ[R] A :=
      { __ := (graphSlice (A := A) b).toRingHom
        commutes' r := by
          change graphSlice (A := A) b ((1 : A) ⊗ₜ[ℂ] r) =
            algebraMap ℂ A (b r)
          simp only [graphSlice_tmul, one_mul] }
    exact Algebra.TensorProduct.lift (Algebra.ofId ℂ A) slice
      (fun _ _ => Commute.all _ _)
  have toRing_tmul (c : ℂ) (t : T) :
      toRing (c ⊗ₜ[R] t) =
        algebraMap ℂ A c * graphSlice (A := A) b t := rfl
  let toTensor : A →ₐ[ℂ] B :=
    ((Algebra.TensorProduct.includeRight : T →ₐ[R] B).restrictScalars ℂ).comp
      (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] T)
  have toTensor_apply (a : A) :
      toTensor a = (1 : ℂ) ⊗ₜ[R] (a ⊗ₜ[ℂ] (1 : R)) := rfl
  have balance (r : R) :
      (1 : ℂ) ⊗ₜ[R] ((1 : A) ⊗ₜ[ℂ] r) =
        b r ⊗ₜ[R] (1 : T) := by
    have h := (Algebra.TensorProduct.includeRight : T →ₐ[R] B).commutes r
    change (1 : ℂ) ⊗ₜ[R] ((1 : A) ⊗ₜ[ℂ] r) =
      b r ⊗ₜ[R] (1 : T) at h
    exact h
  exact AlgEquiv.ofAlgHom toRing toTensor
    (by
      apply AlgHom.ext
      intro a
      change toRing ((1 : ℂ) ⊗ₜ[R] (a ⊗ₜ[ℂ] (1 : R))) = a
      simp only [toRing_tmul, map_one, one_mul, graphSlice_tmul, mul_one])
    (by
      apply AlgHom.coe_ringHom_injective
      apply Algebra.TensorProduct.ringHom_ext
      · apply RingHom.ext
        intro c
        change toTensor (toRing (algebraMap ℂ B c)) = algebraMap ℂ B c
        rw [toRing.commutes, toTensor.commutes]
      · apply Algebra.TensorProduct.ringHom_ext
        · apply RingHom.ext
          intro a
          change toTensor (toRing ((1 : ℂ) ⊗ₜ[R] (a ⊗ₜ[ℂ] (1 : R)))) = _
          simp only [toRing_tmul, map_one, one_mul, graphSlice_tmul,
            mul_one, toTensor_apply] <;> rfl
        · apply RingHom.ext
          intro r
          change toTensor (toRing ((1 : ℂ) ⊗ₜ[R] ((1 : A) ⊗ₜ[ℂ] r))) = _
          rw [toRing_tmul, graphSlice_tmul, map_one, one_mul, one_mul,
            toTensor.commutes]
          exact (balance r).symm)

/-- The constructed comparison retains the literal slice on pure tensors. -/
theorem graphSliceBaseChangeAlgebraEquiv_tmul (c : ℂ) (t : T) :
    letI : Algebra R ℂ := b.toRingHom.toAlgebra
    graphSliceBaseChangeAlgebraEquiv (A := A) b (c ⊗ₜ[R] t) =
      algebraMap ℂ A c * graphSlice (A := A) b t := by
  rfl

/-- The formula on a pure tensor in each of the two tensor products. -/
theorem graphSliceBaseChangeAlgebraEquiv_tmul_tmul (c : ℂ) (a : A) (r : R) :
    letI : Algebra R ℂ := b.toRingHom.toAlgebra
    graphSliceBaseChangeAlgebraEquiv (A := A) b (c ⊗ₜ[R] (a ⊗ₜ[ℂ] r)) =
      algebraMap ℂ A c * (a * algebraMap ℂ A (b r)) := by
  rfl

/-- The inverse uses the original first tensor inclusion. -/
theorem graphSliceBaseChangeAlgebraEquiv_symm_apply (a : A) :
    letI : Algebra R ℂ := b.toRingHom.toAlgebra
    (graphSliceBaseChangeAlgebraEquiv (A := A) b).symm a =
      (1 : ℂ) ⊗ₜ[R] (a ⊗ₜ[ℂ] (1 : R)) := by
  rfl

/-- The graph quotient specializes by the same literal parameter evaluation. -/
def graphQuotientBaseChangeAlgebraEquiv :
    letI : Algebra R ℂ := b.toRingHom.toAlgebra
    letI : IsScalarTower ℂ R ℂ :=
      IsScalarTower.of_algebraMap_eq fun z => b.commutes z |>.symm
    (ℂ ⊗[R] R) ≃ₐ[ℂ] ℂ := by
  letI : Algebra R ℂ := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R ℂ :=
    IsScalarTower.of_algebraMap_eq fun z => b.commutes z |>.symm
  exact Algebra.TensorProduct.rid R ℂ ℂ

theorem graphQuotientBaseChangeAlgebraEquiv_tmul (c : ℂ) (r : R) :
    letI : Algebra R ℂ := b.toRingHom.toAlgebra
    graphQuotientBaseChangeAlgebraEquiv b (c ⊗ₜ[R] r) = c * b r := by
  change b r * c = c * b r
  exact mul_comm _ _

/-- The original point evaluation is the specialized original graph quotient.
The quotient algebra and tower are installed from `g`, and the specializing
algebra is installed from `b`; no equivalence or commutative-square premise
is supplied. -/
theorem graphSliceBaseChangeAlgebraEquiv_square :
    letI : Algebra R ℂ := b.toRingHom.toAlgebra
    letI : IsScalarTower ℂ R ℂ :=
      IsScalarTower.of_algebraMap_eq fun z => b.commutes z |>.symm
    letI : Algebra T R := graphParameterQuotientAlgebra g
    letI : IsScalarTower R T R := graphParameterQuotientTower g
    ∀ x : ℂ ⊗[R] T,
      pointEvaluation g b (graphSliceBaseChangeAlgebraEquiv (A := A) b x) =
        graphQuotientBaseChangeAlgebraEquiv b
          ((Algebra.TensorProduct.map (.id ℂ ℂ)
            (IsScalarTower.toAlgHom R T R)) x) := by
  letI : Algebra R ℂ := b.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R ℂ :=
    IsScalarTower.of_algebraMap_eq fun z => b.commutes z |>.symm
  letI : Algebra T R := graphParameterQuotientAlgebra g
  letI : IsScalarTower R T R := graphParameterQuotientTower g
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c t =>
      rw [graphSliceBaseChangeAlgebraEquiv_tmul]
      change pointEvaluation g b
        (algebraMap ℂ A c * graphSlice (A := A) b t) =
        graphQuotient g t • c
      rw [map_mul, AlgHom.commutes]
      have h := AlgHom.congr_fun (pointEvaluation_comp_graphSlice g b) t
      change pointEvaluation g b (graphSlice (A := A) b t) =
        b (graphQuotient g t) at h
      rw [h]
      change c * _ = _ * c
      exact mul_comm _ _

end ArithCoh.Archimedean.ThetaFamily.GraphSlice
