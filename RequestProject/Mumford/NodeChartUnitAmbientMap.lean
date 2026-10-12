import RequestProject.Mumford.NodeChartUnitAlgebraEquiv

/-! The literal ambient differential map of the original polynomial unit
rescaling, on A tensor Omega(P/R). It is constructed from the universal
Kähler map and the actual quotient map, before using coordinate frames. -/

noncomputable section
set_option autoImplicit false
open ArithCoh.Mumford KaehlerDifferential TensorProduct

namespace ArithCoh.Mumford.NodeChartUnit
variable {R : Type*} [CommRing R]

private theorem unitKahlerMap_smul_coeff (A B : Type*) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] [SMulCommClass R A B]
    (a : A) (z : Ω[A⁄R]) :
    KaehlerDifferential.map R R A B (a • z) =
      algebraMap A B a • KaehlerDifferential.map R R A B z := by
  simpa only [IsScalarTower.algebraMap_smul] using
    (KaehlerDifferential.map R R A B).map_smul a z

local instance nodeUnitSelfMulAction (π : R) :
    MulAction (NodeRing R π) (NodeRing R π) := Monoid.toMulAction _
local instance nodeUnitSelfModule (π : R) :
    Module (NodeRing R π) (NodeRing R π) := Semiring.toModule

theorem unitChartNodeEquiv_algebraMap (u : Rˣ) (t : R) (e : ℕ)
    (p : NodeAmbient R) :
    unitChartNodeEquiv u t e
        (algebraMap (NodeAmbient R) (NodeRing R (((u : R) * t) ^ e)) p) =
      algebraMap (NodeAmbient R) (NodeRing R (t ^ e))
        (unitChartPolynomialEquiv u e p) := by
  change unitChartNodeEquiv u t e (Ideal.Quotient.mk _ p) =
    Ideal.Quotient.mk _ (unitChartPolynomialEquiv u e p)
  rfl

/-- The actual quotient map, semilinear over the polynomial coordinate map. -/
def unitChartCoefficientSemilinear (u : Rˣ) (t : R) (e : ℕ) :
    NodeRing R (((u : R) * t) ^ e) →ₛₗ[(unitChartPolynomialEquiv u e).toRingHom]
      NodeRing R (t ^ e) where
  toFun := unitChartNodeEquiv u t e
  map_add' := map_add _
  map_smul' p a := by
    change unitChartNodeEquiv u t e
      (algebraMap (NodeAmbient R) _ p * a) =
        algebraMap (NodeAmbient R) _ (unitChartPolynomialEquiv u e p) *
          unitChartNodeEquiv u t e a
    rw [map_mul, unitChartNodeEquiv_algebraMap]

/-- Universal Kähler differential map along the actual polynomial rescaling. -/
def unitChartPolynomialDifferential (u : Rˣ) (e : ℕ) :
    Ω[NodeAmbient R⁄R] →ₛₗ[(unitChartPolynomialEquiv u e).toRingHom]
      Ω[NodeAmbient R⁄R] := by
  letI sourceModule : Module (NodeAmbient R) Ω[NodeAmbient R⁄R] :=
    KaehlerDifferential.module' (R := R) (S := NodeAmbient R) (R' := NodeAmbient R)
  letI : Algebra (NodeAmbient R) (NodeAmbient R) :=
    (unitChartPolynomialEquiv u e).toAlgHom.toRingHom.toAlgebra
  letI : Module (NodeAmbient R) (NodeAmbient R) := Algebra.toModule
  letI : IsScalarTower R (NodeAmbient R) (NodeAmbient R) :=
    IsScalarTower.of_algHom (unitChartPolynomialEquiv u e).toAlgHom
  letI : SMulCommClass R (NodeAmbient R) (NodeAmbient R) :=
    IsScalarTower.to_smulCommClass
  exact {
    toFun := KaehlerDifferential.map R R (NodeAmbient R) (NodeAmbient R)
    map_add' := fun x y => map_add _ x y
    map_smul' := by
      intro p z
      have h := unitKahlerMap_smul_coeff (R := R)
        (NodeAmbient R) (NodeAmbient R) p z
      exact h }

theorem unitChartPolynomialDifferential_D (u : Rˣ) (e : ℕ)
    (p : NodeAmbient R) :
    unitChartPolynomialDifferential u e (D R (NodeAmbient R) p) =
      D R (NodeAmbient R) (unitChartPolynomialEquiv u e p) := by
  letI sourceModule : Module (NodeAmbient R) Ω[NodeAmbient R⁄R] :=
    KaehlerDifferential.module' (R := R) (S := NodeAmbient R) (R' := NodeAmbient R)
  letI : Algebra (NodeAmbient R) (NodeAmbient R) :=
    (unitChartPolynomialEquiv u e).toAlgHom.toRingHom.toAlgebra
  letI : Module (NodeAmbient R) (NodeAmbient R) := Algebra.toModule
  letI : IsScalarTower R (NodeAmbient R) (NodeAmbient R) :=
    IsScalarTower.of_algHom (unitChartPolynomialEquiv u e).toAlgHom
  letI : SMulCommClass R (NodeAmbient R) (NodeAmbient R) :=
    IsScalarTower.to_smulCommClass
  change KaehlerDifferential.map R R (NodeAmbient R) (NodeAmbient R)
    (D R (NodeAmbient R) p) = _
  rw [KaehlerDifferential.map_D]
  rfl

/-- Tensor the original quotient map with the original ambient differential. -/
def unitChartAmbientTensorMap (u : Rˣ) (t : R) (e : ℕ) :
    NodeForms R (((u : R) * t) ^ e) →ₛₗ[(unitChartPolynomialEquiv u e).toRingHom]
      NodeForms R (t ^ e) :=
  TensorProduct.map (unitChartCoefficientSemilinear u t e)
    (unitChartPolynomialDifferential u e)

/-- The same genuine tensor map is semilinear for the nodal coordinate rings. -/
def unitChartAmbientMap (u : Rˣ) (t : R) (e : ℕ) :
    NodeForms R (((u : R) * t) ^ e) →ₛₗ[(unitChartNodeEquiv u t e).toRingHom]
      NodeForms R (t ^ e) where
  toFun := unitChartAmbientTensorMap u t e
  map_add' := map_add _
  map_smul' a z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul c ω =>
      change unitChartNodeEquiv u t e (a * c) ⊗ₜ unitChartPolynomialDifferential u e ω =
        (unitChartNodeEquiv u t e a * unitChartNodeEquiv u t e c) ⊗ₜ
          unitChartPolynomialDifferential u e ω
      rw [map_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Full derivative certification on every original polynomial differential,
not merely on the displayed coordinate basis. -/
theorem unitChartAmbientMap_tmul_D (u : Rˣ) (t : R) (e : ℕ)
    (c : NodeRing R (((u : R) * t) ^ e)) (p : NodeAmbient R) :
    unitChartAmbientMap u t e (c ⊗ₜ D R (NodeAmbient R) p) =
      unitChartNodeEquiv u t e c ⊗ₜ
        D R (NodeAmbient R) (unitChartPolynomialEquiv u e p) := by
  change unitChartNodeEquiv u t e c ⊗ₜ
      unitChartPolynomialDifferential u e (D R (NodeAmbient R) p) = _
  rw [unitChartPolynomialDifferential_D]

end ArithCoh.Mumford.NodeChartUnit
