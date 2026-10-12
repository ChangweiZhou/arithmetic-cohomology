module

public import RequestProject.Mumford.NodeChartCotangentNaturality

/-!
# Kähler differentials of the ACTUAL unit-changed nodal ring

The coordinate morphism F : A' -> A is made into the structural
A'-algebra of A, using IsScalarTower.of_algHom. The Mathlib universal
Kähler differential map is therefore the genuine derivative along F.
Its values on d(x'), d(y') are obtained from F(x')=u^e*x, F(y')=y,
and D_R(u^e)=0, not stipulated as new sheaf data.

The full geometric Ω -> omega comparison of conormal determinant frames
is the following remaining commutative-square obligation; this file
constructs the actual Ω leg and checks it on algebra generators.
-/

@[expose] public section
noncomputable section

open ArithCoh.Mumford
open ArithCoh.Mumford.NodeChartUnit
open KaehlerDifferential

namespace ArithCoh.Mumford.NodeChartKaehlerPullback

variable {R : Type*} [CommRing R]

local instance nodeSelfMulAction (π : R) :
    MulAction (NodeRing R π) (NodeRing R π) := Monoid.toMulAction (NodeRing R π)

abbrev newRing (u : Rˣ) (t : R) (e : ℕ) :=
  NodeRing R (((u : R) * t) ^ e)

abbrev oldRing (t : R) (e : ℕ) := NodeRing R (t ^ e)

/-- Pullback on the ORIGINAL Kähler differential module, constructed
from its universal derivation and the explicit nodal coordinate map. -/
noncomputable def kaehlerUnitPullback (u : Rˣ) (t : R) (e : ℕ) :
    Ω[newRing u t e⁄R] →ₗ[R] Ω[oldRing t e⁄R] := by
  letI : Algebra (newRing u t e) (oldRing t e) :=
    (unitChartNodeAlgHom u t e).toRingHom.toAlgebra
  letI : Module (newRing u t e) (oldRing t e) := Algebra.toModule
  letI : IsScalarTower R (newRing u t e) (oldRing t e) :=
    IsScalarTower.of_algHom (unitChartNodeAlgHom u t e)
  letI : SMulCommClass R (newRing u t e) (oldRing t e) :=
    IsScalarTower.to_smulCommClass
  exact (KaehlerDifferential.map R R (newRing u t e) (oldRing t e)).restrictScalars R

/-- Kähler naturality on the actual first nodal generator.
No choice of a map on differentials or dualizing sheaves is supplied. -/
theorem kaehlerUnitPullback_dx (u : Rˣ) (t : R) (e : ℕ) :
    kaehlerUnitPullback u t e
      (D R (newRing u t e) (nodeX R (((u : R) * t) ^ e))) =
        algebraMap R (oldRing t e) ((u : R) ^ e) •
          D R (oldRing t e) (nodeX R (t ^ e)) := by
  letI : Algebra (newRing u t e) (oldRing t e) :=
    (unitChartNodeAlgHom u t e).toRingHom.toAlgebra
  letI : Module (newRing u t e) (oldRing t e) := Algebra.toModule
  letI : IsScalarTower R (newRing u t e) (oldRing t e) :=
    IsScalarTower.of_algHom (unitChartNodeAlgHom u t e)
  letI : SMulCommClass R (newRing u t e) (oldRing t e) :=
    IsScalarTower.to_smulCommClass
  change KaehlerDifferential.map R R (newRing u t e) (oldRing t e)
      (D R (newRing u t e) (nodeX R (((u : R) * t) ^ e))) = _
  rw [KaehlerDifferential.map_D]
  change D R (oldRing t e)
    (unitChartNodeAlgHom u t e (nodeX R (((u : R) * t) ^ e))) = _
  rw [unitChartNodeAlgHom_x, Derivation.leibniz,
    Derivation.map_algebraMap]
  simp

/-- The complementary Kähler generator is unchanged. -/
theorem kaehlerUnitPullback_dy (u : Rˣ) (t : R) (e : ℕ) :
    kaehlerUnitPullback u t e
      (D R (newRing u t e) (nodeY R (((u : R) * t) ^ e))) =
        D R (oldRing t e) (nodeY R (t ^ e)) := by
  letI : Algebra (newRing u t e) (oldRing t e) :=
    (unitChartNodeAlgHom u t e).toRingHom.toAlgebra
  letI : Module (newRing u t e) (oldRing t e) := Algebra.toModule
  letI : IsScalarTower R (newRing u t e) (oldRing t e) :=
    IsScalarTower.of_algHom (unitChartNodeAlgHom u t e)
  letI : SMulCommClass R (newRing u t e) (oldRing t e) :=
    IsScalarTower.to_smulCommClass
  change KaehlerDifferential.map R R (newRing u t e) (oldRing t e)
      (D R (newRing u t e) (nodeY R (((u : R) * t) ^ e))) = _
  rw [KaehlerDifferential.map_D]
  change D R (oldRing t e)
    (unitChartNodeAlgHom u t e (nodeY R (((u : R) * t) ^ e))) = _
  rw [unitChartNodeAlgHom_y]

/-- The universal Kähler pullback is semilinear over the original
coordinate-ring map F, and linear over the common base R. -/
theorem kaehlerUnitPullback_smul (u : Rˣ) (t : R) (e : ℕ)
    (a : newRing u t e) (z : Ω[newRing u t e⁄R]) :
    kaehlerUnitPullback u t e (a • z) =
      unitChartNodeAlgHom u t e a • kaehlerUnitPullback u t e z := by
  letI : Algebra (newRing u t e) (oldRing t e) :=
    (unitChartNodeAlgHom u t e).toRingHom.toAlgebra
  letI : Module (newRing u t e) (oldRing t e) := Algebra.toModule
  letI : IsScalarTower R (newRing u t e) (oldRing t e) :=
    IsScalarTower.of_algHom (unitChartNodeAlgHom u t e)
  letI : SMulCommClass R (newRing u t e) (oldRing t e) :=
    IsScalarTower.to_smulCommClass
  change KaehlerDifferential.map R R (newRing u t e) (oldRing t e) (a • z) = _
  rw [map_smul]
  rfl

/-- The pullback of EVERY coordinate expression in the true Kähler
module is given by the coefficient map proved in NodeChartCotangentNaturality.
The source expression is in Ω, not a formal free-module substitute. -/
theorem kaehlerUnitPullback_formsCoord (u : Rˣ) (t : R) (e : ℕ)
    (p : newRing u t e × newRing u t e) :
    kaehlerUnitPullback u t e
      (nodeFormsCoord R (((u : R) * t) ^ e) p) =
        nodeFormsCoord R (t ^ e)
          (NodeChartCotangentNaturality.formCoefficientChange u t e p) := by
  rw [nodeFormsCoord_apply, nodeFormsCoord_apply,
    map_add, kaehlerUnitPullback_smul, kaehlerUnitPullback_smul,
    kaehlerUnitPullback_dx, kaehlerUnitPullback_dy]
  change unitChartNodeAlgHom u t e p.1 •
      (algebraMap R (oldRing t e) ((u : R) ^ e) •
        D R (oldRing t e) (nodeX R (t ^ e))) +
      unitChartNodeAlgHom u t e p.2 •
        D R (oldRing t e) (nodeY R (t ^ e)) =
    (algebraMap R (oldRing t e) ((u : R) ^ e) *
        unitChartNodeAlgHom u t e p.1) •
      D R (oldRing t e) (nodeX R (t ^ e)) +
      unitChartNodeAlgHom u t e p.2 •
        D R (oldRing t e) (nodeY R (t ^ e))
  rw [smul_smul, mul_comm (unitChartNodeAlgHom u t e p.1)]

/-- The original dualizing-module frame is transported by the ACTUAL
chart-algebra map. At this stage this is the frame-normalized transport;
its equality with the determinant-of-conormal functorial transport is
recorded as a separate geometric obligation. -/
noncomputable def omegaFramePullback (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0) :
    NodeOmega R (((u : R) * t) ^ e) →ₗ[R] NodeOmega R (t ^ e) := by
  let oldCoord : NodeOmega R (t ^ e) ≃ₗ[R] oldRing t e :=
    (nodeOmegaEquiv hOld).restrictScalars R
  let newCoord : NodeOmega R (((u : R) * t) ^ e) ≃ₗ[R] newRing u t e :=
    (nodeOmegaEquiv hNew).restrictScalars R
  exact oldCoord.symm.toLinearMap.comp
    ((unitChartNodeAlgHom u t e).toLinearMap.comp newCoord.toLinearMap)

/-- The transport has EXACTLY the original dualizing-frame coordinate F. -/
theorem omegaFramePullback_coord (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0)
    (z : NodeOmega R (((u : R) * t) ^ e)) :
    nodeOmegaEquiv hOld (omegaFramePullback u t e hNew hOld z) =
      unitChartNodeAlgHom u t e (nodeOmegaEquiv hNew z) := by
  simp only [omegaFramePullback, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact ((nodeOmegaEquiv hOld).restrictScalars R).apply_symm_apply _

/-- The genuine nodal canonical map Ω -> ω COMMUTES with the coordinate
change on every generating differential form, not just R-valued
coefficients. -/
theorem nodeCanonicalMap_unit_naturality_coord (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0)
    (p : newRing u t e × newRing u t e) :
    omegaFramePullback u t e hNew hOld
      (nodeCanonicalMap R (((u : R) * t) ^ e)
        (nodeFormsCoord R (((u : R) * t) ^ e) p)) =
      nodeCanonicalMap R (t ^ e)
        (kaehlerUnitPullback u t e
          (nodeFormsCoord R (((u : R) * t) ^ e) p)) := by
  apply (nodeOmegaEquiv hOld).injective
  rw [omegaFramePullback_coord,
    nodeOmegaEquiv_canonical_coord hNew,
    kaehlerUnitPullback_formsCoord,
    nodeOmegaEquiv_canonical_coord hOld]
  exact NodeChartCotangentNaturality.nodeCotangentMap_unitChart u t e p

/-- All differential forms are generated by dx',dy', so the previous
coordinate-square theorem gives naturality of the ORIGINAL
Ω_(A/R) -> ω_(A/R) map on the entire Kähler module. -/
theorem nodeCanonicalMap_unit_naturality (u : Rˣ) (t : R) (e : ℕ)
    (hNew : ∀ r : R, (((u : R) * t) ^ e) * r = 0 → r = 0)
    (hOld : ∀ r : R, (t ^ e) * r = 0 → r = 0)
    (z : Ω[newRing u t e⁄R]) :
    omegaFramePullback u t e hNew hOld
      (nodeCanonicalMap R (((u : R) * t) ^ e) z) =
      nodeCanonicalMap R (t ^ e) (kaehlerUnitPullback u t e z) := by
  obtain ⟨p, rfl⟩ := (nodeFormsCoord_surjective (R := R)
    (π := (((u : R) * t) ^ e))) z
  exact nodeCanonicalMap_unit_naturality_coord u t e hNew hOld p

end ArithCoh.Mumford.NodeChartKaehlerPullback
