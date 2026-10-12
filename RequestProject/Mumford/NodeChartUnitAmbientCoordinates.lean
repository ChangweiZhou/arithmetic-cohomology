import RequestProject.Mumford.NodeChartUnitAmbientMap

/-! Values of the original universal ambient derivative on the actual
coordinate frame and the original conormal generator. -/
noncomputable section
set_option autoImplicit false
open ArithCoh.Mumford KaehlerDifferential TensorProduct
namespace ArithCoh.Mumford.NodeChartUnit
variable {R : Type*} [CommRing R]

local instance nodeUnitCoordSelfMulAction (π : R) :
    MulAction (NodeRing R π) (NodeRing R π) := Monoid.toMulAction _
local instance nodeUnitCoordSelfModule (π : R) :
    Module (NodeRing R π) (NodeRing R π) := Semiring.toModule

theorem unitChartAmbientMap_zero (u : Rˣ) (t : R) (e : ℕ) :
    unitChartAmbientMap u t e (formsBasis R (((u : R) * t) ^ e) 0) =
      algebraMap R (NodeRing R (t ^ e)) ((u : R) ^ e) •
        formsBasis R (t ^ e) 0 := by
  rw [formsBasis_apply, unitChartAmbientMap_tmul_D, map_one,
    unitChartPolynomialEquiv_apply]
  have hp : unitChartPolynomial u e (MvPolynomial.X (0 : Fin 2)) =
      MvPolynomial.C ((u : R) ^ e) * MvPolynomial.X (0 : Fin 2) := by
    simp [unitChartPolynomial]
  rw [hp, Derivation.leibniz]
  have hc : D R (NodeAmbient R) (MvPolynomial.C ((u : R) ^ e)) = 0 := by
    simp [← MvPolynomial.algebraMap_eq]
  rw [hc, smul_zero, add_zero, tmul_smul,
    ← algebraMap_smul (NodeRing R (t ^ e)) (MvPolynomial.C ((u : R) ^ e)),
    algebraMap_nodeAmbient]
  rw [← algebraMap_nodeRing, formsBasis_apply]

theorem unitChartAmbientMap_one (u : Rˣ) (t : R) (e : ℕ) :
    unitChartAmbientMap u t e (formsBasis R (((u : R) * t) ^ e) 1) =
      formsBasis R (t ^ e) 1 := by
  rw [formsBasis_apply, unitChartAmbientMap_tmul_D, map_one,
    unitChartPolynomialEquiv_apply, formsBasis_apply]
  congr 2
  simp [unitChartPolynomial]

/-- The actual derivative takes the original defining differential to the
unit multiple forced by the original polynomial equation. -/
theorem unitChartAmbientMap_df (u : Rˣ) (t : R) (e : ℕ) :
    unitChartAmbientMap u t e (nodeDf R (((u : R) * t) ^ e)) =
      algebraMap R (NodeRing R (t ^ e)) ((u : R) ^ e) • nodeDf R (t ^ e) := by
  rw [nodeDf_eq, map_add, map_smulₛₗ, map_smulₛₗ,
    unitChartAmbientMap_zero, unitChartAmbientMap_one, nodeDf_eq]
  have hx : unitChartNodeEquiv u t e (nodeX R (((u : R) * t) ^ e)) =
      algebraMap R (NodeRing R (t ^ e)) ((u : R) ^ e) * nodeX R (t ^ e) := by
    change (unitChartNodeEquiv u t e).toAlgHom _ = _
    rw [unitChartNodeEquiv_toAlgHom, unitChartNodeAlgHom_x]
  have hy : unitChartNodeEquiv u t e (nodeY R (((u : R) * t) ^ e)) =
      nodeY R (t ^ e) := by
    change (unitChartNodeEquiv u t e).toAlgHom _ = _
    rw [unitChartNodeEquiv_toAlgHom, unitChartNodeAlgHom_y]
  change unitChartNodeEquiv u t e (nodeY R (((u : R) * t) ^ e)) •
      (algebraMap R (NodeRing R (t ^ e)) ((u : R) ^ e) • formsBasis R (t ^ e) 0) +
    unitChartNodeEquiv u t e (nodeX R (((u : R) * t) ^ e)) • formsBasis R (t ^ e) 1 = _
  rw [hx, hy, smul_add, smul_smul, smul_smul, smul_smul]
  rw [mul_comm (nodeY R (t ^ e))]

end ArithCoh.Mumford.NodeChartUnit
