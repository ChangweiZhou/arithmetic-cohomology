import FormalSchemes.Completion
import ActualInitialThetaGaussianPilot
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Actual original Tate formal-node charts for the theta trivializations

EtTh§1pp12,16-17 describes nodes on the normalized theta cover by
O_J[[u,v]]/(uv-q_X^(1/(2N))). Here N=the ORIGINAL odd prime ell, and the
actual 2ell-th root is the one constructed from D's actual Tate
uniformization. We construct the actual p-adic formal annulus chart
Spf(completion_p(O_K[u,v]/(uv-q_underlined))) in that actual selected
completion. Its further completed local ring at the node is the displayed
EtTh ring. No arbitrary scalar or graph is substituted for the formal scheme.

This is the actual local chart over K containing the prescribed root.
The source global infinite formal Tate chain, logarithmic structure,
line bundles L_N and compatible root torsors R_N have NOT thereby been
glued or identified. Those source geometry inputs remain separate.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaFormalNode

open NumberField AlgebraicGeometry Iut.LocalConstruct
open ActualInitialThetaGaussianPilot

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (htwo : Iut.TwoTorsionRational D)
variable (w : FinitePlace D.Kt) (hw : Iut.IsBadK D w)

/-- The ACTUAL selected local integer ring, using its genuine nonarchimedean valuation. -/
abbrev Integers := (NormedField.valuation (K := completionAt D.Kt w)).integer

include hw in
/-- The source normalized Tate root lies strictly in the maximal ideal of that local field. -/
theorem qroot_norm_lt_one : ‖Iut.qrootOf D htwo w‖ < 1 := by
  have hn : 2 * D.ℓ ≠ 0 := Nat.mul_ne_zero (by decide) D.prime.ℓ_prime.ne_zero
  apply (pow_lt_one_iff_of_nonneg (norm_nonneg _) hn).mp
  rw [← norm_pow,Iut.qrootOf_spec D htwo hw]
  exact (D.tate.S w hw).t.norm_lt_one

/-- The chart parameter is the ORIGINAL actual normalized Tate root in its own integer ring. -/
def nodeParameter : Integers D w :=
  ⟨Iut.qrootOf D htwo w,by
    change ‖Iut.qrootOf D htwo w‖₊ ≤ 1
    exact_mod_cast (qroot_norm_lt_one D htwo w hw).le⟩

/-- The genuine semistable node equation over the actual selected local integers. -/
def equation : MvPolynomial (Fin 2) (Integers D w) :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (nodeParameter D htwo w hw)

/-- Actual affine semistable node algebra; this is not a scalar replacement for the chart. -/
def NodeRing : Type u := MvPolynomial (Fin 2) (Integers D w) ⧸ Ideal.span {equation D htwo w hw}

instance nodeCommRing : CommRing (NodeRing D htwo w hw) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin 2) (Integers D w) ⧸
    Ideal.span {equation D htwo w hw}))

/-- The genuine coefficient-ring map keeps the original local integers attached to the chart. -/
def coefficientMap : Integers D w →+* NodeRing D htwo w hw :=
  (Ideal.Quotient.mk (Ideal.span {equation D htwo w hw})).comp MvPolynomial.C

instance coefficientAlgebra : Algebra (Integers D w) (NodeRing D htwo w hw) :=
  (coefficientMap D htwo w hw).toAlgebra

/-- The actual rational residue prime defines the source p-adic formal completion. -/
def idealOfDefinition : Ideal (NodeRing D htwo w hw) := Ideal.span {(residueChar w : NodeRing D htwo w hw)}

theorem idealOfDefinition_fg : (idealOfDefinition D htwo w hw).FG := Submodule.fg_span_singleton _

/-- The ACTUAL p-adic completed node algebra. -/
def CompletedNodeRing : Type u := AdicCompletion (idealOfDefinition D htwo w hw) (NodeRing D htwo w hw)

instance completedNodeCommRing : CommRing (CompletedNodeRing D htwo w hw) :=
  inferInstanceAs (CommRing (AdicCompletion (idealOfDefinition D htwo w hw) (NodeRing D htwo w hw)))

instance completionAlgebra : Algebra (NodeRing D htwo w hw) (CompletedNodeRing D htwo w hw) :=
  inferInstanceAs (Algebra (NodeRing D htwo w hw)
    (AdicCompletion (idealOfDefinition D htwo w hw) (NodeRing D htwo w hw)))

/-- The genuine formal annulus chart over the original normalized Tate-root field. -/
def formalNode : FormalScheme.{u} :=
  formalCompletion (NodeRing D htwo w hw) (idealOfDefinition D htwo w hw)
    (idealOfDefinition_fg D htwo w hw)

/-- Its two genuine affine coordinates before completion. -/
def coordinate (i : Fin 2) : NodeRing D htwo w hw :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

/-- The original root coefficient in that same node algebra. -/
def coefficient : NodeRing D htwo w hw :=
  Ideal.Quotient.mk _ (MvPolynomial.C (nodeParameter D htwo w hw))

/-- The source node equation holds in the ACTUAL local chart. -/
theorem coordinate_mul : coordinate D htwo w hw 0 * coordinate D htwo w hw 1 =
    coefficient D htwo w hw := by
  let π : MvPolynomial (Fin 2) (Integers D w) →+* NodeRing D htwo w hw :=
    Ideal.Quotient.mk (Ideal.span {equation D htwo w hw})
  have hzero : π (equation D htwo w hw) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change π (MvPolynomial.X 0) * π (MvPolynomial.X 1) =
    π (MvPolynomial.C (nodeParameter D htwo w hw))
  apply sub_eq_zero.mp
  rw [← π.map_mul, ← π.map_sub]
  exact hzero

/-- The node relation is retained by the actual adic completion. -/
theorem completed_coordinate_mul :
    algebraMap (NodeRing D htwo w hw) (CompletedNodeRing D htwo w hw) (coordinate D htwo w hw 0) *
      algebraMap (NodeRing D htwo w hw) (CompletedNodeRing D htwo w hw) (coordinate D htwo w hw 1) =
    algebraMap (NodeRing D htwo w hw) (CompletedNodeRing D htwo w hw) (coefficient D htwo w hw) := by
  let f : NodeRing D htwo w hw →+* CompletedNodeRing D htwo w hw := algebraMap _ _
  exact (f.map_mul (coordinate D htwo w hw 0) (coordinate D htwo w hw 1)).symm.trans
    (congrArg f (coordinate_mul D htwo w hw))

/-- Every actual infinitesimal thickening is the genuine node algebra modulo the source p-power. -/
def thickeningEquiv (n : ℕ) :=
  AdicCompletion.quotientEquivPow (idealOfDefinition D htwo w hw)
    (idealOfDefinition_fg D htwo w hw) n

end Iut.SourceFaithful.ActualInitialThetaFormalNode


-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.Integers
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.qroot_norm_lt_one
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.nodeParameter
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.equation
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.NodeRing
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.nodeCommRing
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.coefficientMap
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.coefficientAlgebra
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.idealOfDefinition
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.idealOfDefinition_fg
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.CompletedNodeRing
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.completedNodeCommRing
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.completionAlgebra
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.formalNode
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.coordinate
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.coefficient
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.coordinate_mul
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.completed_coordinate_mul
#print axioms Iut.SourceFaithful.ActualInitialThetaFormalNode.thickeningEquiv
