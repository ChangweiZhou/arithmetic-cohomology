import ActualInitialThetaFormalNode
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Genuine coordinate maps for the original Tate-chain annulus overlap

EtTh§1pp11-13,17: the infinite Tate chain glues actual semistable node
charts along their punctured branches. For the ORIGINAL D/q-underlined
node chart this file uses the TRUE localization at v and the actual
Laurent polynomial annulus: v=T, u=q-underlined*T^(-1).
These are ring maps on the genuine chart; finite label graphs or scalar
regions are not substituted for the overlap geometry.
The p-adic completion/open-immersion gluing and compatible theta line
bundles/root torsors remain separate, explicitly unproved constructions.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaNodeOverlap

open NumberField Iut.LocalConstruct LaurentPolynomial
open ActualInitialThetaFormalNode

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (htwo : Iut.TwoTorsionRational D)
variable (w : FinitePlace D.Kt) (hw : Iut.IsBadK D w)

abbrev AnnulusPolynomial := LaurentPolynomial (Integers D w)
abbrev Branch := Localization.Away (coordinate D htwo w hw 1)

/-- The actual Laurent expressions of the two source node coordinates. -/
def polynomialMap : MvPolynomial (Fin 2) (Integers D w) →+* AnnulusPolynomial D w :=
  MvPolynomial.eval₂Hom LaurentPolynomial.C
    (fun j => if j = 0 then LaurentPolynomial.C (nodeParameter D htwo w hw) * T (-1) else T 1)

/-- The genuine semistable node relation is respected, so this descends to the actual node chart. -/
theorem polynomialMap_equation : polynomialMap D htwo w hw (equation D htwo w hw) = 0 := by
  simp only [polynomialMap,equation,map_sub,map_mul,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C,if_neg (by decide : (1:Fin 2) ≠ 0),ite_true]
  rw [mul_T_assoc]
  norm_num

/-- True coordinate ring map from the actual node algebra to the Laurent annulus. -/
def nodeMap : NodeRing D htwo w hw →+* AnnulusPolynomial D w :=
  Ideal.Quotient.lift (Ideal.span {equation D htwo w hw}) (polynomialMap D htwo w hw)
    (by
      intro a ha
      have hker : Ideal.span {equation D htwo w hw} ≤ RingHom.ker (polynomialMap D htwo w hw) :=
        Ideal.span_le.mpr (by
          intro x hx
          rcases Set.mem_singleton_iff.mp hx with rfl
          change polynomialMap D htwo w hw (equation D htwo w hw) = 0
          exact polynomialMap_equation D htwo w hw)
      exact hker ha)

@[simp] theorem nodeMap_u : nodeMap D htwo w hw (coordinate D htwo w hw 0) =
    LaurentPolynomial.C (nodeParameter D htwo w hw) * T (-1) := by
  change polynomialMap D htwo w hw (MvPolynomial.X 0) = _
  simp only [polynomialMap,MvPolynomial.eval₂Hom_X',ite_true]

@[simp] theorem nodeMap_v : nodeMap D htwo w hw (coordinate D htwo w hw 1) = T 1 := by
  change polynomialMap D htwo w hw (MvPolynomial.X 1) = _
  simp only [polynomialMap,MvPolynomial.eval₂Hom_X',if_neg (by decide : (1:Fin 2) ≠ 0)]

/-- The actual open branch localization maps into the actual Laurent annulus. -/
def branchMap : Branch D htwo w hw →+* AnnulusPolynomial D w :=
  IsLocalization.Away.lift (coordinate D htwo w hw 1)
    (g := nodeMap D htwo w hw) (by rw[nodeMap_v];exact isUnit_T 1)

/-- Its actual inverted branch coordinate is a unit in the true localization. -/
def branchUnit : (Branch D htwo w hw)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (coordinate D htwo w hw 1)).unit

/-- The inverse-coordinate candidate is an actual Laurent evaluation on that true branch. -/
def annulusMap : AnnulusPolynomial D w →+* Branch D htwo w hw :=
  LaurentPolynomial.eval₂ (algebraMap (Integers D w) (Branch D htwo w hw))
    (branchUnit D htwo w hw)

/-- The Laurent coordinate is literally the original inverted branch coordinate. -/
theorem annulusMap_T : annulusMap D htwo w hw (T 1) =
    algebraMap (NodeRing D htwo w hw) (Branch D htwo w hw) (coordinate D htwo w hw 1) := by
  simp [annulusMap,LaurentPolynomial.eval₂_T,branchUnit,IsUnit.unit_spec]

/-- Coefficients in the genuine node map retain their original local integer values. -/
@[simp] theorem nodeMap_coefficient (a : Integers D w) :
    nodeMap D htwo w hw (coefficientMap D htwo w hw a) = LaurentPolynomial.C a := by
  change polynomialMap D htwo w hw (MvPolynomial.C a) = _
  exact MvPolynomial.eval₂Hom_C _ _ a

/-- The true Laurent inverse-coordinate map retains the original coefficient algebra. -/
@[simp] theorem annulusMap_C (a : Integers D w) :
    annulusMap D htwo w hw (LaurentPolynomial.C a) =
      algebraMap (Integers D w) (Branch D htwo w hw) a := by
  exact LaurentPolynomial.eval₂_C _ _ a

/-- The inverse coordinate is exactly the unit obtained by inverting v in the actual node ring. -/
@[simp] theorem branchUnit_val :
    (branchUnit D htwo w hw : Branch D htwo w hw) =
      algebraMap (NodeRing D htwo w hw) (Branch D htwo w hw) (coordinate D htwo w hw 1) :=
  IsUnit.unit_spec _

/-- The inverse-coordinate expression for u follows from the original node equation. -/
theorem annulusMap_nodeMap_u :
    annulusMap D htwo w hw (nodeMap D htwo w hw (coordinate D htwo w hw 0)) =
      algebraMap (NodeRing D htwo w hw) (Branch D htwo w hw) (coordinate D htwo w hw 0) := by
  rw [nodeMap_u, map_mul, annulusMap_C]
  simp only [annulusMap,LaurentPolynomial.eval₂_T,zpow_neg,zpow_one]
  apply (Units.mul_left_inj (branchUnit D htwo w hw)).mp
  rw [mul_assoc,Units.inv_mul, mul_one,branchUnit_val,← map_mul,coordinate_mul]
  rfl

/-- Both genuine coordinate maps compose to the original node-to-branch localization map. -/
theorem annulusMap_nodeMap :
    (annulusMap D htwo w hw).comp (nodeMap D htwo w hw) =
      algebraMap (NodeRing D htwo w hw) (Branch D htwo w hw) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change annulusMap D htwo w hw (nodeMap D htwo w hw (coefficientMap D htwo w hw a)) = _
    rw [nodeMap_coefficient,annulusMap_C]
    rfl
  · intro i
    fin_cases i
    · exact annulusMap_nodeMap_u D htwo w hw
    · change annulusMap D htwo w hw (nodeMap D htwo w hw (coordinate D htwo w hw 1)) = _
      rw [nodeMap_v,annulusMap_T]
      rfl

/-- The composite on the actual localized node branch is the identity. -/
theorem annulusMap_branchMap :
    (annulusMap D htwo w hw).comp (branchMap D htwo w hw) = RingHom.id (Branch D htwo w hw) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (coordinate D htwo w hw 1))
  rw [RingHom.comp_assoc,branchMap,IsLocalization.Away.lift_comp,annulusMap_nodeMap]
  rfl

/-- The composite on the actual Laurent annulus is the identity. -/
theorem branchMap_annulusMap :
    (branchMap D htwo w hw).comp (annulusMap D htwo w hw) = RingHom.id (AnnulusPolynomial D w) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial (Integers D w)))
  apply Polynomial.ringHom_ext
  · intro a
    change branchMap D htwo w hw (annulusMap D htwo w hw
      (algebraMap (Polynomial (Integers D w)) (AnnulusPolynomial D w) (Polynomial.C a))) = _
    rw [LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_C,annulusMap_C]
    change branchMap D htwo w hw
      (algebraMap (NodeRing D htwo w hw) (Branch D htwo w hw) (coefficientMap D htwo w hw a)) = _
    rw [branchMap,IsLocalization.Away.lift_eq,nodeMap_coefficient]
    simp only [RingHom.comp_apply,RingHom.id_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_C]
  · change branchMap D htwo w hw (annulusMap D htwo w hw
      (algebraMap (Polynomial (Integers D w)) (AnnulusPolynomial D w) Polynomial.X)) = _
    rw [LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_X,annulusMap_T,
      branchMap,IsLocalization.Away.lift_eq,nodeMap_v]
    simp only [RingHom.comp_apply,RingHom.id_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_X]

/-- Genuine algebraic overlap of the ORIGINAL Tate-node branch with the Laurent annulus.
Completion and the corresponding formal open immersion are separate constructions. -/
def branchEquiv : Branch D htwo w hw ≃+* AnnulusPolynomial D w :=
  RingEquiv.ofRingHom (branchMap D htwo w hw) (annulusMap D htwo w hw)
    (branchMap_annulusMap D htwo w hw) (annulusMap_branchMap D htwo w hw)

end Iut.SourceFaithful.ActualInitialThetaNodeOverlap


-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.AnnulusPolynomial
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.Branch
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.polynomialMap
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.polynomialMap_equation
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.nodeMap
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.nodeMap_u
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.nodeMap_v
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.branchMap
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.branchUnit
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.annulusMap
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.annulusMap_T
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.nodeMap_coefficient
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.annulusMap_C
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.branchUnit_val
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.annulusMap_nodeMap_u
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.annulusMap_nodeMap
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.annulusMap_branchMap
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.branchMap_annulusMap
#print axioms Iut.SourceFaithful.ActualInitialThetaNodeOverlap.branchEquiv
