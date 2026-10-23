import GateANodeCuspTheta
import GateACuspThetaFullRestriction
/-!
# Gate A3: sheaf-level gluing of the cusp theta element on the actual chain

Specializes `GateACuspThetaFullRestriction.gen_cusp_compat` (built on the restriction equations
for ARBITRARY completed node-ring elements) to the ORIGINAL root chain (original integer base, original prescribed root
parameter `r`), and proves the sheaf-level compatibility
`res_i θ_i = (-T^M) · res_{i+1} θ_{i+1}` on the actual overlap open and on the literal
intersection of adjacent node images (`cuspTheta_overlap_compat`,
`cuspTheta_intersection_compat`). Here `θ_i` is the node section of the SAME element
`GateANodeCuspTheta.nodeCuspTheta` on every node (the chain is translation invariant), and
`-T^M` is the literal original overlap section `overlapLaurentSection i (-T^M)`.

No identification with EtTh's `s1`, `L_N`, or `R_N` is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateACuspThetaSectionCompat
open GateAOriginalOverlapRestriction GateACuspThetaFullRestriction

open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain LocalSourceBindingFormalOverlapUnits
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- Original node sections of arbitrary completed node-ring elements. -/
def nodeSectionFull (i : ULift.{u} ℤ) : NodeRing D w htwo hw →+*
    (sourceSpace D w htwo hw).presheaf.obj (op (chartOpen D w htwo hw i)) :=
  @genNodeSectionFull (Integers D w) inferInstance inferInstance (maximalIdeal D w)
    (parameter D w htwo hw) (rootChain D w htwo hw).toLocallyRingedSpace
    (rootChart D w htwo hw i) (rootChart_open D w htwo hw i)

variable {M : ℕ}

/-- The original cusp theta element of the actual node ring. -/
def cuspThetaElement (hM : 0 < M) : NodeRing D w htwo hw :=
  GateANodeCuspTheta.nodeCuspTheta (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
    (parameter_mem D w htwo hw) hM

/-- The original cusp transition `-T^M`, as a literal original overlap section. -/
def cuspTransition (M : ℕ) (i : ULift.{u} ℤ) :=
  overlapLaurentSection D w htwo hw i (-LaurentPolynomial.T (M : ℤ))

theorem cuspTransition_isUnit (M : ℕ) (i : ULift.{u} ℤ) :
    IsUnit (cuspTransition D w htwo hw M i) :=
  ((LaurentPolynomial.isUnit_T (R := Integers D w) (M : ℤ)).neg).map
    (overlapLaurentSection D w htwo hw i)

set_option maxHeartbeats 1000000 in
/-- **Sheaf-level cusp theta compatibility on the actual overlap open** of the original
nodes `i` and `j = i + 1`. -/
theorem cuspTheta_overlap_compat (hM : 0 < M) {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1) :
    ((sourceSpace D w htwo hw).presheaf.map
        (homOfLE (overlap_le_chart D w htwo hw i)).op).hom
        (nodeSectionFull D w htwo hw i (cuspThetaElement D w htwo hw hM)) =
      cuspTransition D w htwo hw M i *
        ((sourceSpace D w htwo hw).presheaf.map
          (homOfLE (GateAOriginalDivisorCompatibility.overlap_le_next D w htwo hw hij)).op).hom
          (nodeSectionFull D w htwo hw j (cuspThetaElement D w htwo hw hM)) :=
  @gen_cusp_compat (Integers D w) inferInstance inferInstance (maximalIdeal D w)
    (parameter D w htwo hw) (rootChain D w htwo hw).toLocallyRingedSpace
    (rootChart D w htwo hw i) (rootChart D w htwo hw j)
    (rootChart_open D w htwo hw i) (rootChart_open D w htwo hw j)
    (overlapMap D w htwo hw i) (overlapMap_isOpenImmersion D w htwo hw i) rfl
    (GateAOriginalNeighborMap.rootChart_neighbor D w htwo hw i j hij)
    (overlap_le_chart D w htwo hw i)
    (GateAOriginalDivisorCompatibility.overlap_le_next D w htwo hw hij)
    (parameter_mem D w htwo hw) M hM

/-- The same compatibility on the literal intersection of adjacent original node images,
with the transported original cusp transition. -/
theorem cuspTheta_intersection_compat (hM : 0 < M) {i j : ULift.{u} ℤ}
    (hij : j.down - i.down = 1) :
    ((sourceSpace D w htwo hw).presheaf.map
        (homOfLE (inf_le_left : chartOpen D w htwo hw i ⊓ chartOpen D w htwo hw j ≤
          chartOpen D w htwo hw i)).op).hom
        (nodeSectionFull D w htwo hw i (cuspThetaElement D w htwo hw hM)) =
      ((sourceSpace D w htwo hw).presheaf.map
        (eqToHom (congrArg op (overlapOpen_eq D w htwo hw hij)))).hom
        (cuspTransition D w htwo hw M i) *
        ((sourceSpace D w htwo hw).presheaf.map
          (homOfLE (inf_le_right : chartOpen D w htwo hw i ⊓ chartOpen D w htwo hw j ≤
            chartOpen D w htwo hw j)).op).hom
          (nodeSectionFull D w htwo hw j (cuspThetaElement D w htwo hw hM)) := by
  have h := congrArg (fun z => ((sourceSpace D w htwo hw).presheaf.map
    (eqToHom (congrArg op (overlapOpen_eq D w htwo hw hij)))).hom z)
    (cuspTheta_overlap_compat D w htwo hw hM hij)
  simp only [map_mul] at h
  rw [presheaf_map_map, presheaf_map_map] at h
  exact h

end Iut.SourceFaithful.GateACuspThetaSectionCompat
#print axioms Iut.SourceFaithful.GateACuspThetaSectionCompat.cuspTheta_overlap_compat
#print axioms Iut.SourceFaithful.GateACuspThetaSectionCompat.cuspTheta_intersection_compat
