import GateASourceLineTwistPullback
import Iut.SourceFaithful.Algebra.RefinedAdjointFrame
/-! Source draft. Explicit GENERIC bridge between the original comap cocycle
and the checked canonical kernel comap. The named mate transports its domain
before composing; arithmetic tower conversion is not delegated to the kernel. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateASourceLineCanonicalMateBridge
variable {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X) {ι : Type}
  {U : ι → Opens X} (c : ModCocycle U)

/-- Equality of the two EXISTING definitions, proved before actualTower. -/
theorem kernelCocycle_eq_source :
    PullbackTwistCounitKernel.cocycleComap f c =
      GateASourceLineTwistPullback.cocycleComap f c := rfl

/-- Explicit canonical-to-original domain transport. -/
def canonicalDomainIso :
    modTwist (SheafOfModules.unit Y.ringSheaf) (PullbackTwistCounitKernel.cocycleComap f c) ≅
      modTwist (SheafOfModules.unit Y.ringSheaf) (GateASourceLineTwistPullback.cocycleComap f c) :=
  (modTwistFunctorCongr (kernelCocycle_eq_source f c)).app
    (SheafOfModules.unit Y.ringSheaf)

private theorem canonicalDomainIso_hom_id :
    (canonicalDomainIso f c).hom =
      𝟙 (modTwist (SheafOfModules.unit Y.ringSheaf)
        (PullbackTwistCounitKernel.cocycleComap f c)) := by
  apply modHom_ext
  intro W s
  apply modTwist_ext
  intro i
  rfl

variable {V : ι → Opens Y} (d : ModCocycle V)
  (e : modTwist (SheafOfModules.unit Y.ringSheaf) (GateASourceLineTwistPullback.cocycleComap f c) ⟶
    modTwist (SheafOfModules.unit Y.ringSheaf) d)

/-- Named constructor with exact canonical domain and explicit original-domain
transport. This is the SAME old mate, not a different selected morphism. -/
def framedMate : modTwist (SheafOfModules.unit X.ringSheaf) c ⟶
    (SheafOfModules.pushforward f.toRingSheafHom).obj (modTwist (SheafOfModules.unit Y.ringSheaf) d) :=
  PullbackTwistCounitKernel.unitTwistToPushforward f c ≫
    (SheafOfModules.pushforward f.toRingSheafHom).map ((canonicalDomainIso f c).hom ≫ e)

/-- Equality with the original concrete composition is DERIVED generically. -/
theorem framedMate_eq_comp : framedMate f c d e =
    PullbackTwistCounitKernel.unitTwistToPushforward f c ≫
      (SheafOfModules.pushforward f.toRingSheafHom).map e := by
  unfold framedMate
  rw [canonicalDomainIso_hom_id, Category.id_comp]

variable (hV : ∀ i, V i ≤ GateASourceLineTwistPullback.sourcePreimage f (U i))
  (he : ∀ W (t : (modTwist (SheafOfModules.unit Y.ringSheaf)
      (GateASourceLineTwistPullback.cocycleComap f c)).val.obj (op W)) i,
    modTwistComp (e.val.app (op W) t) i =
      modTwistSectionsEquiv (GateASourceLineTwistPullback.cocycleComap f c) i
        (inf_le_right.trans (hV i)) (modRes t (W ⊓ V i) inf_le_left))

include he in
/-- Original normalization frames transport to the canonical kernel domain,
without converting concrete arithmetic cocycle records. -/
theorem transported_frame (W : Opens Y)
    (t : (modTwist (SheafOfModules.unit Y.ringSheaf)
      (PullbackTwistCounitKernel.cocycleComap f c)).val.obj (op W)) (i : ι) :
    modTwistComp ((((canonicalDomainIso f c).hom ≫ e).val.app (op W)) t) i =
      modTwistSectionsEquiv (PullbackTwistCounitKernel.cocycleComap f c) i
        (inf_le_right.trans (hV i)) (modRes t (W ⊓ V i) inf_le_left) := by
  refine (he W ((canonicalDomainIso f c).hom.val.app (op W) t) i).trans ?_
  simp only [modTwistSectionsEquiv_apply, modTwistComp_res, modRes_res]
  rfl

include he in
/-- Coefficient theorem for the NAMED mate; concrete source adapters only
specialize this exact declaration, with no inferred cocycle conversion. -/
theorem framedMate_frame (W : Opens X)
    (s : (modTwist (SheafOfModules.unit X.ringSheaf) c).val.obj (op W)) (i : ι) :
    modTwistComp ((framedMate f c d e).val.app (op W) s) i =
      modRes (GateASourceLineTwistPullback.sourceSection f (modTwistComp s i))
        (GateASourceLineTwistPullback.sourcePreimage f W ⊓ V i)
        (inf_le_inf le_rfl (hV i)) :=
  RefinedAdjointFrame.composite_frame f hV
    (PullbackTwistCounitKernel.cocycleComap f c) d
    ((canonicalDomainIso f c).hom ≫ e)
    (transported_frame f c d e hV he) W s i
end Iut.SourceFaithful.GateASourceLineCanonicalMateBridge
#print axioms Iut.SourceFaithful.GateASourceLineCanonicalMateBridge.kernelCocycle_eq_source
#print axioms Iut.SourceFaithful.GateASourceLineCanonicalMateBridge.canonicalDomainIso
#print axioms Iut.SourceFaithful.GateASourceLineCanonicalMateBridge.framedMate_eq_comp
#print axioms Iut.SourceFaithful.GateASourceLineCanonicalMateBridge.transported_frame
#print axioms Iut.SourceFaithful.GateASourceLineCanonicalMateBridge.framedMate_frame
