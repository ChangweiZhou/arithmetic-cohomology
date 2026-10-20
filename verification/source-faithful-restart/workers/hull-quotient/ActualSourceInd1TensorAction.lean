import ActualNativeCategoryReconstruction
import ActualSourceInd2TensorAction
import ActualGaussianInd2Hull

/-!
# FULL source categorical Ind1 acts on the original arithmetic tensor packets

IUT I Definition4.1(iv), Definition4.10; III Proposition1.2(vi),
Theorem3.11(i)(Ind1). Each choice contains an ACTUAL category-isomorphism
class and one member of its WHOLE native realization fiber. The exact
upstream Reconstruction input is used only to prove that every class has
such lifts. ALL lifts are retained, including every actual Ism ambiguity.

This is not restricted to field automorphisms. The actual additive maps
are allowed to intertwine arbitrary topological Galois automorphisms;
EVERY fixed-PREQUOTIENT lattice marking is transported in the native map.
At the ground field this proves preservation of the literal source p*shell,
hence gives true boundedness for ALL categorical Ind1 images of any bounded
arithmetic input. No target Theta/q bound is an assumption.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualSourceInd1TensorAction

open NumberField Module Iut.LocalConstruct
open ActualLocalFieldRealization ActualTautologicalLogFrobenioid
open ActualMonoanalyticIsometries ActualSemilinearNativeLogAction ActualNativeCategoryReconstruction
open ActualSourceInd2TensorAction ActualSourceTensorHull ActualGaussianInd2Hull
open scoped Pointwise

variable {F : Type u} [Field F] [NumberField F]
variable (p : Nat.Primes) (L : NativeLogarithm p)

section Factor
variable (v : Place F) [hv : Fact (IsOver F p v)]
local instance : Fact (residueChar (finPart F v) = p) := ⟨hv.out.residueChar_finPart⟩
local instance : Algebra ℚ_[p] (completionAt F (finPart F v)) :=
  padicAlgebra hv.out.residueChar_finPart

/-- The ENTIRE category-automorphism realization fiber of the actual local field. -/
abbrev FactorChoice := Σ a : CategoryAutomorphism p (completionImage p (finPart F v)),
  Realization p L (completionImage p (finPart F v)) a

/-- Exact upstream reconstruction supplies lifts of EVERY class, not just a chosen suborbit. -/
theorem factorChoice_exists
    (R : Reconstruction p L (completionImage p (finPart F v)))
    (a : CategoryAutomorphism p (completionImage p (finPart F v))) :
    ∃ e : FactorChoice p L v, e.1 = a := by
  obtain ⟨e⟩ := realization_nonempty p L _ R a
  exact ⟨⟨a,e⟩,rfl⟩

/-- The actual original completion action of a FULL native categorical lift. -/
def completionAction (e : FactorChoice p L v) :
    completionAt F (finPart F v) ≃ₗ[ℚ_[p]] completionAt F (finPart F v) :=
  (completionImageEquiv p (finPart F v)).toLinearEquiv |>.trans
    ((groundEquiv e.2.native).trans (completionImageEquiv p (finPart F v)).symm.toLinearEquiv)

/-- The original completion embedding square commutes with the actual full native action. -/
theorem completionAction_embedding (e : FactorChoice p L v) (x : completionAt F (finPart F v)) :
    completionEmbedding p (finPart F v) (completionAction p L v e x) =
      e.2.native.linear (completionEmbedding p (finPart F v) x) := by
  change (((completionImageEquiv p (finPart F v)) (completionAction p L v e x) :
    completionImage p (finPart F v)) : PadicAlgCl p) = _
  change (((completionImageEquiv p (finPart F v))
    ((completionImageEquiv p (finPart F v)).symm
      (groundEquiv e.2.native ((completionImageEquiv p (finPart F v)) x))) :
        completionImage p (finPart F v)) : PadicAlgCl p) = _
  rw [AlgEquiv.apply_symm_apply, groundEquiv_val]
  rfl

/-- Actual additive factor action, not a field-automorphism substitute. -/
def factorAction (e : FactorChoice p L v) : Factor F p v ≃ₗ[ℚ_[p]] Factor F p v :=
  (completionAlgEquivFactor p v hv.out).symm.toLinearEquiv |>.trans
    ((completionAction p L v e).trans (completionAlgEquivFactor p v hv.out).toLinearEquiv)

/-- Full categorical Ind1 preserves the true normalized native source shell. -/
theorem completionAction_shell (e : FactorChoice p L v)
    (x : completionAt F (finPart F v)) (hx : x ∈ sourceCompletionShell p L v) :
    completionAction p L v e x ∈ sourceCompletionShell p L v := by
  change completionEmbedding p (finPart F v) x ∈ shellScalar p • logUnitLattice p L (completionImage p (finPart F v)) ⊤ at hx
  change completionEmbedding p (finPart F v) (completionAction p L v e x) ∈ shellScalar p • logUnitLattice p L (completionImage p (finPart F v)) ⊤
  obtain ⟨y,hy,he⟩ := hx
  rw [completionAction_embedding,←he,e.2.native.linear.map_smul]
  exact ⟨e.2.native.linear y,(top_lattice e.2.native y).mpr hy,rfl⟩

theorem factorAction_factorMk (e : FactorChoice p L v) (x : completionAt F (finPart F v)) :
    factorAction p L v e (factorMk p v x) = factorMk p v (completionAction p L v e x) := by
  change (completionAlgEquivFactor p v hv.out)
    (completionAction p L v e ((completionAlgEquivFactor p v hv.out).symm (factorMk p v x))) = _
  have hm : factorMk p v x = completionAlgEquivFactor p v hv.out x := rfl
  rw [hm,AlgEquiv.symm_apply_apply]
  rfl

/-- True source factor shells are retained for EVERY category class and EVERY lift. -/
theorem factorAction_shell (e : FactorChoice p L v) :
    factorAction p L v e '' sourceFactorShell p L v ⊆ sourceFactorShell p L v := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [factorAction_factorMk]
  exact ⟨completionAction p L v e x,completionAction_shell p L v e x hx,rfl⟩
end Factor

section Tensor
variable {ι : Type} [Fintype ι] (c : ι → Place F)
variable [hc : ∀ j, Fact (IsOver F p (c j))]
local instance tensorResidue (j : ι) : Fact (residueChar (finPart F (c j)) = p) :=
  ⟨(hc j).out.residueChar_finPart⟩

/-- All genuine local class/lift choices, without discarding the full realization fibers. -/
abbrev TensorChoices := ∀ j, FactorChoice p L (c j)

/-- Genuine source additive action on the actual completion tensor. -/
def tensorAction (e : TensorChoices p L c) :
    Tensor F (.finite p) c ≃ₗ[ℚ_[p]] Tensor F (.finite p) c :=
  PiTensorProduct.congr (fun j => factorAction p L (c j) (e j))

/-- The literal normalized native tensor shell survives the whole categorical Ind1. -/
theorem tensorAction_shell (e : TensorChoices p L c) :
    tensorAction p L c e '' (sourceTensorShell p L c : Set (Tensor F (.finite p) c)) ⊆
      sourceTensorShell p L c := by
  rintro _ ⟨x,hx,rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [show tensorAction p L c e = PiTensorProduct.congr
      (fun j => factorAction p L (c j) (e j)) from rfl,PiTensorProduct.congr_tprod]
    apply Submodule.subset_span
    exact ⟨fun j => ⟨factorAction p L (c j) (e j) (a j),
      factorAction_shell p L (c j) (e j) ⟨a j,(a j).property,rfl⟩⟩,rfl⟩
  | zero => rw[map_zero];exact (sourceTensorShell p L c).zero_mem
  | add x y _ _ hx hy => rw[map_add];exact (sourceTensorShell p L c).add_mem hx hy
  | smul r x _ hx =>
    change tensorAction p L c e ((r:ℚ_[p]) • x) ∈ _
    rw[map_smul]
    exact (sourceTensorShell p L c).smul_mem r hx

/-- WHOLE full-category possible-image family, with ALL actual native lifts. -/
def images (U : Set (Tensor F (.finite p) c)) : Set (Tensor F (.finite p) c) :=
  ⋃ e : TensorChoices p L c, tensorAction p L c e '' U

/-- Its bound is DERIVED from the actual invariant compact-open source lattice. -/
theorem images_isBounded {U : Set (Tensor F (.finite p) c)} (hU : Bornology.IsBounded U) :
    Bornology.IsBounded (images p L c U) := by
  obtain ⟨a,ha,hsub⟩ := exists_scale_into_source p L c hU
  have hbound := ((sourceTensorShell_isCompact p L c).image (continuous_const_smul a⁻¹)).isBounded
  apply hbound.subset
  rintro y hy
  obtain ⟨e,x,hx,rfl⟩ := Set.mem_iUnion.mp hy
  refine ⟨tensorAction p L c e (a • x),tensorAction_shell p L c e ⟨a • x,hsub ⟨x,hx,rfl⟩,rfl⟩,?_⟩
  rw[map_smul]
  change a⁻¹ • (a • tensorAction p L c e x) = tensorAction p L c e x
  exact inv_smul_smul₀ ha _

/-- True linear actions send original open arithmetic regions to open regions. -/
theorem images_isOpen {U : Set (Tensor F (.finite p) c)} (hU : IsOpen U) :
    IsOpen (images p L c U) :=
  isOpen_iUnion fun e => (tensorAction p L c e).toContinuousLinearEquiv.toHomeomorph.isOpenMap U hU
/-- The exact earlier reconstruction input makes the entire genuine choice family inhabited. -/
theorem tensorChoices_nonempty
    (R : ∀ j, Reconstruction p L (completionImage p (finPart F (c j)))) :
    Nonempty (TensorChoices p L c) := by
  classical
  exact ⟨fun j => ⟨SourceCategoryIsomorphismClasses.identity _,
    (realization_nonempty p L _ (R j) _).some⟩⟩

/-- ALL full-category native images of an actual compact open nonempty region are admissible. -/
theorem images_admissible
    (R : ∀ j, Reconstruction p L (completionImage p (finPart F (c j))))
    {U : Set (Tensor F (.finite p) c)}
    (hUc : IsCompact U) (hUo : IsOpen U) (hUne : U.Nonempty) :
    images p L c U ∈ admissible (.finite p) c := by
  have ho := images_isOpen p L c hUo
  have hb := images_isBounded p L c hUc.isBounded
  obtain ⟨e⟩ := tensorChoices_nonempty p L c R
  have hn : (images p L c U).Nonempty := by
    obtain ⟨x,hx⟩ := hUne
    exact ⟨tensorAction p L c e x,Set.mem_iUnion.mpr ⟨e,⟨x,hx,rfl⟩⟩⟩
  exact ⟨hn,hb.isCompact_closure,ho.measurableSet,ho.measure_pos _ hn,hb.measure_lt_top⟩

end Tensor
end Iut.SourceFaithful.ActualSourceInd1TensorAction

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.FactorChoice
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.factorChoice_exists
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.completionAction
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.completionAction_embedding
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.factorAction
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.completionAction_shell
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.factorAction_factorMk
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.factorAction_shell
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.tensorResidue
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.TensorChoices
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.tensorAction
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.tensorAction_shell
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.images
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.images_isBounded
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.images_isOpen
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.tensorChoices_nonempty
#print axioms Iut.SourceFaithful.ActualSourceInd1TensorAction.images_admissible
