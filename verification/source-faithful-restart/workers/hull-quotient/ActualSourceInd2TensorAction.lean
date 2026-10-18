import ActualMonoanalyticIsometries
import ActualLocalFieldRealization
import Iut.Concrete.LocalConstruct.ThetaAdmissible

/-!
# Source Ind2 acts additively on the actual completion tensor packets

III Theorem3.11(i)(a),(Ind2), pp153-154, via Proposition1.2(vi).
Each factor has its OWN full G-isometry, transported from the actual native
logarithmic unit module to the original number-field completion. Tensoring
these LINEAR maps preserves their additive, potentially nonmultiplicative,
meaning. No restriction to field/ring automorphisms is made.

The source shell is defined from the actual native log of the IMAGE of
prequotient fixed units. This is not the IUT IV owner-specified theta region
or an a priori containing maximal order. The whole Ind1/Ind3 family remains
separate from this source-prescribed Ind2 operation.
-/

noncomputable section
universe u
namespace Iut.SourceFaithful.ActualSourceInd2TensorAction

open NumberField Module
open Iut.LocalConstruct
open Iut.SourceFaithful.ActualLocalFieldRealization
open Iut.SourceFaithful.ActualMonoanalyticIsometries
open Iut.SourceFaithful.ActualTautologicalLogFrobenioid
open scoped Pointwise

variable {F : Type u} [Field F] [NumberField F]
variable (p : Nat.Primes) (L : NativeLogarithm p)

section Factor

variable (v : Place F) [hv : Fact (IsOver F p v)]
local instance : Fact (residueChar (finPart F v) = p) := ⟨hv.out.residueChar_finPart⟩
local instance : Algebra ℚ_[p] (completionAt F (finPart F v)) :=
  padicAlgebra hv.out.residueChar_finPart

/-- Full source isometries for the ACTUAL selected completion's Galois group. -/
abbrev FactorIsm := Ism p L (completionImage p (finPart F v))

/-- The genuine additive source action on the original completion. -/
def completionAction (e : FactorIsm p L v) :
    completionAt F (finPart F v) ≃ₗ[ℚ_[p]] completionAt F (finPart F v) :=
  (completionImageEquiv p (finPart F v)).toLinearEquiv |>.trans
    ((baseLinearEquiv p L _ e).trans (completionImageEquiv p (finPart F v)).symm.toLinearEquiv)

/-- Exact ambient action through the ORIGINAL completion embedding. -/
theorem completionAction_embedding (e : FactorIsm p L v) (x : completionAt F (finPart F v)) :
    completionEmbedding p (finPart F v) (completionAction p L v e x) =
      e.val (completionEmbedding p (finPart F v) x) := by
  change (((completionImageEquiv p (finPart F v)) (completionAction p L v e x) :
    completionImage p (finPart F v)) : PadicAlgCl p) = _
  change (((completionImageEquiv p (finPart F v))
    ((completionImageEquiv p (finPart F v)).symm
      (baseLinearEquiv p L _ e ((completionImageEquiv p (finPart F v)) x))) :
        completionImage p (finPart F v)) : PadicAlgCl p) = _
  rw [AlgEquiv.apply_symm_apply, baseLinearEquiv_val]
  rfl

/-- Actual linear action on the native tensor factor, without ring preservation. -/
def factorAction (e : FactorIsm p L v) : Factor F p v ≃ₗ[ℚ_[p]] Factor F p v :=
  (completionAlgEquivFactor p v hv.out).symm.toLinearEquiv |>.trans
    ((completionAction p L v e).trans (completionAlgEquivFactor p v hv.out).toLinearEquiv)

/-- The EXACT source normalizing scalar: p* = p for odd p, and p* = 4 at p=2.
III Proposition 1.2(i), p24; Remark 1.2.2(i), p37; AbsTopIII Theorem 3.1. -/
def shellScalar : ℚ_[p] := (if (p : ℕ) = 2 then (4 : ℚ_[p]) else (p : ℕ))⁻¹

/-- The genuine local source shell from the native logarithm and prequotient units. -/
def sourceCompletionShell : Set (completionAt F (finPart F v)) :=
  (completionEmbedding p (finPart F v)) ⁻¹'
    (shellScalar p • logUnitLattice p L (completionImage p (finPart F v)) ⊤)

/-- This source shell is retained by EVERY actual Ind2 isometry. -/
theorem completionAction_shell (e : FactorIsm p L v)
    (x : completionAt F (finPart F v)) (hx : x ∈ sourceCompletionShell p L v) :
    completionAction p L v e x ∈ sourceCompletionShell p L v := by
  change completionEmbedding p (finPart F v) x ∈ shellScalar p • logUnitLattice p L (completionImage p (finPart F v)) ⊤ at hx
  change completionEmbedding p (finPart F v) (completionAction p L v e x) ∈ shellScalar p • logUnitLattice p L (completionImage p (finPart F v)) ⊤
  obtain ⟨y, hy, he⟩ := hx
  rw [completionAction_embedding, ← he, e.val.map_smul]
  exact ⟨e.val y, (e.property.2 ⊤ isOpen_univ y).mpr hy, rfl⟩

/-- The actual native factor shell, still defined from its source unit image. -/
def sourceFactorShell : Set (Factor F p v) := factorMk p v '' sourceCompletionShell p L v

theorem factorAction_factorMk (e : FactorIsm p L v) (x : completionAt F (finPart F v)) :
    factorAction p L v e (factorMk p v x) = factorMk p v (completionAction p L v e x) := by
  change (completionAlgEquivFactor p v hv.out)
    (completionAction p L v e ((completionAlgEquivFactor p v hv.out).symm (factorMk p v x))) = _
  have hm : factorMk p v x = completionAlgEquivFactor p v hv.out x := rfl
  rw [hm, AlgEquiv.symm_apply_apply]
  rfl

/-- All source factor shells survive the actual additive Ind2 action. -/
theorem factorAction_shell (e : FactorIsm p L v) :
    factorAction p L v e '' sourceFactorShell p L v ⊆ sourceFactorShell p L v := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [factorAction_factorMk]
  exact ⟨completionAction p L v e x, completionAction_shell p L v e x hx, rfl⟩

end Factor

section Tensor

variable {ι : Type} [Fintype ι] (c : ι → Place F)
variable [hc : ∀ j, Fact (IsOver F p (c j))]

/-- ALL independent source isometry choices on the actual tensor factors. -/
abbrev TensorIsm := ∀ j, FactorIsm p L (c j)

/-- The prescribed tensor action is linear, with no multiplication-preservation assertion. -/
def tensorAction (e : TensorIsm p L c) :
    Tensor F (.finite p) c ≃ₗ[ℚ_[p]] Tensor F (.finite p) c :=
  PiTensorProduct.congr (fun j => factorAction p L (c j) (e j))

/-- The original source monoanalytic integral structure as a genuine tensor span. -/
def sourceTensorShell : Submodule ℤ_[p] (Tensor F (.finite p) c) :=
  Submodule.span ℤ_[p] (Set.range fun a : ∀ j, sourceFactorShell p L (c j) =>
    PiTensorProduct.tprod ℚ_[p] (fun j => (a j : Factor F p (c j))))

/-- Every independent source factor isometry preserves that actual tensor integral structure. -/
theorem tensorAction_shell (e : TensorIsm p L c) :
    tensorAction p L c e '' (sourceTensorShell p L c : Set (Tensor F (.finite p) c)) ⊆
      sourceTensorShell p L c := by
  rintro _ ⟨x, hx, rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [show tensorAction p L c e = PiTensorProduct.congr
      (fun j => factorAction p L (c j) (e j)) from rfl, PiTensorProduct.congr_tprod]
    apply Submodule.subset_span
    exact ⟨fun j => ⟨factorAction p L (c j) (e j) (a j),
      factorAction_shell p L (c j) (e j) ⟨a j, (a j).property, rfl⟩⟩, rfl⟩
  | zero => rw [map_zero]; exact (sourceTensorShell p L c).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (sourceTensorShell p L c).add_mem hx hy
  | smul r x _ hx =>
    change tensorAction p L c e ((r : ℚ_[p]) • x) ∈ _
    rw [map_smul]
    exact (sourceTensorShell p L c).smul_mem r hx

end Tensor
end Iut.SourceFaithful.ActualSourceInd2TensorAction

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.FactorIsm
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.completionAction
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.completionAction_embedding
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.factorAction
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.shellScalar
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.sourceCompletionShell
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.completionAction_shell
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.sourceFactorShell
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.factorAction_factorMk
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.factorAction_shell
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.TensorIsm
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.tensorAction
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.sourceTensorShell
#print axioms Iut.SourceFaithful.ActualSourceInd2TensorAction.tensorAction_shell
