import ActualOriginalThetaTemperedDecomposition
import ValuationConjugacy

/-!
# The decomposition lift is exactly a statement about the pinned valuation on `L_X · K̄`

`ActualOriginalThetaTemperedDecomposition` reduced tempered arithmetic surjectivity (the last
open Gate A obligation for the full `ArithmeticProjection` bundle) to `DecompositionLift`:
every `g ∈ G_K` is the constant restriction of an automorphism of `Ω` over `L_X` preserving the
pinned valuation ring `V` of the actual tempered group.

This file proves that `DecompositionLift` only depends on the restriction of `V` to the
compositum `L_X · c(K̄)` of the curve field with the fixed constant embedding `c`
(`constantCompositum`):

* `decompositionLift_iff` : `DecompositionLift` holds iff every `g ∈ G_K` is the constant
  restriction of an automorphism over `L_X` preserving `V` on the elements of
  `L_X · c(K̄)`;
* `arithmetic_surjective_of_compositumStable`, `arithmeticProjection_of_compositumStable` :
  consequently tempered arithmetic surjectivity and the full source bundle follow from that
  compositum statement.

The converse direction uses the conjugacy of extensions of a valuation in the infinite Galois
extension `Ω / (L_X · c(K̄))` (`ValuationConjugacy.exists_fixing_comp_mem_iff`).

Status: this does NOT prove `DecompositionLift`.  The pinned valuation is a `Classical.choose`
of an existence statement whose only specification is its restriction to the constant field;
whether its restriction to `L_X · c(K̄)` is stable under `G_K` is not determined by that
specification (informally, outside Lean: it fails for valuations of `L_X` centred at a
non-rational closed point).  Closing Gate A's
tempered part therefore still needs a change-of-basepoint isomorphism for the tempered fibre
functor of the pinned dependency.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option maxHeartbeats 1000000
attribute [local instance low] Classical.propDecidable
universe u

namespace Iut.SourceFaithful.ActualOriginalThetaDecompositionValuation
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaConstantRestriction ActualOriginalThetaNativeConstants
open ActualOriginalThetaTemperedDecomposition

variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)

/-- The curve field `L_X`: the fixed field of the actual `H_L = Hgp false`. -/
abbrev curveField : IntermediateField (Genuine.baseField (localCurve h27 D w).E)
    (FunctionClosure h27 D w) :=
  IntermediateField.fixedField (Genuine.Hgp (localCurve h27 D w).E (localCurve h27 D w).level
    (localCurve h27 D w).M false)

/-- The compositum `L_X · c(K̄)` of the curve field with the image of the fixed constant
embedding `c = nativeConstants`. -/
def constantCompositum : IntermediateField (Genuine.baseField (localCurve h27 D w).E)
    (FunctionClosure h27 D w) :=
  IntermediateField.adjoin (Genuine.baseField (localCurve h27 D w).E)
    ((curveField h27 D w : Set (FunctionClosure h27 D w)) ∪
      Set.range (nativeConstants h27 D w))

/-- The pinned valuation ring of the actual tempered group. -/
abbrev pinned : ValuationSubring (FunctionClosure h27 D w) :=
  pinnedValuation (localCurve h27 D w).E (localCurve h27 D w).level
    (localCurve h27 D w).M (localCurve h27 D w).pm

/-- **Compositum stability**: every `g ∈ G_K` is the constant restriction of an automorphism
over `L_X` which preserves the pinned valuation ring on the elements of `L_X · c(K̄)`. -/
def CompositumStable : Prop :=
  ∀ g : GK h27 D w, ∃ s : Genuine.Gal (localCurve h27 D w).E,
    s ∈ Genuine.Hgp (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M false ∧
      (∀ x ∈ constantCompositum h27 D w, s x ∈ pinned h27 D w ↔ x ∈ pinned h27 D w) ∧
      galRestriction h27 D w s = g

instance isGalois_compositum :
    IsGalois (constantCompositum h27 D w) (FunctionClosure h27 D w) :=
  IsGalois.tower_top_of_isGalois (Genuine.baseField (localCurve h27 D w).E)
    (constantCompositum h27 D w) (FunctionClosure h27 D w)

/-- An automorphism fixing `L_X` pointwise lies in the actual `H_L`. -/
theorem mem_Hgp_of_fix (τ : Genuine.Gal (localCurve h27 D w).E)
    (hτ : ∀ x ∈ curveField h27 D w, τ x = x) :
    τ ∈ Genuine.Hgp (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M false := by
  have hH := InfiniteGalois.fixingSubgroup_fixedField
    ⟨Genuine.Hgp (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M false,
      Genuine.isClosed_Hgp _ _ _ _⟩
  change τ ∈ ((⟨Genuine.Hgp (localCurve h27 D w).E (localCurve h27 D w).level
    (localCurve h27 D w).M false, Genuine.isClosed_Hgp _ _ _ _⟩ :
      ClosedSubgroup (Genuine.Gal (localCurve h27 D w).E)) : Subgroup _)
  rw [← hH]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hτ x hx

/-- An automorphism fixing the constants restricts trivially to `G_K`. -/
theorem galRestriction_eq_one_of_fix (τ : Genuine.Gal (localCurve h27 D w).E)
    (hτ : ∀ a, τ (nativeConstants h27 D w a) = nativeConstants h27 D w a) :
    galRestriction h27 D w τ = 1 := by
  have h : ∀ a, galoisAction h27 D w (galRestriction h27 D w τ) a = a := by
    intro a
    apply (nativeConstants h27 D w).injective
    rw [galRestriction_spec, hτ]
  change (galRestriction h27 D w τ : PadicAlgCl (ActualNonarchPrimeStrip.prime D w) ≃ₐ[
      ActualNonarchPrimeStrip.localField D w] PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) = 1
  exact AlgEquiv.ext h

/-- **The decomposition lift only depends on the pinned valuation on `L_X · c(K̄)`.** -/
theorem decompositionLift_iff :
    DecompositionLift h27 D w ↔ CompositumStable h27 D w := by
  constructor
  · intro hlift g
    obtain ⟨s, hs, hV, hg⟩ := hlift g
    exact ⟨s, hs, fun x _ => hV x, hg⟩
  · intro hst g
    obtain ⟨s₀, hs₀, hV₀, hg₀⟩ := hst g
    obtain ⟨τ, hτfix, hτ⟩ := ValuationConjugacy.exists_fixing_comp_mem_iff
      (constantCompositum h27 D w) (pinned h27 D w) s₀ hV₀
    have hτL : ∀ x ∈ curveField h27 D w, τ x = x := fun x hx =>
      hτfix x (IntermediateField.subset_adjoin _ _ (Or.inl hx))
    have hτc : ∀ a, τ (nativeConstants h27 D w a) = nativeConstants h27 D w a := fun a =>
      hτfix _ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩))
    refine ⟨s₀ * τ, Subgroup.mul_mem _ hs₀ (mem_Hgp_of_fix h27 D w τ hτL), fun x => hτ x, ?_⟩
    rw [map_mul, galRestriction_eq_one_of_fix h27 D w τ hτc, mul_one, hg₀]

/-- **Tempered arithmetic surjectivity from compositum stability.** -/
theorem arithmetic_surjective_of_compositumStable (hst : CompositumStable h27 D w) :
    Function.Surjective ((restriction h27 D w).comp (tempToEtale h27 D w)) :=
  arithmetic_surjective_of_decompositionLift h27 D w ((decompositionLift_iff h27 D w).2 hst)

/-- **The full source bundle from compositum stability**, with the constructed constants and
restriction. -/
def arithmeticProjection_of_compositumStable (hst : CompositumStable h27 D w) :
    ArithmeticProjection h27 D w :=
  arithmeticProjection_of_decompositionLift h27 D w ((decompositionLift_iff h27 D w).2 hst)

end Iut.SourceFaithful.ActualOriginalThetaDecompositionValuation

#print axioms Iut.SourceFaithful.ActualOriginalThetaDecompositionValuation.decompositionLift_iff
#print axioms Iut.SourceFaithful.ActualOriginalThetaDecompositionValuation.arithmeticProjection_of_compositumStable
