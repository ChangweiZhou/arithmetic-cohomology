import LocalSourceAssemblyOriginalFunctionClosure

/-! The LITERAL original source function-field Galois action fixes the SAME
constructed whole global core function map. Underlying curves are transported
only along the equality carried by the original source cover. No assumed
commuting Galois square or source arithmetic projection is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyOriginalFunctionAction

open Iut.Anabelian NumberField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open LocalSourceAssemblyCoricLocalization LocalSourceAssemblyCoreFunctionLocalization
open LocalSourceAssemblyOriginalFunctionClosure

attribute [local instance] Classical.propDecidable

private def fieldCurveEquiv {k : Type u} [Field k]
    {E E' : WeierstrassCurve k} (h : E = E') : Genuine.Ω E ≃ₐ[k] Genuine.Ω E' := by
  subst E'
  exact AlgEquiv.refl

private def galoisCurveEquiv {k : Type u} [Field k]
    {E E' : WeierstrassCurve k} (h : E = E') : Genuine.Gal E ≃* Genuine.Gal E' := by
  subst E'
  exact MulEquiv.refl _

private theorem fieldCurveEquiv_action {k : Type u} [Field k]
    {E E' : WeierstrassCurve k} (h : E = E') (sigma : Genuine.Gal E) (z : Genuine.Ω E') :
    sigma (fieldCurveEquiv h.symm z) =
      fieldCurveEquiv h.symm (galoisCurveEquiv h sigma z) := by
  subst E'
  rfl

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27

private theorem originalLocalCore_bot : (originalLocalCore D w).M = ⊥ := by
  simp only [originalLocalCore, Iut.localize, Orbicurve.baseChange,
    Iut.OrbicurveDataSection.CK, Iut.OrbicurveDataSection.CF,
    Orbicurve.pmQuotient, Orbicurve.oncePunctured, AddSubgroup.map_bot]

/-- The original native hemi core has full prequotient group. Thus ALL
actual native function-field automorphisms fix this global core map. -/
theorem functionValue_fixed_all (sigma : Genuine.Gal (originalLocalCore D w).E)
    (f : CoreFunctions h27 D S) :
    sigma (functionValue h27 D S w f) = functionValue h27 D S w f := by
  have hs : sigma ∈ Genuine.Hgp (originalLocalCore D w).E (originalLocalCore D w).level
      (originalLocalCore D w).M (originalLocalCore D w).pm := by
    change sigma ∈ Genuine.Hgp (originalLocalCore D w).E 1 (originalLocalCore D w).M true
    rw [originalLocalCore_bot, Genuine.Hgp_one_bot_true]
    trivial
  exact functionValue_fixed h27 D S w ⟨sigma, hs⟩ f

/-- The SAME formula in the actual original underlined-source function closure,
for the full original native Galois group, before taking inertia quotients. -/
theorem sourceFunctionValue_fixed_all (sigma : Genuine.Gal (localCurve h27 D w).E)
    (f : CoreFunctions h27 D S) :
    sigma (sourceFunctionValue h27 D S w f) = sourceFunctionValue h27 D S w f := by
  change sigma (originalClosureEquiv h27 D w (functionValue h27 D S w f)) = _
  have he := fieldCurveEquiv_action (originalCurve_eq h27 D w) sigma
    (functionValue h27 D S w f)
  change sigma (originalClosureEquiv h27 D w (functionValue h27 D S w f)) =
    originalClosureEquiv h27 D w
      (galoisCurveEquiv (originalCurve_eq h27 D w) sigma (functionValue h27 D S w f)) at he
  rw [he, functionValue_fixed_all]
  rfl

/-- In particular this holds on the actual original covering subgroup. -/
theorem sourceFunctionValue_fixed (sigma : CurveGalois h27 D w)
    (f : CoreFunctions h27 D S) :
    sigma.val (sourceFunctionValue h27 D S w f) = sourceFunctionValue h27 D S w f :=
  sourceFunctionValue_fixed_all h27 D S w sigma.val f

end Iut.SourceFaithful.LocalSourceAssemblyOriginalFunctionAction

#print axioms Iut.SourceFaithful.LocalSourceAssemblyOriginalFunctionAction.functionValue_fixed_all
#print axioms Iut.SourceFaithful.LocalSourceAssemblyOriginalFunctionAction.sourceFunctionValue_fixed_all
#print axioms Iut.SourceFaithful.LocalSourceAssemblyOriginalFunctionAction.sourceFunctionValue_fixed

