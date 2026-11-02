module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentGeometry
public import Mathlib.Topology.Homeomorph.Lemmas


/-! Integrality of the literal reduced original component follows from its
already proved prime-point closure and actual closed immersion. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- The original component is irreducible through its exact immersion range. -/
theorem originalVerticalComponent_irreducibleSpace
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    IrreducibleSpace (originalVerticalComponentScheme C x v hx) := by
  let i := originalVerticalComponentImmersion C x v hx
  letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C x v hx
  have hr : IsIrreducible (Set.range i) := by
    rw [originalVerticalComponentImmersion_range]
    exact (isIrreducible_singleton (x := x.1)).closure
  letI : IrreducibleSpace (Set.range i) := isIrreducible_iff_irreducibleSpace.mp hr
  exact i.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr inferInstance

/-- Reducedness was proved for this actual component; together with its
proved irreducibility this gives genuine integral local coordinate rings. -/
theorem originalVerticalComponent_isIntegral
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v) :
    IsIntegral (originalVerticalComponentScheme C x v hx) :=
  (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨originalVerticalComponent_irreducibleSpace C x v hx,
      originalVerticalComponent_isReduced C x v hx⟩

end ArithCoh.Faltings.Calculus
