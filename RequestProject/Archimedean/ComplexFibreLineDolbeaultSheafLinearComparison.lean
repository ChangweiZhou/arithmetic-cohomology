module

public import RequestProject.Archimedean.ComplexFibreHolomorphicLineCohomologyScalars
public import RequestProject.Archimedean.ComplexFibreLineDolbeaultSheafCohomology

/-!
# Complex linearity of the actual Dolbeault / sheaf-cohomology comparison

The scalar structure on holomorphic sheaf cohomology was independently
constructed from the actual scalar sheaf endomorphisms and Ext functoriality.
The actual extension-class connecting map is complex linear. Its already
proved kernel and surjectivity give the existing first isomorphism theorem
on the full dbar cokernel.
Linearity is proved on actual global one-form representatives, and the H⁰
and H¹ linear comparisons retain the previously checked additive maps.

No algebraic/analytic comparison, finite-dimensionality, Hodge theorem,
or metric statement is used or asserted here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineDolbeaultSheafLinearComparisonPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The degree-zero comparison is complex linear for the independently
constructed intrinsic scalar action on actual holomorphic sheaf cohomology. -/
def complexFibreLineDolbeaultH0LinearEquivSheafH0 :
    (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0 ≃ₗ[ℂ]
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 0 ⊤ :=
  (complexFibreLineDolbeaultH0IsoHolomorphic C σ hSmooth L).toLinearEquiv.trans
    ((complexFibreHolomorphicLineSheaf_topEquiv C σ hSmooth L).symm.trans
      (complexFibreHolomorphicLineH0EquivSections C σ hSmooth L ⊤).symm)

/-- The new linear H⁰ comparison retains the checked additive map. -/
theorem complexFibreLineDolbeaultH0LinearEquivSheafH0_toAddEquiv :
    (complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L).toAddEquiv =
      complexFibreLineDolbeaultH0EquivSheafH0 C σ hSmooth L := by
  ext x
  rfl

/-- The genuine global connecting map, with its scalar linearity supplied by
the actual scalar endomorphism of the Dolbeault short exact sequence. -/
def complexFibreGlobalLineConnectingLinear (hL : LocallyRankOne L) :
    complexFibreSmoothLineOneSubmodule C σ hSmooth L →ₗ[ℂ]
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤ :=
  (complexFibreLineConnectingSectionsLinear C σ hSmooth L hL ⊤).comp
    (complexFibreOpenLineOneTopEquiv C σ hSmooth L).symm.toLinearMap

/-- Forgetting scalar linearity recovers exactly the genuine additive
connecting map already used to compute H¹. -/
theorem complexFibreGlobalLineConnectingLinear_toAddMonoidHom (hL : LocallyRankOne L) :
    (complexFibreGlobalLineConnectingLinear C σ hSmooth L hL).toAddMonoidHom =
      complexFibreGlobalLineConnecting C σ hSmooth L hL := by
  ext ω
  rfl

/-- The actual linear connecting map is surjective by the proved smooth
degree-zero sheaf acyclicity. -/
theorem complexFibreGlobalLineConnectingLinear_surjective (hL : LocallyRankOne L) :
    Function.Surjective (complexFibreGlobalLineConnectingLinear C σ hSmooth L hL) :=
  complexFibreGlobalLineConnecting_surjective C σ hSmooth L hL

/-- The kernel as a complex subspace is precisely the range of the actual
global line-valued dbar map. -/
theorem complexFibreGlobalLineConnectingLinear_ker (hL : LocallyRankOne L) :
    LinearMap.ker (complexFibreGlobalLineConnectingLinear C σ hSmooth L hL) =
      LinearMap.range (complexFibreGlobalLineDbar C σ hSmooth L) := by
  ext ω
  change ω ∈ (complexFibreGlobalLineConnecting C σ hSmooth L hL).ker ↔
    ω ∈ (complexFibreGlobalLineDbar C σ hSmooth L).toAddMonoidHom.range
  rw [complexFibreGlobalLineConnecting_ker]

/-- The checked additive H¹ comparison sends the actual Dolbeault class of
a global one-form to its genuine extension-class connecting image. -/
theorem complexFibreLineDolbeaultH1EquivSheafH1_class (hL : LocallyRankOne L)
    (ω : complexFibreSmoothLineOneSubmodule C σ hSmooth L) :
    complexFibreLineDolbeaultH1EquivSheafH1 C σ hSmooth L hL
        (complexFibreLineDolbeaultH1Class C σ hSmooth L ω) =
      complexFibreGlobalLineConnecting C σ hSmooth L hL ω := by
  change complexFibreGlobalLineCokernelEquivSheafH1 C σ hSmooth L hL
      (complexFibreLineDolbeaultCokernelAddEquiv C σ hSmooth L
        ((complexFibreLineDolbeaultH1IsoCokernel C σ hSmooth L).toLinearEquiv
          ((complexFibreLineDolbeaultH1IsoCokernel C σ hSmooth L).toLinearEquiv.symm
            (Submodule.Quotient.mk ω)))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Genuine H¹ of the actual global Dolbeault complex identifies complex
linearly with derived H¹ of the intrinsic holomorphic line sheaf. The scalar
law follows from the actual connecting map on representatives, not by
transporting a scalar action across an equivalence. -/
def complexFibreLineDolbeaultH1LinearEquivSheafH1 (hL : LocallyRankOne L) :
    (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1 ≃ₗ[ℂ]
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤ where
  __ := complexFibreLineDolbeaultH1EquivSheafH1 C σ hSmooth L hL
  map_smul' a x := by
    obtain ⟨ω, rfl⟩ := complexFibreLineDolbeaultH1Class_surjective C σ hSmooth L x
    change complexFibreLineDolbeaultH1EquivSheafH1 C σ hSmooth L hL
        (a • complexFibreLineDolbeaultH1Class C σ hSmooth L ω) =
      a • complexFibreLineDolbeaultH1EquivSheafH1 C σ hSmooth L hL
        (complexFibreLineDolbeaultH1Class C σ hSmooth L ω)
    rw [← (complexFibreLineDolbeaultH1Class C σ hSmooth L).map_smul a ω,
      complexFibreLineDolbeaultH1EquivSheafH1_class,
      complexFibreLineDolbeaultH1EquivSheafH1_class]
    exact (complexFibreGlobalLineConnectingLinear C σ hSmooth L hL).map_smul a ω

/-- The full H¹ linear upgrade has exactly the checked additive comparison
as its underlying map. -/
theorem complexFibreLineDolbeaultH1LinearEquivSheafH1_toAddEquiv (hL : LocallyRankOne L) :
    (complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L hL).toAddEquiv =
      complexFibreLineDolbeaultH1EquivSheafH1 C σ hSmooth L hL := rfl

end ArithCoh.Archimedean
