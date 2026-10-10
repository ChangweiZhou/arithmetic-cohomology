module

public import RequestProject.Archimedean.GagaComparison
public import RequestProject.Archimedean.ComplexFibreAlgebraicAnalyticCohomologyScalars
public import RequestProject.Archimedean.ComplexFibreFiniteHolomorphicH0
public import RequestProject.Archimedean.ComplexFibreDolbeaultFiniteH1
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A geometric finite-rank criterion for the actual GAGA comparison

This module upgrades the repository's *actual* algebraic-to-holomorphic maps
to linear equivalences when the corresponding cohomological dimensions agree.
The maps are those induced by openwise evaluation of the algebraic line
sheaf; no comparison map is chosen artificially and no scalar action is
transported from the analytic target.

The analytic H⁰ and H¹ finite-dimensionality theorems, complex linearity,
and algebraic H⁰ injectivity are already proved in the project. The
rank equalities remain explicit geometric assumptions (the genuine
Riemann--Roch/GAGA input). For H¹ we *also* require injectivity:
an equality of dimensions by itself does not prove GAGA.

No complete Serre GAGA, Quillen metric or Mumford isometry is claimed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance gagaFiniteRankPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ### Degree zero: equality of *intrinsic* complex dimensions implies GAGA -/

/-- The actual GAGA map in degree zero is an isomorphism if algebraic and
holomorphic H⁰ have the same finite dimension. The analytic finiteness and
injectivity are previously proved, rather than assumed here. -/
noncomputable def gagaH0LinearEquivOfFinrank
    (hL : LocallyRankOne L)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (hrank :
      Module.finrank ℂ ((modAb (complexLine C σ L)).H' 0 ⊤) =
      Module.finrank ℂ ((complexFibreHolomorphicLineAdditiveSheaf
        C σ hSmooth L).H' 0 ⊤)) :
    (modAb (complexLine C σ L)).H' 0 ⊤ ≃ₗ[ℂ]
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 0 ⊤ := by
  letI := complexFibreHolomorphicLineSheafH0_finiteDimensional
    C σ hSmooth L P A H
  let f := complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap C σ L hSmooth 0
  have hi : Function.Injective f :=
    complexFibreGlobalAlgebraicAnalyticH0Map_injective C σ hSmooth L hL
  exact LinearEquiv.ofInjectiveOfFinrankEq f hi hrank

/-- The equivalence is the literal evaluation-derived comparison map;
its action is not determined by a chosen vector-space basis. -/
theorem gagaH0LinearEquivOfFinrank_apply
    (hL : LocallyRankOne L)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (hrank :
      Module.finrank ℂ ((modAb (complexLine C σ L)).H' 0 ⊤) =
      Module.finrank ℂ ((complexFibreHolomorphicLineAdditiveSheaf
        C σ hSmooth L).H' 0 ⊤))
    (x : (modAb (complexLine C σ L)).H' 0 ⊤) :
    gagaH0LinearEquivOfFinrank C σ hSmooth L hL P A H hrank x =
      m5GagaComparisonMap C σ hSmooth L x := by
  unfold gagaH0LinearEquivOfFinrank
  simp only [LinearEquiv.coe_ofInjectiveOfFinrankEq]
  rfl

/-- Consequently all holomorphic H⁰ classes are algebraic under the
explicit equality-of-dimensions condition. -/
theorem gagaH0_surjective_of_finrank
    (hL : LocallyRankOne L)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (hrank :
      Module.finrank ℂ ((modAb (complexLine C σ L)).H' 0 ⊤) =
      Module.finrank ℂ ((complexFibreHolomorphicLineAdditiveSheaf
        C σ hSmooth L).H' 0 ⊤)) :
    Function.Surjective (m5GagaComparisonMap C σ hSmooth L) := by
  intro y
  obtain ⟨x, hx⟩ :=
    (gagaH0LinearEquivOfFinrank C σ hSmooth L hL P A H hrank).surjective y
  exact ⟨x, (gagaH0LinearEquivOfFinrank_apply
    C σ hSmooth L hL P A H hrank x).symm.trans hx⟩

/-! ### Degree one: the injectivity obstruction is separate -/

/-- Given H¹ injectivity (not supplied by the H⁰ proof) and equality of
intrinsic algebraic/analytic H¹ dimensions, the actual H¹ map is an
isomorphism. Finiteness of holomorphic H¹ comes from the geometric weak
Dolbeault comparison already proved in the project. -/
noncomputable def gagaH1LinearEquivOfFinrank
    (hL : LocallyRankOne L)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (hinj : Function.Injective
      (complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 1))
    (hrank :
      Module.finrank ℂ ((modAb (complexLine C σ L)).H' 1 ⊤) =
      Module.finrank ℂ ((complexFibreHolomorphicLineAdditiveSheaf
        C σ hSmooth L).H' 1 ⊤)) :
    (modAb (complexLine C σ L)).H' 1 ⊤ ≃ₗ[ℂ]
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤ := by
  letI := complexFibreHolomorphicLineSheafH1_finiteDimensional
    C σ hSmooth L P A H hL
  let f := complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap C σ L hSmooth 1
  have hi : Function.Injective f := hinj
  exact LinearEquiv.ofInjectiveOfFinrankEq f hi hrank

/-- The H¹ equivalence also coincides with the original sheaf-cohomology map. -/
theorem gagaH1LinearEquivOfFinrank_apply
    (hL : LocallyRankOne L)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (hinj : Function.Injective
      (complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 1))
    (hrank :
      Module.finrank ℂ ((modAb (complexLine C σ L)).H' 1 ⊤) =
      Module.finrank ℂ ((complexFibreHolomorphicLineAdditiveSheaf
        C σ hSmooth L).H' 1 ⊤))
    (x : (modAb (complexLine C σ L)).H' 1 ⊤) :
    gagaH1LinearEquivOfFinrank C σ hSmooth L hL P A H hinj hrank x =
      complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 1 x := by
  unfold gagaH1LinearEquivOfFinrank
  simp only [LinearEquiv.coe_ofInjectiveOfFinrankEq]
  rfl

/-- Upgrade the pre-existing GAGA data structure from two numerical
equalities and the independent H¹ injectivity hypothesis. The H⁰
surjectivity and H¹ surjectivity are now derived theorems, not structure
fields supplied by the caller. -/
noncomputable def gagaComparisonDataOfFinranks
    (hL : LocallyRankOne L)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (h0rank :
      Module.finrank ℂ ((modAb (complexLine C σ L)).H' 0 ⊤) =
      Module.finrank ℂ ((complexFibreHolomorphicLineAdditiveSheaf
        C σ hSmooth L).H' 0 ⊤))
    (h1inj : Function.Injective
      (complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 1))
    (h1rank :
      Module.finrank ℂ ((modAb (complexLine C σ L)).H' 1 ⊤) =
      Module.finrank ℂ ((complexFibreHolomorphicLineAdditiveSheaf
        C σ hSmooth L).H' 1 ⊤)) :
    GagaComparisonData C σ hSmooth L where
  hL := hL
  surjH0 := gagaH0_surjective_of_finrank C σ hSmooth L hL P A H h0rank
  injH1 := h1inj
  surjH1 := by
    intro y
    obtain ⟨x, hx⟩ :=
      (gagaH1LinearEquivOfFinrank C σ hSmooth L hL P A H h1inj h1rank).surjective y
    exact ⟨x, (gagaH1LinearEquivOfFinrank_apply
      C σ hSmooth L hL P A H h1inj h1rank x).symm.trans hx⟩

end ArithCoh.Archimedean
