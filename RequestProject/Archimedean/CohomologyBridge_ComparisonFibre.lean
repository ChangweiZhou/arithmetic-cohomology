module

public import RequestProject.Archimedean.GagaComparison

/-!
# Gap-2 bridge, part 1: the unified comparison fibre

Assembles the algebraic→analytic comparison chain into one named object per
complex fibre. Inputs: the algebraic-to-analytic maps
(`ComplexFibreAlgebraicAnalyticCohomology`), the Dolbeault–sheaf linear
comparison (`ComplexFibreLineDolbeaultSheafLinearComparison`), and the GAGA
bijectivity package (`GagaComparison`).

PROVED here:
- `masterH0AddEquiv`, `masterH1AddEquiv`: the single comparison isomorphisms
  algebraic H^i → Dolbeault H^i (i = 0, 1) for a comparison fibre.
- `masterH0_realizes`, `masterH1_realizes`: the triangle commutes — the
  master isos realize exactly the algebraic-to-Dolbeault maps, i.e. no
  hidden identifications are smuggled in.

NAMED (from `GagaComparisonData`, never `sorry`): GAGA surjectivity (H⁰) and
H¹ injectivity/surjectivity — the Dolbeault–Grothendieck lemma and elliptic
regularity live there.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance comparisonFibrePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- A comparison fibre: the complex fibre data plus the named GAGA
bijectivity package. The analytic content is isolated in
`GagaComparisonData`; everything else is proved. -/
structure CohomologyComparisonData extends GagaComparisonData C σ hSmooth L

/-- The master H⁰ comparison isomorphism: algebraic H⁰ ≃+ Dolbeault H⁰. -/
noncomputable def masterH0AddEquiv (D : CohomologyComparisonData C σ hSmooth L) :
    (modAb (complexLine C σ L)).H' 0 ⊤ ≃+
      (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0 :=
  gagaDolbeaultH0AddEquiv C σ hSmooth L D.toGagaComparisonData

/-- The master H¹ comparison isomorphism: algebraic H¹ ≃+ Dolbeault H¹. -/
noncomputable def masterH1AddEquiv (D : CohomologyComparisonData C σ hSmooth L) :
    (modAb (complexLine C σ L)).H' 1 ⊤ ≃+
      (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1 :=
  gagaDolbeaultH1AddEquiv C σ hSmooth L D.toGagaComparisonData

/-- The master H⁰ iso realizes exactly the algebraic-to-Dolbeault map. -/
theorem masterH0_realizes (D : CohomologyComparisonData C σ hSmooth L)
    (x : (modAb (complexLine C σ L)).H' 0 ⊤) :
    masterH0AddEquiv C σ hSmooth L D x =
      complexFibreAlgebraicToDolbeaultH0 C σ hSmooth L x := rfl

/-- The master H¹ iso realizes exactly the algebraic-to-Dolbeault map. -/
theorem masterH1_realizes (D : CohomologyComparisonData C σ hSmooth L)
    (x : (modAb (complexLine C σ L)).H' 1 ⊤) :
    masterH1AddEquiv C σ hSmooth L D x =
      complexFibreAlgebraicToDolbeaultH1 C σ hSmooth L D.toGagaComparisonData.hL x := rfl

end ArithCoh.Archimedean
