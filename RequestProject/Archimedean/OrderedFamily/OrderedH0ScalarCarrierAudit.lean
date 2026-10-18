import RequestProject.Archimedean.OrderedFamily.OrderedH0ScalarCarrier

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.OrderedFamily

#check @orderedH0_smul_as_topSection
#check @orderedH0AlgebraicLineSectionEquiv
#check @orderedH0AlgebraicLineSectionEquiv_apply
#check @orderedH0AlgebraicLineSectionEquiv_symm_apply
#check @orderedH0AlgebraicLineSectionEquiv_restrict
#check @orderedH0_complexLine_finite

#print axioms orderedH0_smul_as_topSection
#print axioms orderedH0AlgebraicLineSectionEquiv
#print axioms orderedH0AlgebraicLineSectionEquiv_restrict
#print axioms orderedH0_complexLine_finite
#print orderedH0AlgebraicLineSectionEquiv

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (L : C.X.Modules)

example (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hL : LocallyRankOne L) :
    FiniteDimensional ℂ (orderedH0 C σ (complexLine C σ L)) :=
  orderedH0_complexLine_finite C σ hSmooth L hL

example (s : orderedH0 C σ (complexLine C σ L)) :
    (show Γ(complexLine C σ L, ⊤) from
      orderedH0AlgebraicLineSectionEquiv C σ L s) =
      (show Γ(complexLine C σ L, ⊤) from s) := rfl

example (s : ComplexFibreAlgebraicLineSection C σ L) :
    (show Γ(complexLine C σ L, ⊤) from
      (orderedH0AlgebraicLineSectionEquiv C σ L).symm s) =
      (show Γ(complexLine C σ L, ⊤) from s) := rfl

example (a : ℂ) (s : orderedH0 C σ (complexLine C σ L)) :
    (show Γ(complexLine C σ L, ⊤) from
      (a • s : orderedH0 C σ (complexLine C σ L))) =
      (affineSectionScalarMap (complexFibreMap C σ) ⊤) a •
        (show Γ(complexLine C σ L, ⊤) from s) :=
  orderedH0_smul_as_topSection C σ (complexLine C σ L) a s

example (U : (complexFibre C σ).Opens)
    (s : orderedH0 C σ (complexLine C σ L)) :
    (complexLine C σ L).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (orderedH0AlgebraicLineSectionEquiv C σ L s) =
      (complexLine C σ L).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (show Γ(complexLine C σ L, ⊤) from s) := rfl
