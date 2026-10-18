import RequestProject.Archimedean.OrderedFamily.OrderedEvaluation
import RequestProject.Archimedean.ComplexFibreAlgebraicLineSections
import RequestProject.Archimedean.OrderedFamily.DescendedAlgebraicH0Finite

/-!
# The original complex scalar carrier of ordered global sections

The global-section functor used by the original ordered evaluation and the
algebraic-section realization have the same literal top-section carrier. Their
scalar structures agree after the two identity restrictions at the top open
are simplified. The comparison below is therefore the identity on sections,
including after restriction to every open. No basis, finiteness, smoothness,
cohomology comparison, or supplied carrier equivalence is used.

Focused compiler and ordinary-import audit status is recorded separately.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves

namespace ArithCoh.Archimedean.OrderedFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The scalar action supplied by `moduleSpecΓFunctor` is precisely the
geometric scalar action on the same literal top sections. -/
theorem orderedH0_smul_as_topSection (E : (complexFibre C σ).Modules)
    (a : ℂ) (s : orderedH0 C σ E) :
    (show Γ(E, ⊤) from (a • s : orderedH0 C σ E)) =
      (affineSectionScalarMap (complexFibreMap C σ) ⊤) a •
        (show Γ(E, ⊤) from s) := by
  change (complexFibreMap C σ).appTop
      ((Spec (CommRingCat.of ℂ)).presheaf.map
        ((initialOpOfTerminal isTerminalTop).to (op ⊤))
        ((StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom a)) •
      (show Γ(E, ⊤) from s) = _
  rw [IsInitial.to_self, CategoryTheory.Functor.map_id]
  change (complexFibreMap C σ).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv a) •
      (show Γ(E, ⊤) from s) = _
  simp [affineSectionScalarMap, Scheme.Hom.appLE]

/-- Canonical complex-linear carrier comparison. Both directions send an
actual top section to that very same section. -/
def orderedH0AlgebraicLineSectionEquiv (L : C.X.Modules) :
    orderedH0 C σ (complexLine C σ L) ≃ₗ[ℂ]
      ComplexFibreAlgebraicLineSection C σ L where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a s := by
    change (show Γ(complexLine C σ L, ⊤) from
        (a • s : orderedH0 C σ (complexLine C σ L))) =
      (affineSectionScalarMap (complexFibreMap C σ) ⊤) a •
        (show Γ(complexLine C σ L, ⊤) from s)
    exact orderedH0_smul_as_topSection C σ (complexLine C σ L) a s

/-- The comparison is literally identity on the original top sections. -/
@[simp] theorem orderedH0AlgebraicLineSectionEquiv_apply (L : C.X.Modules)
    (s : orderedH0 C σ (complexLine C σ L)) :
    (show Γ(complexLine C σ L, ⊤) from
      orderedH0AlgebraicLineSectionEquiv C σ L s) =
      (show Γ(complexLine C σ L, ⊤) from s) := rfl

/-- The inverse also preserves the literal section. -/
@[simp] theorem orderedH0AlgebraicLineSectionEquiv_symm_apply (L : C.X.Modules)
    (s : ComplexFibreAlgebraicLineSection C σ L) :
    (show Γ(complexLine C σ L, ⊤) from
      (orderedH0AlgebraicLineSectionEquiv C σ L).symm s) =
      (show Γ(complexLine C σ L, ⊤) from s) := rfl

/-- In particular, every actual top-to-open restriction is unchanged. -/
theorem orderedH0AlgebraicLineSectionEquiv_restrict (L : C.X.Modules)
    (U : (complexFibre C σ).Opens)
    (s : orderedH0 C σ (complexLine C σ L)) :
    (complexLine C σ L).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (orderedH0AlgebraicLineSectionEquiv C σ L s) =
      (complexLine C σ L).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (show Γ(complexLine C σ L, ⊤) from s) := rfl

/-- The actual global-section module used by ordered evaluation is finite
dimensional for the descended line. All analytic auxiliary data were already
constructed in `descendedAlgebraicH0_finite`; no such data is a hypothesis. -/
theorem orderedH0_complexLine_finite
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (L : C.X.Modules) (hL : ArithCoh.RelativeCanonical.LocallyRankOne L) :
    FiniteDimensional ℂ (orderedH0 C σ (complexLine C σ L)) := by
  letI := descendedAlgebraicH0_finite C σ hSmooth L hL
  exact FiniteDimensional.of_injective
    (orderedH0AlgebraicLineSectionEquiv C σ L).toLinearMap
    (orderedH0AlgebraicLineSectionEquiv C σ L).injective

end ArithCoh.Archimedean.OrderedFamily
