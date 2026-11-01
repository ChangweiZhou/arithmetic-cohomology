import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalFiniteFlatDegreeTwo
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleSwapCartesian
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricFinite
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricSwap

/-!
# Faltings Theorem 1: TRUE original ordered double incidence over Q_glued

The original ordered universal relative double divisor D₂ is an actual
closed subscheme of the original curve over B=X_C×_ℂ X_C, defined by the
product of the TWO tautological section ideals, including the collision
diagonal. Its finite-flat rank-two structure over B is already
constructed at source under original smoothness.

To descend this ACTUAL family to the symmetric quotient Q_glued, first
one must construct a scheme morphism D₂→Q, and show it is invariant under
the genuine scheme involution τ_D, compatible with q:B→Q. This is
stronger than the statement that unordered complex POINT SETS agree:
the map and its equalities are equalities of SCHEME MORPHISMS.

We produce that ORIGINAL finite map as the actual composite d≫q,
derive invariance from the genuine cartesian transposition square
on D and the already built global q swap invariance, and prove the
scheme map is FINITE under the precise original hSmooth. Both actual
canonical incidence sections project to q, hence to the SAME quotient
parameter even when the two original points collide.

This is a necessary predecessor, NOT the genuine descended
degree-two divisor over X_C×Q: its quotient by τ_D, the map to
X_C×Q, invariant ideal sheaf and finite-flat degree-two descent
are still unsolved. No synthetic quadratic model or new descent
existence axiom is used.

Source-level U; no Lean/Lake/CI/kernel verification.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual ORIGINAL universal length-two subscheme, whose
parametrization is the original ordered B, has a genuine scheme map
to the already constructed (glued, original invariant) quotient Q. -/
noncomputable def complexFibreOriginalOrderedDoubleToSymmetric :
    complexFibreOriginalOrderedDoubleScheme C σ ⟶
      complexFibreOriginalSymmetricGluedScheme C σ :=
  complexFibreOriginalOrderedDoubleToParameters C σ ≫
    complexFibreOriginalGlobalSymmetricQuotient C σ

/-- ORIGINAL scheme equality: the finite incidence map D₂→Q is
invariant under the actual total-space transposition τ_D.
No appeal to complex closed-point density or sheaf-level descent. -/
theorem complexFibreOriginalOrderedDoubleToSymmetric_swap :
    complexFibreOriginalOrderedDoubleSchemeSwap C σ ≫
      complexFibreOriginalOrderedDoubleToSymmetric C σ =
    complexFibreOriginalOrderedDoubleToSymmetric C σ := by
  let d := complexFibreOriginalOrderedDoubleToParameters C σ
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let τD := complexFibreOriginalOrderedDoubleSchemeSwap C σ
  let τB := complexFibreOriginalOrderedPairSwap C σ
  change τD ≫ (d ≫ q) = d ≫ q
  calc
    τD ≫ (d ≫ q) = (τD ≫ d) ≫ q := by rw [Category.assoc]
    _ = (d ≫ τB) ≫ q := by
      rw [complexFibreOriginalOrderedDoubleSchemeSwap_base C σ]
    _ = d ≫ (τB ≫ q) := by rw [Category.assoc]
    _ = d ≫ q := by
      rw [complexFibreOriginalGlobalSymmetricQuotient_swap_invariant C σ]

/-- With the original generic-curve smoothness, the SAME ACTUAL
scheme map D₂→Q is finite: the first factor is the original
finite (indeed finite-flat) universal double D₂→B and the
second is the genuinely constructed finite q:B→Q. -/
theorem complexFibreOriginalOrderedDoubleToSymmetric_isFinite
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    IsFinite (complexFibreOriginalOrderedDoubleToSymmetric C σ) := by
  let d := complexFibreOriginalOrderedDoubleToParameters C σ
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  letI : IsFinite d := complexFibreOriginalOrderedDoubleToParameters_isFinite C σ
  letI : IsFinite q :=
    complexFibreOriginalGlobalSymmetricQuotient_isFinite C σ hSmooth
  change IsFinite (d ≫ q)
  infer_instance

/-- Original tautological first point, regarded as a section of
the ordered universal double, maps to the SAME global symmetric
parameter as its original ordered pair. -/
theorem complexFibreOriginalOrderedDoubleFirst_toSymmetric :
    complexFibreOriginalOrderedDoubleFirstSection C σ ≫
      complexFibreOriginalOrderedDoubleToSymmetric C σ =
    complexFibreOriginalGlobalSymmetricQuotient C σ := by
  change complexFibreOriginalOrderedDoubleFirstSection C σ ≫
      (complexFibreOriginalOrderedDoubleToParameters C σ ≫
        complexFibreOriginalGlobalSymmetricQuotient C σ) =
      complexFibreOriginalGlobalSymmetricQuotient C σ
  rw [← Category.assoc,
    complexFibreOriginalOrderedDoubleFirstSection_isSection, Category.id_comp]

/-- The original SECOND incidence section has exactly the same
true symmetric parameter q, including the nonreduced diagonal. -/
theorem complexFibreOriginalOrderedDoubleSecond_toSymmetric :
    complexFibreOriginalOrderedDoubleSecondSection C σ ≫
      complexFibreOriginalOrderedDoubleToSymmetric C σ =
    complexFibreOriginalGlobalSymmetricQuotient C σ := by
  change complexFibreOriginalOrderedDoubleSecondSection C σ ≫
      (complexFibreOriginalOrderedDoubleToParameters C σ ≫
        complexFibreOriginalGlobalSymmetricQuotient C σ) =
      complexFibreOriginalGlobalSymmetricQuotient C σ
  rw [← Category.assoc,
    complexFibreOriginalOrderedDoubleSecondSection_isSection, Category.id_comp]

end ArithCoh.Archimedean
