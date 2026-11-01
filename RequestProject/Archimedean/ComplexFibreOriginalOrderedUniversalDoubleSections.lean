import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleDivisor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Ideal.Operations

/-!
# TRUE sections of the original universal ordered doubled-point scheme

The already constructed global ordered double point

  D2 := (ker(s1)*ker(s2)).subscheme ⊂ T = X_ℂ×_S B,
  B  := X_ℂ×_S X_ℂ

comes from the real tautological sections s1,s2 : B→T, both proved
closed immersions. The product ideal lies inside EACH of the two
individual section-kernel ideals on every genuine affine open.

Mathlib's independently proven CLOSED-IMMERSION LIFT therefore
constructs actual scheme morphisms

    j1,j2 : B → D2

whose composites with D2→T are EXACTLY s1 and s2. Composing
with D2→B proves both are genuine SECTIONS of the RELATIVE
doubled-point scheme over the ordered parameter base.

This is a real geometric universal incidence construction,
including the diagonal where the two scheme maps may coincide
even though D2 is nonreduced of length two.

No finite-flatness, descended Sym² family or determinant-line
isometry is inferred from the existence of two sections.
These remain mathematical gates. Source only; no compiler.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The original universal relative double ideal is a subideal
of its FIRST tautological section kernel, by actual ideal
multiplication on EVERY original affine open of T. -/
theorem complexFibreOriginalOrderedDoubleIdeal_le_first :
    complexFibreOriginalOrderedDoubleIdeal C σ ≤
      (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker := by
  intro U
  change
    ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.ideal U) *
      ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.ideal U) ≤
    (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.ideal U
  exact Ideal.mul_le_right

/-- Analogous genuine original ideal inclusion for the SECOND
tautological section, even on the diagonal. -/
theorem complexFibreOriginalOrderedDoubleIdeal_le_second :
    complexFibreOriginalOrderedDoubleIdeal C σ ≤
      (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker := by
  intro U
  change
    ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.ideal U) *
      ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.ideal U) ≤
    (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.ideal U
  exact Ideal.mul_le_left

/-- FIRST canonical geometric section of the actual relative
global double-point subscheme, factored through the real closed
immersion by Mathlib's proven section lift. -/
noncomputable def complexFibreOriginalOrderedDoubleFirstSection :
    complexFibreOriginalOrderedPairBase C σ ⟶
      complexFibreOriginalOrderedDoubleScheme C σ := by
  let j := complexFibreOriginalOrderedDoubleImmersion C σ
  let s := complexFibreOriginalOrderedDoubleSectionFirst C σ
  letI : IsClosedImmersion j :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  have h : j.ker ≤ s.ker := by
    change (complexFibreOriginalOrderedDoubleIdeal C σ).subschemeι.ker ≤ s.ker
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact complexFibreOriginalOrderedDoubleIdeal_le_first C σ
  exact IsClosedImmersion.lift j s h

/-- SECOND canonical geometric section of the same actual
relative doubled-point scheme. This retains the full ordered
point pair without replacing its scheme by a set union. -/
noncomputable def complexFibreOriginalOrderedDoubleSecondSection :
    complexFibreOriginalOrderedPairBase C σ ⟶
      complexFibreOriginalOrderedDoubleScheme C σ := by
  let j := complexFibreOriginalOrderedDoubleImmersion C σ
  let s := complexFibreOriginalOrderedDoubleSectionSecond C σ
  letI : IsClosedImmersion j :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  have h : j.ker ≤ s.ker := by
    change (complexFibreOriginalOrderedDoubleIdeal C σ).subschemeι.ker ≤ s.ker
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact complexFibreOriginalOrderedDoubleIdeal_le_second C σ
  exact IsClosedImmersion.lift j s h

/-- FIRST lift's composite into the ORIGINAL pulled-back curve
is literally the tautological first section. -/
theorem complexFibreOriginalOrderedDoubleFirstSection_fac :
    complexFibreOriginalOrderedDoubleFirstSection C σ ≫
      complexFibreOriginalOrderedDoubleImmersion C σ =
        complexFibreOriginalOrderedDoubleSectionFirst C σ := by
  letI : IsClosedImmersion (complexFibreOriginalOrderedDoubleImmersion C σ) :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  exact IsClosedImmersion.lift_fac
    (complexFibreOriginalOrderedDoubleImmersion C σ)
    (complexFibreOriginalOrderedDoubleSectionFirst C σ)
    (by
      change (complexFibreOriginalOrderedDoubleIdeal C σ).subschemeι.ker ≤
        (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact complexFibreOriginalOrderedDoubleIdeal_le_first C σ)

/-- SECOND lift's composite into the ORIGINAL pulled-back curve
is literally the other tautological section. -/
theorem complexFibreOriginalOrderedDoubleSecondSection_fac :
    complexFibreOriginalOrderedDoubleSecondSection C σ ≫
      complexFibreOriginalOrderedDoubleImmersion C σ =
        complexFibreOriginalOrderedDoubleSectionSecond C σ := by
  letI : IsClosedImmersion (complexFibreOriginalOrderedDoubleImmersion C σ) :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  exact IsClosedImmersion.lift_fac
    (complexFibreOriginalOrderedDoubleImmersion C σ)
    (complexFibreOriginalOrderedDoubleSectionSecond C σ)
    (by
      change (complexFibreOriginalOrderedDoubleIdeal C σ).subschemeι.ker ≤
        (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker
      rw [Scheme.IdealSheafData.ker_subschemeι]
      exact complexFibreOriginalOrderedDoubleIdeal_le_second C σ)

/-- The FIRST point of the universal ordered pair is a TRUE
section of the constructed relative doubled-point structure map. -/
theorem complexFibreOriginalOrderedDoubleFirstSection_isSection :
    complexFibreOriginalOrderedDoubleFirstSection C σ ≫
      complexFibreOriginalOrderedDoubleToParameters C σ =
        𝟙 (complexFibreOriginalOrderedPairBase C σ) := by
  rw [complexFibreOriginalOrderedDoubleToParameters,
    ← Category.assoc,
    complexFibreOriginalOrderedDoubleFirstSection_fac]
  exact complexFibreOriginalOrderedDoubleSectionFirst_isSection C σ

/-- The SECOND point is also a TRUE section over the same
original ordered parameter scheme. -/
theorem complexFibreOriginalOrderedDoubleSecondSection_isSection :
    complexFibreOriginalOrderedDoubleSecondSection C σ ≫
      complexFibreOriginalOrderedDoubleToParameters C σ =
        𝟙 (complexFibreOriginalOrderedPairBase C σ) := by
  rw [complexFibreOriginalOrderedDoubleToParameters,
    ← Category.assoc,
    complexFibreOriginalOrderedDoubleSecondSection_fac]
  exact complexFibreOriginalOrderedDoubleSectionSecond_isSection C σ

end ArithCoh.Archimedean
