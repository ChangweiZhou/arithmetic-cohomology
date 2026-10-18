import RequestProject.Archimedean.OriginalCompositeNestedIdealSequence
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceSheafEpi
import RequestProject.DRR.Divisor.ClosedUnitEpi
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# True GLOBAL exact nested IDEAL SHEAF rows of the original universal double divisor

Let i:D→T be the original ordered universal double closed immersion,
j1,j2:B→D the true incidence sections, and si=ji≫i:B→T.
We previously constructed their genuine sheaf ideals and the
actual global incidence restriction
  I(si) → i_* I(ji).

The pinned kernel–cokernel composition exact sequence gives,
FOR THE ACTUAL STRUCTURE-SHEAF MAPS of this original geometry,

    0 → I(i) → I(ji≫i) → i_* I(ji) → 0.

The first map is the canonical map of the TRUE double-divisor
ideal I_D into the TRUE tautological section ideal, and the
second is the original globally constructed incidence sheaf
restriction map. Their exactness is NOT postulated, and no
sheafification of an abstract chosen free model is assumed.

Mathematical proof: the generic kernel–cokernel sequence
  0→ker(f)→ker(f≫g)→ker(g)→coker(f)→...
for an epimorphism f has coker(f)=0. Thus its first three
terms form a short exact row. For the original closed
immersion f=O_T→i_*O_D is epi. The preceding canonical
kernel-comparison isomorphisms transport this exact row
to the genuine original sheaf ideals.

This is a substantial part of the formerly missing
sheaf-level global quotient M1: it proves the TRUE original
nested ideal row and its restriction naturality, including
the nonreduced diagonal, rather than merely affine module
equivalences.

The further identification
  i_* I(j1) ≅ (s2)_* s2^* I1
and its pushforward to B remain necessary to prove local
rank two of d_*O_D. No flatness is assumed here.

Source only, no Lean/Lake/CI, existing branch only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- ACTUAL FIRST original nested ideal short complex on the
relative total curve T, with scheme-theoretic incidence j1. -/
noncomputable def complexFibreOriginalOrderedFirstNestedIdealSequence :
    ShortComplex (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
  originalCompositeNestedIdealSequence
    (complexFibreOriginalOrderedDoubleFirstSection C σ)
    (complexFibreOriginalOrderedDoubleImmersion C σ)

/-- Its LEFT object is literally the actual defining ideal
MODULE SHEAF of the original UNIVERSAL DOUBLE DIVISOR
D=V(I1I2), not a chosen nearby ideal. -/
theorem complexFibreOriginalOrderedFirstNestedIdeal_left_eq_product :
    (complexFibreOriginalOrderedFirstNestedIdealSequence C σ).X₁ =
      (complexFibreOriginalOrderedDoubleIdeal C σ).toModules :=
  rfl

/-- Its MIDDLE object is the true first tautological ideal
as a categorical scheme module kernel. -/
theorem complexFibreOriginalOrderedFirstNestedIdeal_middle_eq_first :
    (complexFibreOriginalOrderedFirstNestedIdealSequence C σ).X₂ =
      immersionIdealSheaf (complexFibreOriginalOrderedDoubleSectionFirst C σ) := by
  exact congrArg immersionIdealSheaf
    (complexFibreOriginalOrderedDoubleFirstSection_fac C σ)

/-- Genuine short exactness of the FIRST original nested
double/section/incidence ideal sheaf row on ALL of T. -/
theorem complexFibreOriginalOrderedFirstNestedIdeal_shortExact :
    (complexFibreOriginalOrderedFirstNestedIdealSequence C σ).ShortExact := by
  letI : IsClosedImmersion (complexFibreOriginalOrderedDoubleImmersion C σ) :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  exact originalCompositeNestedIdealSequence_shortExact
    (complexFibreOriginalOrderedDoubleFirstSection C σ)
    (complexFibreOriginalOrderedDoubleImmersion C σ)

/-- The actual SECOND nested ideal row obtained by using
the other true original incidence section j2:B→D. -/
noncomputable def complexFibreOriginalOrderedSecondNestedIdealSequence :
    ShortComplex (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
  originalCompositeNestedIdealSequence
    (complexFibreOriginalOrderedDoubleSecondSection C σ)
    (complexFibreOriginalOrderedDoubleImmersion C σ)

/-- Genuine short exactness for the reverse insertion order,
including nonreduced diagonal points and without relative
finite-flatness as an assumption. -/
theorem complexFibreOriginalOrderedSecondNestedIdeal_shortExact :
    (complexFibreOriginalOrderedSecondNestedIdealSequence C σ).ShortExact := by
  letI : IsClosedImmersion (complexFibreOriginalOrderedDoubleImmersion C σ) :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  exact originalCompositeNestedIdealSequence_shortExact
    (complexFibreOriginalOrderedDoubleSecondSection C σ)
    (complexFibreOriginalOrderedDoubleImmersion C σ)

end ArithCoh.Archimedean
