import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalProductKernelClosed
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalNestedIdealExact
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIteratedInsertion
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Original universal incidence quotient from uniqueness of ACTUAL short exact cokernels

Two genuine short exact O_T-module sheaf sequences are
already constructed in the Faltings branch:

S: 0→ID.toModules→immersionIdealSheaf(s1)→i_*I(j1)→0,
T: 0→K12→I1.toModules→s2_*s2^*I1.toModules→0.

The previous source gives an UNCONDITIONAL original smooth
geometric isomorphism ID.toModules≅K12, and the canonical
closed-immersion image map identifies the two ACTUAL
middle ideal-sheaf carriers.

What is still missing is equality of the two ACTUAL
inclusion morphisms into that same middle object,
not another rank calculation or a synthetic quotient.

For any two short exact complexes in an abelian
category, pinned Mathlib identifies their right
objects as COKERNELS of their first morphisms.
If their left and middle objects are isomorphic and
the first arrow square COMMUTES, the categorical
cokernel mapIsoOfIsColimit canonically supplies an
isomorphism of their right objects.

We prove this generic fact with the TRUE cokernel
cofork colimit constructors, then specialize it to
the two existing ORIGINAL universal insertion rows,
including both orders.

The final original geometric source theorems here
require exactly one named map-inclusion equality,
which remains OPEN and is not an axiom. The
cartier overlap/cocycle condition is fully discharged
in the preceding source and is not required here.

Source only. No Lean/Lake/CI, existing branch only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- Any two genuine SHORT EXACT rows with identified
left and middle objects AND COMMUTING ORIGINAL FIRST
MORPHISMS have canonically isomorphic quotient objects.

This uses the pinned universal property of the
actual cokernel, not an arbitrary isomorphism of
abstract cohomology or Picard classes. -/
noncomputable def shortExactQuotientIsoOfInclusion
    {A : Type*} [Category A] [Abelian A]
    (S T : ShortComplex A)
    (hS : S.ShortExact) (hT : T.ShortExact)
    (eLeft : S.X₁ ≅ T.X₁)
    (eMid : S.X₂ ≅ T.X₂)
    (h : eLeft.hom ≫ T.f = S.f ≫ eMid.hom) :
    S.X₃ ≅ T.X₃ :=
  CokernelCofork.mapIsoOfIsColimit
    hS.gIsCokernel hT.gIsCokernel
    (Arrow.isoMk eLeft eMid (by simpa using h.symm))

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ACTUAL supported original first incidence ideal
quotient is the second-section restriction of the
original first ideal, conditional ONLY on equality of
the two genuine kernel inclusions (not on any
cocycle or arbitrary quadratic basis).
This is the exact M2a source frontier. -/
noncomputable def originalUniversalFirstSupportedQuotientIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hCoherence : OriginalUniversalFirstKernelInclusionEquality C σ hSmooth) :
    (complexFibreOriginalOrderedFirstNestedIdealSequence C σ).X₃ ≅
      (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).X₃ := by
  let S := complexFibreOriginalOrderedFirstNestedIdealSequence C σ
  let T := complexFibreOriginalOrderedFirstThenSecondInsertion C σ
  let eLeft := originalUniversalFirstThenSecond_productKernelIso_proved
    C σ hSmooth
  let eMid : S.X₂ ≅ T.X₂ := by
    change immersionIdealSheaf
      (complexFibreOriginalOrderedDoubleFirstSection C σ ≫
        complexFibreOriginalOrderedDoubleImmersion C σ) ≅
      (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules
    rw [complexFibreOriginalOrderedDoubleFirstSection_fac]
    exact complexFibreOriginalOrderedFirstIdeal_moduleIso C σ
  have h : eLeft.hom ≫ T.f = S.f ≫ eMid.hom := by
    exact hCoherence.symm
  exact shortExactQuotientIsoOfInclusion S T
    (complexFibreOriginalOrderedFirstNestedIdeal_shortExact C σ)
    (complexFibreOriginalOrderedFirstThenSecondInsertion_shortExact C σ hSmooth)
    eLeft eMid h

/-- The genuine reverse-order original double supported
quotient comparison; again the ONLY undischarged input
is the corresponding true inclusion map equality. -/
noncomputable def originalUniversalSecondSupportedQuotientIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hCoherence : OriginalUniversalSecondKernelInclusionEquality C σ hSmooth) :
    (complexFibreOriginalOrderedSecondNestedIdealSequence C σ).X₃ ≅
      (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).X₃ := by
  let S := complexFibreOriginalOrderedSecondNestedIdealSequence C σ
  let T := complexFibreOriginalOrderedSecondThenFirstInsertion C σ
  let eLeft := originalUniversalSecondThenFirst_productKernelIso_proved
    C σ hSmooth
  let eMid : S.X₂ ≅ T.X₂ := by
    change immersionIdealSheaf
      (complexFibreOriginalOrderedDoubleSecondSection C σ ≫
        complexFibreOriginalOrderedDoubleImmersion C σ) ≅
      (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules
    rw [complexFibreOriginalOrderedDoubleSecondSection_fac]
    exact complexFibreOriginalOrderedSecondIdeal_moduleIso C σ
  have h : eLeft.hom ≫ T.f = S.f ≫ eMid.hom := by
    exact hCoherence.symm
  exact shortExactQuotientIsoOfInclusion S T
    (complexFibreOriginalOrderedSecondNestedIdeal_shortExact C σ)
    (complexFibreOriginalOrderedSecondThenFirstInsertion_shortExact C σ hSmooth)
    eLeft eMid h

end ArithCoh.Archimedean
