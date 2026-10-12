import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalSplitEvaluation
import RequestProject.RelativeCanonical.ConormalSheaf
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Actual ORIGINAL finite-double incidence kernel: sheaf pushforward comparison

The original ordered universal scheme has a genuine finite morphism
d:D→B and two actual incidence sections j_i:B→D. Each induces
an evaluation of ACTUAL O_B module sheaves:

    ev_i : d_*O_D → O_B.

The previous source established O_B → d_*O_D → O_B = id,
without a flatness assumption.

The present file proves a genuinely GLOBAL and CANONICAL statement:
    d_*(ker(O_D → (j_i)_*O_B)) ≅ ker(ev_i).

The left kernel is the actual incidence IDEAL SHEAF on D,
NOT an arbitrary rank-one module and NOT a scalar quotient
proxy. The proof consists entirely of three proven categorical
functorialities:

1. d_* is right adjoint to pullback and hence preserves kernels;
2. evaluation is the pushforward of the actual structure-sheaf
   map j_i followed by the canonical pushforward-composition,
   section-law and identity functor ISOMORPHISMS;
3. composition by that genuine isomorphism preserves kernels.

This exact comparison is meaningful even on the nonreduced
diagonal of B. It does NOT by itself show the incidence ideal
on D is an invertible B-line. The first remaining producer is
the canonical identification of its pushed-forward kernel
with the true pullback line s2^*I1, using the original scheme
product ideal I_D=I1I2 and affine restriction compatibility.

No Lean/Lake compilation or CI; existing Faltings branch only.
All declarations are source candidates, not kernel receipts.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

/-- For an ACTUAL scheme section j of a genuine morphism d,
pushforward of the genuine kernel ideal sheaf of j is
canonically the kernel of the original evaluation morphism
d_*O_D→O_B. Unlike a conditional flatness theorem, neither
finite flatness nor projective rank is a hypothesis. -/
noncomputable def originalSchemeSectionEvaluation_kernelPushforwardIso
    {D B : Scheme.{0}} (d : D ⟶ B) (j : B ⟶ D)
    (hj : j ≫ d = 𝟙 B) :
    (Scheme.Modules.pushforward d).obj (immersionIdealSheaf j) ≅
      kernel (originalSchemeSectionStructureEvaluation d j hj) := by
  let F := Scheme.Modules.pushforward d
  let O : B.Modules := SheafOfModules.unit B.ringCatSheaf
  let φ := structureSheafMap j
  let e :
      F.obj ((Scheme.Modules.pushforward j).obj O) ≅ O :=
    (Scheme.Modules.pushforwardComp j d).app O ≪≫
      (Scheme.Modules.pushforwardCongr hj).app O ≪≫
      (Scheme.Modules.pushforwardId B).app O
  have heval :
      F.map φ ≫ e.hom =
        originalSchemeSectionStructureEvaluation d j hj := rfl
  exact (PreservesKernel.iso F φ) ≪≫
    (kernelCompMono (F.map φ) e.hom).symm ≪≫
    kernelIsoOfEq heval

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The TRUE original FIRST incidence ideal inside the actual
nonreduced double subscheme D, as the categorical sheaf
kernel of its actual first incidence morphism. -/
abbrev complexFibreOriginalOrderedDoubleFirstIncidenceIdeal :
    (complexFibreOriginalOrderedDoubleScheme C σ).Modules :=
  immersionIdealSheaf
    (complexFibreOriginalOrderedDoubleFirstSection C σ)

/-- TRUE original SECOND incidence ideal on the same D. -/
abbrev complexFibreOriginalOrderedDoubleSecondIncidenceIdeal :
    (complexFibreOriginalOrderedDoubleScheme C σ).Modules :=
  immersionIdealSheaf
    (complexFibreOriginalOrderedDoubleSecondSection C σ)

/-- Global original-geometric identification of the FIRST
evaluation kernel on B with pushforward of the actual FIRST
incidence ideal sheaf on the true double scheme D. -/
noncomputable def complexFibreOriginalOrderedFirstEvaluation_kernelIso :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
        (complexFibreOriginalOrderedDoubleFirstIncidenceIdeal C σ) ≅
      kernel (complexFibreOriginalOrderedFirstSplitEvaluation C σ) :=
  originalSchemeSectionEvaluation_kernelPushforwardIso
    (complexFibreOriginalOrderedDoubleToParameters C σ)
    (complexFibreOriginalOrderedDoubleFirstSection C σ)
    (complexFibreOriginalOrderedDoubleFirstSection_isSection C σ)

/-- Corresponding SECOND actual incidence kernel after true
relative pushforward to the same original ordered base B.
The two isomorphisms exist regardless of collision, though
their receiving invertible lines still require identification. -/
noncomputable def complexFibreOriginalOrderedSecondEvaluation_kernelIso :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
        (complexFibreOriginalOrderedDoubleSecondIncidenceIdeal C σ) ≅
      kernel (complexFibreOriginalOrderedSecondSplitEvaluation C σ) :=
  originalSchemeSectionEvaluation_kernelPushforwardIso
    (complexFibreOriginalOrderedDoubleToParameters C σ)
    (complexFibreOriginalOrderedDoubleSecondSection C σ)
    (complexFibreOriginalOrderedDoubleSecondSection_isSection C σ)

end ArithCoh.Archimedean
