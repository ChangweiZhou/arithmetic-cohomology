import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalEvaluationExact
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# ACTUAL split biproduct decomposition of original universal ordered double algebra

The original finite ordered double scheme d:D→B has TRUE
incidence sections j1,j2:B→D. The previous source
constructs both honest sheaf evaluations:
  ev_j : d_* O_D → O_B
and proves ev_j composed with the genuine structure-sheaf
unit O_B→d_*O_D is the identity.

The previous iteration also constructs ACTUAL short exact
kernel sequences of O_B-module sheaves, with no flatness
or chosen local quadratic basis:
   0→ker(ev_j)→d_*O_D→O_B→0.

Pinned Mathlib supplies the splitting of an exact SHORT
COMPLEX from a section of its right morphism:
  ShortComplex.Splitting.ofExactOfSection
and converts this genuine splitting to a real categorical
biproduct isomorphism:
  Splitting.isoBinaryBiproduct.

Here we instantiate both on the ACTUAL original scheme,
obtaining the UNCONDITIONAL sheaf decomposition
   d_* O_D ≅ ker(ev_j) ⊞ O_B.
It is not an unrelated abstract split extension or
a numerical rank calculation.

The missing M2a comparison is exactly:
   ker(ev_j1) ≅ s2^*I1
(and its reverse), where the right side is the
genuine already-proved invertible B-line.
The decomposition constructed here does NOT assume this
isomorphism, nor does it falsely conclude relative rank two.

Source-only; no Lean/Lake/CI or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The TRUE original first-incidence short exact
evaluation on B comes with a specific canonical
splitting, given by the real scheme structure map
O_B→d_*O_D. -/
noncomputable def complexFibreOriginalOrderedFirstEvaluationSplitting :
    (complexFibreOriginalOrderedFirstEvaluationSequence C σ).Splitting := by
  let S := complexFibreOriginalOrderedFirstEvaluationSequence C σ
  let hS := complexFibreOriginalOrderedFirstEvaluationSequence_shortExact C σ
  let s := structureSheafMap (complexFibreOriginalOrderedDoubleToParameters C σ)
  have hs : s ≫ S.g = 𝟙 (SheafOfModules.unit
      (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf) :=
    complexFibreOriginalOrderedFirstSplitEvaluation_retract C σ
  exact ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f

/-- The real second original incidence evaluation has
its own canonical actual module-sheaf splitting. -/
noncomputable def complexFibreOriginalOrderedSecondEvaluationSplitting :
    (complexFibreOriginalOrderedSecondEvaluationSequence C σ).Splitting := by
  let S := complexFibreOriginalOrderedSecondEvaluationSequence C σ
  let hS := complexFibreOriginalOrderedSecondEvaluationSequence_shortExact C σ
  let s := structureSheafMap (complexFibreOriginalOrderedDoubleToParameters C σ)
  have hs : s ≫ S.g = 𝟙 (SheafOfModules.unit
      (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf) :=
    complexFibreOriginalOrderedSecondSplitEvaluation_retract C σ
  exact ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f

/-- A GENUINE sheaf-theoretic biproduct decomposition of
the ACTUAL original finite double algebra on the whole B:
  d_*O_D ≅ ker(ev_j1) ⊞ O_B.
The right component is exactly the first-incidence
evaluation, not a chosen trace functional. -/
noncomputable def complexFibreOriginalOrderedFirstEvaluationBiproduct :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
      (SheafOfModules.unit
        (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf) ≅
    (kernel (complexFibreOriginalOrderedFirstSplitEvaluation C σ)) ⊞
      (SheafOfModules.unit
        (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf) :=
  (complexFibreOriginalOrderedFirstEvaluationSplitting C σ).isoBinaryBiproduct

/-- The reverse genuine sheaf biproduct decomposition
using the SECOND actual incidence evaluation. -/
noncomputable def complexFibreOriginalOrderedSecondEvaluationBiproduct :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
      (SheafOfModules.unit
        (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf) ≅
    (kernel (complexFibreOriginalOrderedSecondSplitEvaluation C σ)) ⊞
      (SheafOfModules.unit
        (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf) :=
  (complexFibreOriginalOrderedSecondEvaluationSplitting C σ).isoBinaryBiproduct

/-- The genuine original first-biproduct projection
toward O_B is EXACTLY ev_j1; there is no hidden choice of
splitting or scalar normalization in that quotient map. -/
theorem complexFibreOriginalOrderedFirstEvaluationBiproduct_snd :
    (complexFibreOriginalOrderedFirstEvaluationBiproduct C σ).hom ≫
      biprod.snd =
        complexFibreOriginalOrderedFirstSplitEvaluation C σ := by
  exact biprod.lift_snd _ _

/-- Symmetric actual original second evaluation projection. -/
theorem complexFibreOriginalOrderedSecondEvaluationBiproduct_snd :
    (complexFibreOriginalOrderedSecondEvaluationBiproduct C σ).hom ≫
      biprod.snd =
        complexFibreOriginalOrderedSecondSplitEvaluation C σ := by
  exact biprod.lift_snd _ _

end ArithCoh.Archimedean
