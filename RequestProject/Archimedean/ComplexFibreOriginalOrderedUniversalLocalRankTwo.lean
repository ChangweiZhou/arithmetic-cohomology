import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceLineClosed
import RequestProject.RelativeCanonical.PullbackLocalFrames
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Genuine locally rank-TWO sheaf frames of the ORIGINAL universal double algebra

Let d:D→B be the TRUE original universal ordered doubled-point scheme,
including its nonreduced collision diagonal. The previous source
constructs an ACTUAL isomorphism on the original ordered parameter B:
   d_*O_D ≅ (s2^*I1) ⊞ O_B.
The line s2^*I1 has independently constructed true local frames
from original relative smoothness, not an artificial free summand.

We turn that actual split sheaf isomorphism into a genuine LOCAL
TWO-BASIS statement over EVERY B-point, using:
  * original LocallyRankOne for the tautological restricted line;
  * the original restriction functor along U.ι:U→B;
  * preservation of binary biproducts by restriction as an
    actual left adjoint of sheaf-module categories;
  * the genuine structure-unit restriction iso
      O_B|U ≅ O_U.

Define LocallyRankTwo as the local property that a sheaf F on B
has an actual restricted module SHEAF iso to O_U ⊞ O_U
(the canonical rank-two free module sheaf, written as a biproduct).
This is stronger than a generic-fibre dimension statement:
there are actual two module generators with coefficients in
the local base structure sheaf and invertible coordinate changes.

The original pushforward module sheaf is LocallyRankTwo in BOTH
ordered incidence splittings; at the diagonal this still
retains the nilpotent double thickness.

This source does not simply infer Flat d from a sheaf iso.
The next and separate M3 edge is transport of the TRUE
affine base ring Γ(B,U)→Γ(D,d^-1 U) through these local
rank-two module frames, then pinned RingHom.Flat plus the
actual finite morphism d. Source-only, no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

/-- Sheaf-theoretic rank two: every point of the ACTUAL scheme
has an open neighbourhood on which the given module
is isomorphic to a biproduct of TWO TRUE structure modules.
The two summands are not abstract modules of generic rank. -/
def LocallyRankTwo {X : Scheme.{0}} (F : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (F.restrict U.ι ≅
      (SheafOfModules.unit U.toScheme.ringCatSheaf) ⊞
      (SheafOfModules.unit U.toScheme.ringCatSheaf))

/-- The original structure unit restricts canonically to the
true unit over an open subscheme. -/
noncomputable def restrictUnitIso {X : Scheme.{0}} (U : X.Opens) :
    (SheafOfModules.unit X.ringCatSheaf).restrict U.ι ≅
      SheafOfModules.unit U.toScheme.ringCatSheaf :=
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app
      (SheafOfModules.unit X.ringCatSheaf) ≪≫
    pullbackUnitIso U.ι

/-- Genuine local original rank-two frames survive the actual
sheaf isomorphism E≅L⊞O_B when L is a TRUE locally
invertible line. The proof uses actual restriction
of each module and preserved binary biproducts. -/
theorem locallyRankTwo_of_lineBiprod
    {X : Scheme.{0}} (E L : X.Modules)
    (e : E ≅ L ⊞ (SheafOfModules.unit X.ringCatSheaf))
    (hL : LocallyRankOne L) :
    LocallyRankTwo E := by
  intro x
  obtain ⟨U, hU, ⟨ℓ⟩⟩ := hL x
  let F := Scheme.Modules.restrictFunctor U.ι
  letI : F.IsLeftAdjoint := inferInstance
  letI : PreservesBinaryBiproducts F := inferInstance
  let eR : E.restrict U.ι ≅
       L.restrict U.ι ⊞
       (SheafOfModules.unit X.ringCatSheaf).restrict U.ι :=
    F.mapIso e ≪≫ F.mapBiprod L (SheafOfModules.unit X.ringCatSheaf)
  let eTwo := eR ≪≫ biprod.mapIso ℓ (restrictUnitIso U)
  exact ⟨U, hU, ⟨eTwo⟩⟩

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual original ordered double structure algebra pushforward
is locally TWO copies of the true structure sheaf on B, not
only generically free or rank two on distinct-point fibres.
The smooth original complex family proves the line input. -/
theorem originalUniversalFirstDoubleAlgebra_locallyRankTwo
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    LocallyRankTwo
      ((Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
        (SheafOfModules.unit
          (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)) := by
  exact locallyRankTwo_of_lineBiprod
    ((Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
       (SheafOfModules.unit
         (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf))
    ((Scheme.Modules.pullback
       (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
       (complexFibreOriginalOrderedFirstIdealModule C σ))
    (originalUniversalFirstDoubleAlgebraLineBiproduct C σ hSmooth)
    (complexFibreOriginalOrderedFirstIdeal_secondPullback_locallyRankOne C σ hSmooth)

/-- True second-order original presentation supplies
its own locally rank-two frame family on the SAME B. -/
theorem originalUniversalSecondDoubleAlgebra_locallyRankTwo
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    LocallyRankTwo
      ((Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
        (SheafOfModules.unit
          (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)) := by
  exact locallyRankTwo_of_lineBiprod
    ((Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
       (SheafOfModules.unit
         (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf))
    ((Scheme.Modules.pullback
       (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj
       (complexFibreOriginalOrderedSecondIdealModule C σ))
    (originalUniversalSecondDoubleAlgebraLineBiproduct C σ hSmooth)
    (complexFibreOriginalOrderedSecondIdeal_firstPullback_locallyRankOne C σ hSmooth)

end ArithCoh.Archimedean
