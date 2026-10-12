import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalBasePushforward
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleProper
import RequestProject.DRR.Divisor.NormLine

/-!
# Actual incidence evaluations of the original universal ordered DOUBLE scheme

The source has the genuine finite relative double scheme d:D→B
for the original complex curve X_C, where B=X_C×X_C. It also
constructs the two REAL lifted sections j1,j2:B→D, each
mapping to the corresponding true tautological section of T.

A section of a SEPARATED morphism is a closed immersion.
Because d is already actually proved PROPER as source, we
obtain genuine closed immersions j1,j2, without assuming them.

This lets us form, on the real (possibly nonreduced) DOUBLE
SCHEME D, the actual categorical insertion sequences for
j1 and j2 in the literal structure module O_D:

  0 → ker(O_D→j_i* j_i^*O_D)
    → O_D → j_i* j_i^*O_D → 0.

Both are genuinely short exact on D. Composing the actual
quotient with d_* and using j_i≫d=id_B and
j_i^*O_D≅O_B constructs two **actual sheaf morphisms**

  d_* O_D → O_B

evaluating the original relative rank-two algebra at each
tautological point. They are not arbitrary algebra functionals.

Remaining: prove d_* carries this supported exact sequence
to a short exact sequence of B-modules and identify its
kernel canonically with the OTHER section's pulled-back
Cartier line. This is the direct finite-flat/rank-two frontier.
The existence of evaluation maps alone does not prove flatness.

Source only, no Lean/Lake/CI or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The first tautological incidence section j1:B→D is a
REAL CLOSED IMMERSION: d:D→B is actual proper/separated and
j1≫d=id_B is already proved on original scheme morphisms. -/
theorem complexFibreOriginalOrderedDoubleFirstIncidence_isClosed
    : IsClosedImmersion
      (complexFibreOriginalOrderedDoubleFirstSection C σ) := by
  let d := complexFibreOriginalOrderedDoubleToParameters C σ
  let j := complexFibreOriginalOrderedDoubleFirstSection C σ
  letI : IsProper d :=
    complexFibreOriginalOrderedDoubleToParameters_isProper C σ
  letI : IsSeparated d := inferInstance
  have hj : j ≫ d = 𝟙 (complexFibreOriginalOrderedPairBase C σ) :=
    complexFibreOriginalOrderedDoubleFirstSection_isSection C σ
  letI : IsClosedImmersion (j ≫ d) := by rw [hj]; infer_instance
  exact IsClosedImmersion.of_comp j d

/-- The second genuine incidence section j2:B→D is closed,
including the nonreduced diagonal; being a closed immersion
does not imply D itself is reduced. -/
theorem complexFibreOriginalOrderedDoubleSecondIncidence_isClosed
    : IsClosedImmersion
      (complexFibreOriginalOrderedDoubleSecondSection C σ) := by
  let d := complexFibreOriginalOrderedDoubleToParameters C σ
  let j := complexFibreOriginalOrderedDoubleSecondSection C σ
  letI : IsProper d :=
    complexFibreOriginalOrderedDoubleToParameters_isProper C σ
  letI : IsSeparated d := inferInstance
  have hj : j ≫ d = 𝟙 (complexFibreOriginalOrderedPairBase C σ) :=
    complexFibreOriginalOrderedDoubleSecondSection_isSection C σ
  letI : IsClosedImmersion (j ≫ d) := by rw [hj]; infer_instance
  exact IsClosedImmersion.of_comp j d

/-- TRUE incidence insertion into the actual nonreduced
double scheme D, at its first tautological point j1. -/
def complexFibreOriginalOrderedDoubleFirstIncidenceInsertion :
    ShortComplex (complexFibreOriginalOrderedDoubleScheme C σ).Modules :=
  insertionSequence
    (complexFibreOriginalOrderedDoubleFirstSection C σ)
    (SheafOfModules.unit
      (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)

/-- Reverse incidence insertion inside the same original D. -/
def complexFibreOriginalOrderedDoubleSecondIncidenceInsertion :
    ShortComplex (complexFibreOriginalOrderedDoubleScheme C σ).Modules :=
  insertionSequence
    (complexFibreOriginalOrderedDoubleSecondSection C σ)
    (SheafOfModules.unit
      (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)

/-- Original first incidence exactness ON THE ACTUAL D sheaf
category, with no assumed flatness, multiplicity or rank. -/
theorem complexFibreOriginalOrderedDoubleFirstIncidenceInsertion_shortExact :
    (complexFibreOriginalOrderedDoubleFirstIncidenceInsertion C σ).ShortExact := by
  letI : IsClosedImmersion
      (complexFibreOriginalOrderedDoubleFirstSection C σ) :=
    complexFibreOriginalOrderedDoubleFirstIncidence_isClosed C σ
  exact insertionSequence_shortExact _
    (SheafOfModules.unit
      (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)
    (locallyRankOne_unit (complexFibreOriginalOrderedDoubleScheme C σ))

/-- Same actual original D sheaf exactness for the second incidence. -/
theorem complexFibreOriginalOrderedDoubleSecondIncidenceInsertion_shortExact :
    (complexFibreOriginalOrderedDoubleSecondIncidenceInsertion C σ).ShortExact := by
  letI : IsClosedImmersion
      (complexFibreOriginalOrderedDoubleSecondSection C σ) :=
    complexFibreOriginalOrderedDoubleSecondIncidence_isClosed C σ
  exact insertionSequence_shortExact _
    (SheafOfModules.unit
      (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)
    (locallyRankOne_unit (complexFibreOriginalOrderedDoubleScheme C σ))

/-- After pushing the first incidence quotient from D to B
along the ACTUAL relative finite d, its quotient line
is canonically the TRUE unit module O_B, by the original
section law and actual pullback of the structure module. -/
noncomputable def complexFibreOriginalOrderedDoubleFirstIncidence_quotientBaseIso :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
        (complexFibreOriginalOrderedDoubleFirstIncidenceInsertion C σ).X₃ ≅
      (SheafOfModules.unit
        (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf) := by
  let d := complexFibreOriginalOrderedDoubleToParameters C σ
  let j := complexFibreOriginalOrderedDoubleFirstSection C σ
  let F : (complexFibreOriginalOrderedPairBase C σ).Modules :=
    (Scheme.Modules.pullback j).obj
      (SheafOfModules.unit
        (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)
  change (Scheme.Modules.pushforward d).obj
    ((Scheme.Modules.pushforward j).obj F) ≅
      SheafOfModules.unit
        (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf
  exact (Scheme.Modules.pushforwardComp j d).app F ≪≫
    (Scheme.Modules.pushforwardCongr
      (complexFibreOriginalOrderedDoubleFirstSection_isSection C σ)).app F ≪≫
    (Scheme.Modules.pushforwardId
      (complexFibreOriginalOrderedPairBase C σ)).app F ≪≫
    pullbackUnitIso' j

/-- Second true incidence quotient, pushed to B, is again O_B.
The maps differ, encoding first versus second point evaluation,
even though the double scheme is supported at one point on
the diagonal. -/
noncomputable def complexFibreOriginalOrderedDoubleSecondIncidence_quotientBaseIso :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
        (complexFibreOriginalOrderedDoubleSecondIncidenceInsertion C σ).X₃ ≅
      (SheafOfModules.unit
        (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf) := by
  let d := complexFibreOriginalOrderedDoubleToParameters C σ
  let j := complexFibreOriginalOrderedDoubleSecondSection C σ
  let F : (complexFibreOriginalOrderedPairBase C σ).Modules :=
    (Scheme.Modules.pullback j).obj
      (SheafOfModules.unit
        (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)
  change (Scheme.Modules.pushforward d).obj
    ((Scheme.Modules.pushforward j).obj F) ≅
      SheafOfModules.unit
        (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf
  exact (Scheme.Modules.pushforwardComp j d).app F ≪≫
    (Scheme.Modules.pushforwardCongr
      (complexFibreOriginalOrderedDoubleSecondSection_isSection C σ)).app F ≪≫
    (Scheme.Modules.pushforwardId
      (complexFibreOriginalOrderedPairBase C σ)).app F ≪≫
    pullbackUnitIso' j

/-- TRUE first evaluation as a MORPHISM OF O_B-MODULE SHEAVES
from the actual original double algebra pushforward to O_B.
It comes from the real j1 restriction unit and genuine d_*. -/
def complexFibreOriginalOrderedDoubleFirstEvaluation :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
      (SheafOfModules.unit
        (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf) ⟶
    SheafOfModules.unit
      (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf :=
  (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).map
        (complexFibreOriginalOrderedDoubleFirstIncidenceInsertion C σ).g ≫
      (complexFibreOriginalOrderedDoubleFirstIncidence_quotientBaseIso C σ).hom

/-- TRUE second evaluation from the very SAME original
double algebra sheaf to O_B, again induced by the canonical
original geometric incidence section and not a coordinate proxy. -/
def complexFibreOriginalOrderedDoubleSecondEvaluation :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
      (SheafOfModules.unit
        (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf) ⟶
    SheafOfModules.unit
      (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf :=
  (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).map
        (complexFibreOriginalOrderedDoubleSecondIncidenceInsertion C σ).g ≫
      (complexFibreOriginalOrderedDoubleSecondIncidence_quotientBaseIso C σ).hom

end ArithCoh.Archimedean
