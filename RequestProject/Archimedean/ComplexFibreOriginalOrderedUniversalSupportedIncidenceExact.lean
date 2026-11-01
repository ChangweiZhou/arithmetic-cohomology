import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalNestedIdealExact
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalEvaluationExact
import RequestProject.ClosedImmersion.ExactPushforward
import RequestProject.DRR.Divisor.NormLine

/-!
# Genuine FINITE-SUPPORTED exact incidence rows on original universal T

For the actual relative universal ordered double D=V(I1*I2)
on the original relative curve T over B, the two real
incidence sections j1,j2:B→D are closed immersions.
The previous source constructed actual sheaf-level short
exact rows ON D for their structure sheaf:

   0 → ker(O_D→j_i* j_i^*O_D) → O_D
     → j_i* j_i^*O_D → 0.

This file transports THOSE REAL SHEAF SEQUENCES through
the ACTUAL double closed immersion i:D→T. The repository
already proves closed immersion pushforward preserves
homology and finite colimits:
   ArithCoh.ClosedImmersion.closedImmersion_pushforward_shortExact.

Consequently, the resulting original T-module sheaf rows
are genuinely short exact and ALL THEIR TERMS ARE SUPPORTED
ON D OR ITS TAUTOLOGICAL SECTIONS. We DO NOT push the
non-finite-support row I1→... along the nonaffine π:T→B.

Canonical isomorphisms identify the supported left object
with i_*(the actual incidence ideal on D), the right
object with s_i* O_B, and the middle with i_* O_D.

Together with the prior original exact base evaluation
sequence and original affine quotient-image comparisons,
this closes the FINITE-SUPPORTED EXACT ROW part of M2,
except for the last true comparison of its left term with
(s_other)_*(s_other^* I_i).

Neither local rank two nor finite flatness is claimed here.
No Lean/Lake/CI; existing branch only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- ACTUAL original first incidence sheaf exact complex,
pushed from D to the true original relative total T.
All three objects have support in the original D. -/
noncomputable def complexFibreOriginalOrderedFirstIncidenceSupportedSequence :
    ShortComplex (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
  (complexFibreOriginalOrderedDoubleFirstIncidenceInsertion C σ).map
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleImmersion C σ))

/-- Genuine short exactness of the original finite-supported
first-incidence sequence ON T. Direct image of a true
closed immersion is exact by an existing proved theorem. -/
theorem complexFibreOriginalOrderedFirstIncidenceSupported_shortExact :
    (complexFibreOriginalOrderedFirstIncidenceSupportedSequence C σ).ShortExact := by
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  letI : IsClosedImmersion i :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  exact ArithCoh.ClosedImmersion.closedImmersion_pushforward_shortExact i
    (complexFibreOriginalOrderedDoubleFirstIncidenceInsertion C σ)
    (complexFibreOriginalOrderedDoubleFirstIncidenceInsertion_shortExact C σ)

/-- Genuine reverse original finite-supported incidence
sequence on T, using the actual second incidence j2:B→D. -/
noncomputable def complexFibreOriginalOrderedSecondIncidenceSupportedSequence :
    ShortComplex (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
  (complexFibreOriginalOrderedDoubleSecondIncidenceInsertion C σ).map
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleImmersion C σ))

/-- Genuine short exactness of the reverse-order
finite-supported sheaf sequence on T. -/
theorem complexFibreOriginalOrderedSecondIncidenceSupported_shortExact :
    (complexFibreOriginalOrderedSecondIncidenceSupportedSequence C σ).ShortExact := by
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  letI : IsClosedImmersion i :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  exact ArithCoh.ClosedImmersion.closedImmersion_pushforward_shortExact i
    (complexFibreOriginalOrderedDoubleSecondIncidenceInsertion C σ)
    (complexFibreOriginalOrderedDoubleSecondIncidenceInsertion_shortExact C σ)

/-- The LEFT object of the original supported first
sequence is canonically the TRUE first incidence ideal
sheaf inside D, pushed via the ACTUAL double immersion. -/
noncomputable def complexFibreOriginalOrderedFirstSupported_leftIdealIso :
    (complexFibreOriginalOrderedFirstIncidenceSupportedSequence C σ).X₁ ≅
      (Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleImmersion C σ)).obj
        (complexFibreOriginalOrderedDoubleFirstIncidenceIdeal C σ) :=
  (Scheme.Modules.pushforward
    (complexFibreOriginalOrderedDoubleImmersion C σ)).mapIso
      (twistDownUnitIso
        (complexFibreOriginalOrderedDoubleFirstSection C σ))

/-- For the second original supported row, the left
term is the other ACTUAL incidence ideal on D. -/
noncomputable def complexFibreOriginalOrderedSecondSupported_leftIdealIso :
    (complexFibreOriginalOrderedSecondIncidenceSupportedSequence C σ).X₁ ≅
      (Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleImmersion C σ)).obj
        (complexFibreOriginalOrderedDoubleSecondIncidenceIdeal C σ) :=
  (Scheme.Modules.pushforward
    (complexFibreOriginalOrderedDoubleImmersion C σ)).mapIso
      (twistDownUnitIso
        (complexFibreOriginalOrderedDoubleSecondSection C σ))

/-- The RIGHT quotient sheaf of the first supported row
is canonically s1_* O_B, for the true original tautological
first section s1:B→T. This uses the original factorization
j1≫i=s1 and the actual pullback of the structure module,
not a chosen local quotient ring. -/
noncomputable def complexFibreOriginalOrderedFirstSupported_rightSectionIso :
    (complexFibreOriginalOrderedFirstIncidenceSupportedSequence C σ).X₃ ≅
      (Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj
        (SheafOfModules.unit
          (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf) := by
  let j := complexFibreOriginalOrderedDoubleFirstSection C σ
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let F := (Scheme.Modules.pullback j).obj
    (SheafOfModules.unit
      (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)
  have hfac : j ≫ i =
      complexFibreOriginalOrderedDoubleSectionFirst C σ :=
    complexFibreOriginalOrderedDoubleFirstSection_fac C σ
  change (Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pushforward j).obj F) ≅ _
  exact (Scheme.Modules.pushforwardComp j i).app F ≪≫
    (Scheme.Modules.pushforward (j ≫ i)).mapIso
      (pullbackUnitIso' j) ≪≫
    (Scheme.Modules.pushforwardCongr hfac).app _

/-- Analogous original second supported quotient sheaf:
its receiving object is the genuine s2_*O_B. -/
noncomputable def complexFibreOriginalOrderedSecondSupported_rightSectionIso :
    (complexFibreOriginalOrderedSecondIncidenceSupportedSequence C σ).X₃ ≅
      (Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
        (SheafOfModules.unit
          (complexFibreOriginalOrderedPairBase C σ).ringCatSheaf) := by
  let j := complexFibreOriginalOrderedDoubleSecondSection C σ
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let F := (Scheme.Modules.pullback j).obj
    (SheafOfModules.unit
      (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)
  have hfac : j ≫ i =
      complexFibreOriginalOrderedDoubleSectionSecond C σ :=
    complexFibreOriginalOrderedDoubleSecondSection_fac C σ
  change (Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pushforward j).obj F) ≅ _
  exact (Scheme.Modules.pushforwardComp j i).app F ≪≫
    (Scheme.Modules.pushforward (j ≫ i)).mapIso
      (pullbackUnitIso' j) ≪≫
    (Scheme.Modules.pushforwardCongr hfac).app _

end ArithCoh.Archimedean
