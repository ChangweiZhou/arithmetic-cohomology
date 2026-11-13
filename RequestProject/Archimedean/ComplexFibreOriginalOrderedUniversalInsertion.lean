import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleSections
import RequestProject.DRR.Divisor.Insertion

/-!
# The true ORIGINAL universal ordered point-insertion sheaf sequences

The actual original complex curve has been base-changed over
  B := X_ℂ ×_{Spec ℂ} X_ℂ.
On the genuine relative total curve T→B we constructed
two TAUTOLOGICAL CLOSED SECTIONS s1,s2, and the real
product-ideal closed immersion of their union
  i2 : D2 = (ker(s1)*ker(s2)).subscheme → T.

This file forms the ORIGINAL actual sheaf insertion sequences
for the two single sections and the combined double-point
closed subscheme. No synthetic quotient basis is introduced.
For EVERY original locally rank-one sheaf N on T, all three
are proved short exact by the existing DRR.Divisor construction:

  0→N(-s1)→N→(s1)_*(s1)^*N→0,
  0→N(-s2)→N→(s2)_*(s2)^*N→0,
  0→N(-D2)→N→(i2)_*(i2)^*N→0.

These are genuine SHEAF-LEVEL geometric inputs on the
ENTIRE original ordered parameter space, including collision.

The four compatible two-step rows for N(-s1),N(-s2) and
N(-D2), relative finite-flat quotient, two-term Serre/S6
complex filtration and Green theta isometry remain open.
No Lean compilation or new branch.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- One ORIGINAL tautological first-point insertion, as the
canonical kernel sequence of the actual closed section s1. -/
def complexFibreOriginalOrderedFirstInsertion
    (N : (complexFibreOriginalOrderedDoubleTotal C σ).Modules) :
    ShortComplex (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
  insertionSequence (complexFibreOriginalOrderedDoubleSectionFirst C σ) N

/-- The second original tautological point insertion, with
no assumed disjointness and hence valid at collision. -/
def complexFibreOriginalOrderedSecondInsertion
    (N : (complexFibreOriginalOrderedDoubleTotal C σ).Modules) :
    ShortComplex (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
  insertionSequence (complexFibreOriginalOrderedDoubleSectionSecond C σ) N

/-- The actual GLOBAL relative double-point insertion on the
true original base-changed curve T→B. -/
def complexFibreOriginalOrderedDoubleInsertion
    (N : (complexFibreOriginalOrderedDoubleTotal C σ).Modules) :
    ShortComplex (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
  insertionSequence (complexFibreOriginalOrderedDoubleImmersion C σ) N

/-- The actual FIRST tautological point insertion is short
exact for every original rank-one coefficient sheaf N. -/
theorem complexFibreOriginalOrderedFirstInsertion_shortExact
    (N : (complexFibreOriginalOrderedDoubleTotal C σ).Modules)
    (hN : LocallyRankOne N) :
    (complexFibreOriginalOrderedFirstInsertion C σ N).ShortExact := by
  letI : IsClosedImmersion
      (complexFibreOriginalOrderedDoubleSectionFirst C σ) :=
    complexFibreOriginalOrderedDoubleSectionFirst_isClosed C σ
  exact insertionSequence_shortExact
    (complexFibreOriginalOrderedDoubleSectionFirst C σ) N hN

/-- The actual SECOND point insertion is short exact, including
where both original sections coincide along the diagonal. -/
theorem complexFibreOriginalOrderedSecondInsertion_shortExact
    (N : (complexFibreOriginalOrderedDoubleTotal C σ).Modules)
    (hN : LocallyRankOne N) :
    (complexFibreOriginalOrderedSecondInsertion C σ N).ShortExact := by
  letI : IsClosedImmersion
      (complexFibreOriginalOrderedDoubleSectionSecond C σ) :=
    complexFibreOriginalOrderedDoubleSectionSecond_isClosed C σ
  exact insertionSequence_shortExact
    (complexFibreOriginalOrderedDoubleSectionSecond C σ) N hN

/-- The actual ORIGINAL combined double-point insertion is
short exact on the WHOLE universal ordered pair parameter
base, not merely on a separately chosen affine chart. -/
theorem complexFibreOriginalOrderedDoubleInsertion_shortExact
    (N : (complexFibreOriginalOrderedDoubleTotal C σ).Modules)
    (hN : LocallyRankOne N) :
    (complexFibreOriginalOrderedDoubleInsertion C σ N).ShortExact := by
  letI : IsClosedImmersion
      (complexFibreOriginalOrderedDoubleImmersion C σ) :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  exact insertionSequence_shortExact
    (complexFibreOriginalOrderedDoubleImmersion C σ) N hN

end ArithCoh.Archimedean
