import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalInvertibleIdeal
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalInsertion
import RequestProject.DRR.Divisor.TwistTensor

/-!
# Genuine second-stage SHEAF insertions on original universal ordered double points

The original universal relative curve π:T→B, B=X_C×X_C, contains
two actual closed tautological sections s1,s2, with genuine
IDEAL MODULE SHEAVES I1=(ker s1).toModules and I2=(ker s2).toModules.

The preceding original-smoothness/Cartier theorem constructs
LocallyRankOne I1 and LocallyRankOne I2 from the original curve,
not as ad hoc metadata.

This permits instantiating DRR.Divisor.insertionSequence_shortExact
on the ORIGINAL FIRST IDEAL SHEAF itself (rather than only on
an arbitrary N passed to a conditional theorem). It produces

  0 → ker(I1 → (s2)_*(s2^* I1)) → I1 → (s2)_*(s2^* I1) → 0

and its reverse-order counterpart, with actual categorical
kernel, pullback and direct image of sheaf modules on T.

Moreover the TRUE PULLBACKS s2^* I1 and s1^* I2 are locally
rank-one sheaves ON THE ORIGINAL ORDERED PARAMETER SCHEME B.
These are the intrinsic receiving quotient lines, including on
the diagonal (where they are conormal/tangent lines).

The remaining missing map is the **identification of the first
kernel with (ker(s1)*ker(s2)).toModules**, not the exactness of
the second-stage sheaf sequence. Once that identification is
proved through the canonical affine tensor quotient and genuine
sheaf restriction, one can push the resulting sequence to B
and establish d_*O_D rank two.

No artificial flatness or finite-rank assumption.
Source-only: no Lean/Lake/CI, no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual ORIGINAL first ideal sheaf on the entire
relative total curve T, rather than a chosen local ideal. -/
abbrev complexFibreOriginalOrderedFirstIdealModule :
    (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
  (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules

/-- The actual ORIGINAL second ideal sheaf on T. -/
abbrev complexFibreOriginalOrderedSecondIdealModule :
    (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
  (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules

/-- Insert the genuine SECOND section into the genuine FIRST
ideal module sheaf: the original relative second-stage
geometric short complex with full sheaf pullback/pushforward. -/
def complexFibreOriginalOrderedFirstThenSecondInsertion :
    ShortComplex (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
  complexFibreOriginalOrderedSecondInsertion C σ
    (complexFibreOriginalOrderedFirstIdealModule C σ)

/-- Reverse-order geometric second-stage insertion: first insert
the second original point, then the first into its ideal sheaf. -/
def complexFibreOriginalOrderedSecondThenFirstInsertion :
    ShortComplex (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
  complexFibreOriginalOrderedFirstInsertion C σ
    (complexFibreOriginalOrderedSecondIdealModule C σ)

/-- The first-then-second SHEAF sequence is genuinely short exact.
Its coefficient is the original section ideal already proved
locally rank-one from the smooth original curve. -/
theorem complexFibreOriginalOrderedFirstThenSecondInsertion_shortExact
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).ShortExact :=
  complexFibreOriginalOrderedSecondInsertion_shortExact C σ
    (complexFibreOriginalOrderedFirstIdealModule C σ)
    (complexFibreOriginalOrderedFirstIdeal_locallyRankOne C σ hSmooth)

/-- The reverse sequence is also genuinely short exact.
In particular the exactness holds when the two tautological
sections coincide on the diagonal of B. -/
theorem complexFibreOriginalOrderedSecondThenFirstInsertion_shortExact
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).ShortExact :=
  complexFibreOriginalOrderedFirstInsertion_shortExact C σ
    (complexFibreOriginalOrderedSecondIdealModule C σ)
    (complexFibreOriginalOrderedSecondIdeal_locallyRankOne C σ hSmooth)

/-- The actual SECOND section pulls the ORIGINAL FIRST
ideal sheaf back to a locally rank-one module on the
genuine base B. This is the line which must appear
on the left of the eventual rank-two pushforward extension. -/
theorem complexFibreOriginalOrderedFirstIdeal_secondPullback_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    LocallyRankOne
      ((Scheme.Modules.pullback
        (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
        (complexFibreOriginalOrderedFirstIdealModule C σ)) := by
  exact pullback_locallyRankOne
    (complexFibreOriginalOrderedDoubleSectionSecond C σ)
    (complexFibreOriginalOrderedFirstIdealModule C σ)
    (complexFibreOriginalOrderedFirstIdeal_locallyRankOne C σ hSmooth)

/-- Reverse receiving line, also obtained from actual pullback
of the original Cartier ideal and not a hand-supplied line. -/
theorem complexFibreOriginalOrderedSecondIdeal_firstPullback_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    LocallyRankOne
      ((Scheme.Modules.pullback
        (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj
        (complexFibreOriginalOrderedSecondIdealModule C σ)) := by
  exact pullback_locallyRankOne
    (complexFibreOriginalOrderedDoubleSectionFirst C σ)
    (complexFibreOriginalOrderedSecondIdealModule C σ)
    (complexFibreOriginalOrderedSecondIdeal_locallyRankOne C σ hSmooth)

/-- This first-then-second quotient really IS the pushforward
of the true receiving invertible line on the ordered parameter
B, by the definition of the genuine insertion sequence. -/
theorem complexFibreOriginalOrderedFirstThenSecond_quotient_eq_pushforward :
    (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).X₃ =
      (Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
        ((Scheme.Modules.pullback
          (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
            (complexFibreOriginalOrderedFirstIdealModule C σ)) :=
  rfl

/-- The reverse insertion quotient is the corresponding
pushforward of the true second ideal's restriction to s1. -/
theorem complexFibreOriginalOrderedSecondThenFirst_quotient_eq_pushforward :
    (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).X₃ =
      (Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj
        ((Scheme.Modules.pullback
          (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj
            (complexFibreOriginalOrderedSecondIdealModule C σ)) :=
  rfl

end ArithCoh.Archimedean
