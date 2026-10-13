import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleDiagonalSwap
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The original universal double-divisor transposition is a CARTESIAN symmetry

Earlier source candidates constructed a true involution on the actual original
ordered pair base B=X_ℂ×X_ℂ, the actual relative double scheme
D=V(ker(s₁)*ker(s₂)), and their literal equation d τ_D = τ_B d.

A *cartesian* transposition square, not merely a commuting square of
point-sets, is needed to transport the true relative family under base
change in a later construction of an unordered/symmetric-square family.

We use the two already constructed original involution proofs as actual
IsIso instances, then the pinned categorical fact that a commuting square
with horizontal isomorphisms is a pullback. This produces the canonical
isomorphism between the ORIGINAL D and its genuine base-change
D ×_{B,τ_B} B. In particular it retains all nilpotents over the diagonal.

No assertion of existence of the symmetric-square quotient is made.
Uncompiled/source-only proof candidate.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The genuine original double-divisor factor swap is an isomorphism
of SCHEMES; its inverse is the previously constructed map itself. -/
theorem complexFibreOriginalOrderedDoubleSchemeSwap_isIso :
    IsIso (complexFibreOriginalOrderedDoubleSchemeSwap C σ) :=
  IsIso.mk ⟨complexFibreOriginalOrderedDoubleSchemeSwap C σ,
    complexFibreOriginalOrderedDoubleSchemeSwap_involutive C σ,
    complexFibreOriginalOrderedDoubleSchemeSwap_involutive C σ⟩

/-- This square is a TRUE CARTESIAN square of original schemes,
not just equality of two compositions:

                    τ_D
                D --------> D
                |           |
              d |           | d
                v           v
                B --------> B
                    τ_B

The original diagonal may remain nonreduced after base change.
No flatness/diagonal-reducedness shortcut is used. -/
theorem complexFibreOriginalOrderedDoubleSchemeSwap_isPullback :
    IsPullback
      (complexFibreOriginalOrderedDoubleSchemeSwap C σ)
      (complexFibreOriginalOrderedDoubleToParameters C σ)
      (complexFibreOriginalOrderedDoubleToParameters C σ)
      (complexFibreOriginalOrderedPairSwap C σ) := by
  letI : IsIso (complexFibreOriginalOrderedDoubleSchemeSwap C σ) :=
    complexFibreOriginalOrderedDoubleSchemeSwap_isIso C σ
  letI : IsIso (complexFibreOriginalOrderedPairSwap C σ) :=
    IsIso.mk ⟨complexFibreOriginalOrderedPairSwap C σ,
      complexFibreOriginalOrderedPairSwap_involutive C σ,
      complexFibreOriginalOrderedPairSwap_involutive C σ⟩
  exact IsPullback.of_horiz_isIso
    ⟨complexFibreOriginalOrderedDoubleSchemeSwap_base C σ⟩

/-- The ORIGINAL universal double scheme is canonically identified
with its actual pullback under transposition of the ordered parameter
scheme. This is the scheme-level equivariant base-change datum used
by subsequent (still missing) quotient descent. -/
noncomputable def complexFibreOriginalOrderedDoubleSchemeSwap_baseChangeIso :
    complexFibreOriginalOrderedDoubleScheme C σ ≅
      pullback
        (complexFibreOriginalOrderedDoubleToParameters C σ)
        (complexFibreOriginalOrderedPairSwap C σ) :=
  (complexFibreOriginalOrderedDoubleSchemeSwap_isPullback C σ).isoPullback

/-- Under the true base-change isomorphism, the first projection
is the original relative double-divisor transposition. -/
theorem complexFibreOriginalOrderedDoubleSchemeSwap_baseChangeIso_first :
    (complexFibreOriginalOrderedDoubleSchemeSwap_baseChangeIso C σ).hom ≫
      pullback.fst
        (complexFibreOriginalOrderedDoubleToParameters C σ)
        (complexFibreOriginalOrderedPairSwap C σ) =
      complexFibreOriginalOrderedDoubleSchemeSwap C σ :=
  (complexFibreOriginalOrderedDoubleSchemeSwap_isPullback C σ).isoPullback_hom_fst

/-- The second projection is the actual ORIGINAL relative structure
map, keeping the whole degree-two scheme, not its support alone. -/
theorem complexFibreOriginalOrderedDoubleSchemeSwap_baseChangeIso_second :
    (complexFibreOriginalOrderedDoubleSchemeSwap_baseChangeIso C σ).hom ≫
      pullback.snd
        (complexFibreOriginalOrderedDoubleToParameters C σ)
        (complexFibreOriginalOrderedPairSwap C σ) =
      complexFibreOriginalOrderedDoubleToParameters C σ :=
  (complexFibreOriginalOrderedDoubleSchemeSwap_isPullback C σ).isoPullback_hom_snd

end ArithCoh.Archimedean
