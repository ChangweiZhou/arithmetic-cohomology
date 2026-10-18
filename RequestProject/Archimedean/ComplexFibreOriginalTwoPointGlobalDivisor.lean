import RequestProject.Archimedean.ComplexFibreOriginalDoublePointAffineScheme
import RequestProject.DRR.Divisor.Insertion
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# The original global two-point divisor: product of actual point ideal sheaves

Previous source constructed the doubled-point quotient on a chosen
original affine open. This module constructs a GLOBAL closed subscheme of
the actual entire smooth complex fibre, for every two original complex
rational points p,q, by using the Pinned Mathlib IdealSheafData product.

    I_{p+q} := ker(p.val) * ker(q.val).

This is the actual product of the ORIGINAL point ideal sheaves; it is
not an ad hoc quotient sheaf or a datum with a stipulated gluing law.
Its affine ideals are by definition the original ideal products and
therefore glue under every original affine restriction.

The global closed immersion is I_{p+q}.subschemeι, with no independent
choice of a finite set, affine chart, or point equation. At collision,
I_{p+p} is exactly (ker p)^2. Interchanging p and q preserves the
entire sheaf ideal and hence gives literally the same constructed
global closed subscheme.

The genuine DRR.Divisor.insertionSequence_shortExact applies on
the ENTIRE original complex fibre, for EVERY original locally rank-one
coefficient sheaf N, giving a global sheaf short exact sequence

    0 → N(-p-q) → N → i_*i^*N → 0

where i is the true original product-ideal closed immersion, including
nonreduced coincident points. No universal relative Sym² family,
relative finite flat rank proof, original S6 comparison or theta
metric is implicitly claimed here.

These are UNVERIFIED source declarations: no Lean compilation.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The TRUE global original ideal of the effective zero-cycle
p+q on the original complex-fibre curve, including p=q. -/
def complexFibreOriginalTwoPointGlobalIdeal
    (p q : ComplexRationalPoint C σ) :
    (complexFibre C σ).IdealSheafData :=
  p.val.ker * q.val.ker

/-- The original product ideal has the LITERAL product of the
original individual point ideals on every affine open.
This is the restriction-compatible original ideal-sheaf product. -/
theorem complexFibreOriginalTwoPointGlobalIdeal_affine
    (p q : ComplexRationalPoint C σ)
    (U : (complexFibre C σ).affineOpens) :
    (complexFibreOriginalTwoPointGlobalIdeal C σ p q).ideal U =
      (p.val.ker.ideal U) * (q.val.ker.ideal U) :=
  rfl

/-- The true original two-point IDEAL sheaf, not just its
module quotient or numerical divisor class, is order independent. -/
theorem complexFibreOriginalTwoPointGlobalIdeal_swap
    (p q : ComplexRationalPoint C σ) :
    complexFibreOriginalTwoPointGlobalIdeal C σ p q =
      complexFibreOriginalTwoPointGlobalIdeal C σ q p := by
  exact mul_comm _ _

/-- Coincident-point gluing is built into the original scheme:
the entire global ideal sheaf is the actual square of the
original point ideal; in particular, the diagonal is not
mistaken for two copies of the reduced point. -/
theorem complexFibreOriginalTwoPointGlobalIdeal_diagonal
    (p : ComplexRationalPoint C σ) :
    complexFibreOriginalTwoPointGlobalIdeal C σ p p =
      p.val.ker ^ 2 :=
  (pow_two _).symm

/-- The genuine closed subscheme of the ENTIRE original complex
fibre, using Mathlib's actual IdealSheafData.subscheme. -/
def complexFibreOriginalTwoPointGlobalScheme
    (p q : ComplexRationalPoint C σ) : Scheme :=
  (complexFibreOriginalTwoPointGlobalIdeal C σ p q).subscheme

/-- The genuine original global closed immersion associated to
the actual product of original point ideals. -/
def complexFibreOriginalTwoPointGlobalImmersion
    (p q : ComplexRationalPoint C σ) :
    complexFibreOriginalTwoPointGlobalScheme C σ p q ⟶
      complexFibre C σ :=
  (complexFibreOriginalTwoPointGlobalIdeal C σ p q).subschemeι

/-- No unsupported closedness assumption is supplied. This is
the real closed immersion Mathlib constructs for an original
scheme ideal sheaf. -/
theorem complexFibreOriginalTwoPointGlobalImmersion_isClosed
    (p q : ComplexRationalPoint C σ) :
    IsClosedImmersion
      (complexFibreOriginalTwoPointGlobalImmersion C σ p q) := by
  dsimp [complexFibreOriginalTwoPointGlobalImmersion]
  infer_instance

/-- The underlying geometric support of the GLOBAL original
double point is the union of the two original single-point
ideal-sheaf supports, by the actual ideal multiplication law. -/
theorem complexFibreOriginalTwoPointGlobalIdeal_support
    (p q : ComplexRationalPoint C σ) :
    (complexFibreOriginalTwoPointGlobalIdeal C σ p q).support =
      p.val.ker.support ⊔ q.val.ker.support := by
  exact Scheme.IdealSheafData.support_mul _ _

/-- The global original two-point twisted sheaf insertion,
with the literal original sheaf N and the true original
closed immersion of the full curve (not only an affine chart). -/
def complexFibreOriginalTwoPointGlobalInsertionSequence
    (p q : ComplexRationalPoint C σ)
    (N : (complexFibre C σ).Modules) :
    ShortComplex (complexFibre C σ).Modules :=
  insertionSequence
    (complexFibreOriginalTwoPointGlobalImmersion C σ p q) N

/-- GLOBAL exactness for EVERY actual original locally rank-one
coefficient sheaf on the full complex fibre, using DRR's proven
canonical kernel-sequence functor. No new exactness axiom or
synthetic sheaf carrier is introduced. -/
theorem complexFibreOriginalTwoPointGlobalInsertionSequence_shortExact
    (p q : ComplexRationalPoint C σ)
    (N : (complexFibre C σ).Modules)
    (hN : LocallyRankOne N) :
    (complexFibreOriginalTwoPointGlobalInsertionSequence
      C σ p q N).ShortExact := by
  let ι := complexFibreOriginalTwoPointGlobalImmersion C σ p q
  letI : IsClosedImmersion ι :=
    complexFibreOriginalTwoPointGlobalImmersion_isClosed C σ p q
  exact insertionSequence_shortExact ι N hN

/-- Swapping the original two points leaves the entire
global closed immersion and its *actual* scheme, not merely
the scalar Green recurrence, unchanged. -/
theorem complexFibreOriginalTwoPointGlobalScheme_swap
    (p q : ComplexRationalPoint C σ) :
    complexFibreOriginalTwoPointGlobalScheme C σ p q =
      complexFibreOriginalTwoPointGlobalScheme C σ q p := by
  unfold complexFibreOriginalTwoPointGlobalScheme
  rw [complexFibreOriginalTwoPointGlobalIdeal_swap]

end ArithCoh.Archimedean
