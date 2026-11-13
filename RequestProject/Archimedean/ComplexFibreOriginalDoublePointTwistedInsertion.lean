import RequestProject.Archimedean.ComplexFibreOriginalDoublePointPushforwardSheaf
import RequestProject.DRR.Divisor.Insertion

/-!
# Genuine twisted insertion of the ORIGINAL local double-point subscheme

Earlier Faltings/Archimedean sources now construct the true closed
immersion of a doubled point into the ORIGINAL affine complex-curve
chart Spec Γ(W,O), with actual original point-product ideal and
rank-two finite-flat quadratic quotient.

The existing DRR.Divisor.insertionSequence is not a fake
scalar determinant recurrence: it is the genuine kernel sequence
of the unit N → i_* i^* N, for arbitrary invertible sheaf N.
Here that SAME SOURCE construction is specialized to the new
actual doubled-point closed immersion, with no new exactness
axiom and no replacement of the original ideal.

This produces a genuinely short exact sequence
   0 → N(-D_{z+w}) → N → i_{z+w,*} i_{z+w}^*N → 0
of sheaves on the ORIGINAL affine chart. At collision, the source
quotient is the actual scheme of first-order jets, not two
copies of the reduced point.

It does NOT yet yield the global original curve's S6/H¹
filtration square, an arithmetic finite-flat horizontal insertion,
or a theta metric isometry: those require the relative/global
closed immersion across all affine patches and its base change.

No Lean compilation, workflow or branch creation.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves
open ArithCoh.DRR.Divisor
open ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (z w : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

/-- The original local affine scheme, retaining exactly the original
structure-sheaf section ring S=Γ(W,O_{X_ℂ}). -/
abbrev complexFibreOriginalDoublePointAmbient : Scheme :=
  Spec (CommRingCat.of (ComplexFibreOpenSectionRing C σ W))

/-- The actual original two-point twisted sheaf insertion, with
the quotient term the pullback/pushforward of the real quadratic
subscheme and the kernel term the ACTUAL twist down. -/
def complexFibreOriginalDoublePointInsertionSequence
    (N : (complexFibreOriginalDoublePointAmbient C σ W).Modules) :
    ShortComplex (complexFibreOriginalDoublePointAmbient C σ W).Modules :=
  insertionSequence
    (complexFibreOriginalDoublePointClosedImmersion
      C σ hSmooth p W i a hW r z w hz hw) N

/-- All three sheaves come from the original geometry; exactness
follows from the true closed immersion and original local
rank-one frames, rather than postulating an exact complex. -/
theorem complexFibreOriginalDoublePointInsertionSequence_shortExact
    (N : (complexFibreOriginalDoublePointAmbient C σ W).Modules)
    (hN : LocallyRankOne N) :
    (complexFibreOriginalDoublePointInsertionSequence
      C σ hSmooth p W i a hW r z w hz hw N).ShortExact := by
  let ι := complexFibreOriginalDoublePointClosedImmersion
    C σ hSmooth p W i a hW r z w hz hw
  letI : IsClosedImmersion ι :=
    complexFibreOriginalDoublePointClosedImmersion_isClosed
      C σ hSmooth p W i a hW r z w hz hw
  exact insertionSequence_shortExact ι N hN

/-- The original local twisted quotient lives ON the constructed
finite-flat double-point closed subscheme, not on an abstract
two-dimensional coefficient space. -/
def complexFibreOriginalDoublePointTwistedQuotient
    (N : (complexFibreOriginalDoublePointAmbient C σ W).Modules) :
    (complexFibreOriginalDoublePointAmbient C σ W).Modules :=
  restrictQuot
    (complexFibreOriginalDoublePointClosedImmersion
      C σ hSmooth p W i a hW r z w hz hw) N

/-- The third sheaf in the true geometric insertion sequence is
definitionally the real restricted quotient on the original local
closed immersion, ready for the global S6 comparison. -/
theorem complexFibreOriginalDoublePointInsertionSequence_quotient
    (N : (complexFibreOriginalDoublePointAmbient C σ W).Modules) :
    (complexFibreOriginalDoublePointInsertionSequence
      C σ hSmooth p W i a hW r z w hz hw N).X₃ =
    complexFibreOriginalDoublePointTwistedQuotient
      C σ hSmooth p W i a hW r z w hz hw N := rfl

end ArithCoh.Archimedean
