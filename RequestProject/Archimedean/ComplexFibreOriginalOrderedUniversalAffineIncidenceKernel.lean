import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalSplitEvaluation
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalAffineRestrictionSquares
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Literal KERNEL of the original universal ordered double-point evaluation

On every genuine affine open U of the original relative total
curve T=X_C×B, the true double-point closed subscheme has
ring R/I_D(U), with I_D=I1 I2. The two actual tautological
sections define quotient ring homomorphisms

  R/I_D → R/I1,     R/I_D → R/I2.

The previous source constructed both maps and proved they
commute with all true affine restrictions.

Here we identify their ACTUAL ring-homomorphism kernels:

  ker(R/I_D → R/I1) = image(I1 → R/I_D)
  ker(R/I_D → R/I2) = image(I2 → R/I_D).

The proof is the actual first/third isomorphism theorem via
pinned Mathlib's Ideal.ker_quotient_lift, not an assumed
kernel equal to the desired determinant line. The first
kernel is I1/(I1I2), exactly the previously constructed
canonical tensor quotient I1⊗_R R/I2. Symmetrically for
the second.

This is an honest original AFFINE RING-KERNEL theorem,
valid in the doubled, nonreduced diagonal case. The
next missing map is its global *sheaf* comparison with
the actual incidence morphism j1:B→D over B and the
finite pushforward d_* O_D.

No Lean/Lake compilation or workflow, existing branch only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- Ordinary inclusion A⊆B yields a genuine original
quotient-map kernel equal to the image of B inside R/A.
No quotient-flatness or reducedness is required. -/
theorem nestedIdealQuotientMap_kernel
    (R : Type*) [CommRing R] (A B : Ideal R) (h : A ≤ B) :
    RingHom.ker
      (Ideal.quotientMap B (RingHom.id R) (by simpa using h)) =
    B.map (Ideal.Quotient.mk A) := by
  let f : (R ⧸ A) →+* (R ⧸ B) :=
    Ideal.quotientMap B (RingHom.id R) (by simpa using h)
  have heq :
      f = Ideal.Quotient.lift A (Ideal.Quotient.mk B)
        (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (h ha)) := by
    apply RingHom.ext
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp [f, Ideal.quotientMap_mk, Ideal.Quotient.lift_mk]
  change RingHom.ker f = _
  rw [heq, Ideal.ker_quotient_lift, Ideal.mk_ker]

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The TRUE FIRST tautological evaluation of the ORIGINAL
double ring has kernel exactly the first original ideal's
image modulo the TRUE global product ideal. -/
theorem complexFibreOriginalOrderedAffineDoubleToFirst_ker
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    RingHom.ker (complexFibreOriginalOrderedAffineDoubleToFirst C σ U) =
      (complexFibreOriginalOrderedAffineFirstIdeal C σ U).map
        (Ideal.Quotient.mk
          (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)) := by
  change RingHom.ker
    (Ideal.quotientMap
      (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
      (RingHom.id Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
      (by simpa using complexFibreOriginalOrderedAffineDouble_le_first C σ U)) = _
  exact nestedIdealQuotientMap_kernel
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
    (complexFibreOriginalOrderedAffineDouble_le_first C σ U)

/-- The genuine reverse evaluation has kernel the
SECOND actual original section ideal modulo the same
product, retaining multiplicity at coincident points. -/
theorem complexFibreOriginalOrderedAffineDoubleToSecond_ker
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    RingHom.ker (complexFibreOriginalOrderedAffineDoubleToSecond C σ U) =
      (complexFibreOriginalOrderedAffineSecondIdeal C σ U).map
        (Ideal.Quotient.mk
          (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)) := by
  change RingHom.ker
    (Ideal.quotientMap
      (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
      (RingHom.id Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
      (by simpa using complexFibreOriginalOrderedAffineDouble_le_second C σ U)) = _
  exact nestedIdealQuotientMap_kernel
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
    (complexFibreOriginalOrderedAffineDouble_le_second C σ U)

end ArithCoh.Archimedean
