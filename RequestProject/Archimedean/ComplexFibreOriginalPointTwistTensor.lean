import RequestProject.Archimedean.ComplexFibreOriginalPointTwistFrames
import RequestProject.DRR.Divisor.TwistTensorCore

/-! Multiplication-induced tensor descriptions of the original point insertion kernels.
The point ideal is transported through its canonical closed-image comparison;
the coefficient frames come from the original pulled-back line and its actual twist. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual point-ideal module tensored with the original coefficient is the
literal first term of its original insertion sequence. No point frame is supplied. -/
def complexFibreOriginalPointInsertionKernelTensorIso
    (p : ComplexRationalPoint C σ) (L : C.X.Modules) (hL : LocallyRankOne L) :
    sheafTensor p.val.ker.toModules (complexLine C σ L) ≅
      (insertionSequence p.val (complexLine C σ L)).X₁ := by
  letI : IsClosedImmersion p.val := complexFibreOriginalPoint_isClosedImmersion C σ p
  exact sheafTensorIso (originalClosedImmersion_idealModulesIso p.val).symm
      (Iso.refl (complexLine C σ L)) ≪≫
    twistDownIdealTensorIso p.val (complexLine C σ L)
      (complexLine_locallyRankOne C σ L hL)

/-- The same actual multiplication identifies the kernel of insertion at p on
the original q-twisted coefficient. Smoothness produces the needed twist frames;
coincident points are included. -/
def complexFibreOriginalTwistedPointInsertionKernelTensorIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (L : C.X.Modules) (hL : LocallyRankOne L) :
    sheafTensor p.val.ker.toModules (twistDown q.val (complexLine C σ L)) ≅
      (insertionSequence p.val (twistDown q.val (complexLine C σ L))).X₁ := by
  letI : IsClosedImmersion p.val := complexFibreOriginalPoint_isClosedImmersion C σ p
  exact sheafTensorIso (originalClosedImmersion_idealModulesIso p.val).symm
      (Iso.refl (twistDown q.val (complexLine C σ L))) ≪≫
    twistDownIdealTensorIso p.val (twistDown q.val (complexLine C σ L))
      (complexFibreOriginalPointTwist_locallyRankOne C σ hSmooth q L hL)

end ArithCoh.Archimedean
