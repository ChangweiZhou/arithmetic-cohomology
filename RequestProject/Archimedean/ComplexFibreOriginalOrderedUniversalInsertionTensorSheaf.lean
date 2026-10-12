import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCartierMultiplication
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIteratedInsertion
import RequestProject.DRR.Divisor.TwistTensor
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalClosedSectionIdealIso

/-!
# TRUE original universal insertion KERNEL as a genuine tensor SHEAF

The first half of the missing M2a identification is already a
consequence of an independently constructed geometric sheaf
theorem in this repository:

  DRR.Divisor.twistDownIdealTensorIso:
   (immersionIdealSheaf i) ⊗ N ≅
   ker(N → i_* i^* N)

for an arbitrary genuine closed immersion i and a genuine
locally-rank-one O_X-module sheaf N. This is constructed by
ACTUAL multiplication, with the sheaf tensor formed by
sheafification; it is not an abstract determinant proxy.

We instantiate it on the ACTUAL original two tautological
sections s1,s2 of T=X_C×B and their independently proved
invertible ideal sheaves I1,I2:

  I(s2) ⊗ I(s1) ≅ K12
     = ker(I(s1)→s2_* s2^*I(s1)),

and symmetrically for the reverse insertion.

The right side is the CATEGORICAL KERNEL of the actual
second-stage geometric insertion, not a line assumed
equal to the product ideal.

The remaining missing edge is to compare the real
Cartier multiplication iso
  I(s2)⊗I(s1) → I_D
with the literal actual product ideal I_D=(ker s1)(ker s2)
AS A GLOBAL SHEAF MAP; source now has its exact affine
multiplication, proved bijective on each true regular
Cartier chart. Combining these two actual maps will
identify K12 with the genuine product-ideal sheaf.

Source only, no Lean/Lake/CI or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The CATEGORICAL first-then-second insertion kernel
is the TRUE original second section ideal tensored
with the TRUE original first section ideal as module
SHEAVES on the original total curve T.

Unlike the earlier affine tensor quotient, this is
a bona fide sheaf iso; the map is the multiplication
morphism constructed in DRR.Divisor.TwistTensor. -/
noncomputable def complexFibreOriginalOrderedFirstThenSecond_kernelTensorIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    sheafTensor
      (immersionIdealSheaf
        (complexFibreOriginalOrderedDoubleSectionSecond C σ))
      ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules) ≅
    (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).X₁ := by
  let s2 := complexFibreOriginalOrderedDoubleSectionSecond C σ
  let N : (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
    (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules
  have hN : LocallyRankOne N :=
    complexFibreOriginalOrderedFirstIdeal_locallyRankOne C σ hSmooth
  exact twistDownIdealTensorIso s2 N hN

/-- The reverse-order kernel is the genuine first section
ideal tensored with the actual second section ideal.
No disjointness assumption: the doubled diagonal is
part of the original relative family. -/
noncomputable def complexFibreOriginalOrderedSecondThenFirst_kernelTensorIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    sheafTensor
      (immersionIdealSheaf
        (complexFibreOriginalOrderedDoubleSectionFirst C σ))
      ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules) ≅
    (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).X₁ := by
  let s1 := complexFibreOriginalOrderedDoubleSectionFirst C σ
  let N : (complexFibreOriginalOrderedDoubleTotal C σ).Modules :=
    (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules
  have hN : LocallyRankOne N :=
    complexFibreOriginalOrderedSecondIdeal_locallyRankOne C σ hSmooth
  exact twistDownIdealTensorIso s1 N hN

/-- The ACTUAL kernel of original first-then-second
insertion is locally rank one. It is obtained from
the source's genuine sheaf tensor and the already
proved local rank-one of both original ideal sheaves. -/
theorem complexFibreOriginalOrderedFirstThenSecond_kernel_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    LocallyRankOne
      (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).X₁ := by
  exact locallyRankOne_of_iso
    (complexFibreOriginalOrderedFirstThenSecond_kernelTensorIso C σ hSmooth).symm
    (sheafTensor_locallyRankOne _ _
      (locallyRankOne_of_iso
        (complexFibreOriginalOrderedSecondIdeal_moduleIso C σ)
        (complexFibreOriginalOrderedSecondIdeal_locallyRankOne C σ hSmooth))
      (complexFibreOriginalOrderedFirstIdeal_locallyRankOne C σ hSmooth))

/-- Symmetric genuine original reverse insertion kernel
locally-rank-one result, without a supplied frame. -/
theorem complexFibreOriginalOrderedSecondThenFirst_kernel_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    LocallyRankOne
      (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).X₁ := by
  exact locallyRankOne_of_iso
    (complexFibreOriginalOrderedSecondThenFirst_kernelTensorIso C σ hSmooth).symm
    (sheafTensor_locallyRankOne _ _
      (locallyRankOne_of_iso
        (complexFibreOriginalOrderedFirstIdeal_moduleIso C σ)
        (complexFibreOriginalOrderedFirstIdeal_locallyRankOne C σ hSmooth))
      (complexFibreOriginalOrderedSecondIdeal_locallyRankOne C σ hSmooth))

end ArithCoh.Archimedean
