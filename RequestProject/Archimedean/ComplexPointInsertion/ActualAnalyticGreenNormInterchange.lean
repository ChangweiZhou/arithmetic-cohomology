import RequestProject.Archimedean.ComplexPointInsertion.ActualPositiveWeightNormInterchange
import RequestProject.Archimedean.ComplexFibreGreenReciprocity

/-!
Two-order actual point-down norm transport with the constructed analytic Green
function. The first Green argument is the pole: the twist at q, evaluated at p,
uses G(q,p). Positivity off the diagonal and reciprocity are proved by the
original analytic owners and supplied here to the checked actual norm theorem.

The area density remains arbitrary positive smooth area, with explicit
preconnectedness. No identification with canonical Arakelov area, pole metric
extension, or theta/divisor-presentation descent is asserted.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualAnalyticGreenNormInterchange
open PointPair

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance analyticGreenPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  [HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [IsSeparated (complexFibreMap C σ)]
  [SmoothOfRelativeDimension 1 (complexFibreMap C σ)]
  [HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (hne : p ≠ q)
  (N : (complexFibre C σ).Modules)

/-- Every vector on the actual double-kernel determinant line has the same
iterated point-down norm in both orders, under the original source-swap map.
The two twist metrics use the actual analytic Green function. -/
def pointDownNorm_two_order
    (hN : LocallyRankOne N)
    (hMq : LocallyRankOne (middle C σ q N))
    (hMp : LocallyRankOne (middle C σ p N))
    [FiniteDimensional ℂ (pointH C σ N 0)]
    [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    (cNp : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N p.val))
    (cNq : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (z : pointLambda C σ (source C σ p q N)) :=
  ActualPositiveWeightNormInterchange.pointDownNorm_two_order C σ p q hne N
    hN hMq hMp ν hν cNp cNq
    (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q p)
    (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q)
    (complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected q p hne)
    (complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected p q hne.symm)
    (complexFibreMultiplicativeGreen_reciprocity C σ hSmooth P A hConnected q p) z

end ArithCoh.Archimedean.ComplexPointInsertion.ActualAnalyticGreenNormInterchange
