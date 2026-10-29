import RequestProject.SerreLambda.CommonCechFiniteModel
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! The represented derived objects of the SAME actual arithmetic finite
model and full ambient Cech complex. The isomorphism is the localization of
the actual model-to-full chain map, not a map reconstructed from abstract
cohomology isomorphisms. This specifies a Cech realization; identifying a
separately chosen derived-global-sections functor and its normalized
geometric determinant/coherence remains a separate consumer obligation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.PNCoh
namespace ArithCoh.Deligne
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)

local instance : HasDerivedCategory (ModuleCat.{0} (𝓞 K)) :=
  HasDerivedCategory.standard _

/-- The literal full integer-graded ambient Cech realization. -/
abbrev arithmeticCechDerivedObject :=
  DerivedCategory.Q.obj (sheafCechComplexZ
    (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
    (pnSys (𝓞 K) C.dimension))

/-- The literal same native finite-projective model in integer degrees. -/
abbrev arithmeticFiniteDerivedObject (hL : LocallyRankOne L) :=
  DerivedCategory.Q.obj
    ((twoTermCochain (commonCechFiniteModel C L hL).d).extend ComplexShape.embeddingUpNat)

/-- No cohomology-matching choice intervenes: localize the actual checked
model-to-full chain map, whose quasi-isomorphism holds in every degree. -/
def arithmeticFiniteToCechDerivedIso (hL : LocallyRankOne L) :
    arithmeticFiniteDerivedObject C L hL ≅ arithmeticCechDerivedObject C L := by
  letI := commonCechModelToFullZ_quasiIso C L hL (commonCechFiniteModel C L hL)
  exact asIso (DerivedCategory.Q.map
    (commonCechModelToFullZ C L (commonCechFiniteModel C L hL)))

/-- The derived isomorphism has exactly the specified actual chain map as hom. -/
theorem arithmeticFiniteToCechDerivedIso_hom (hL : LocallyRankOne L) :
    (arithmeticFiniteToCechDerivedIso C L hL).hom =
      DerivedCategory.Q.map
        (commonCechModelToFullZ C L (commonCechFiniteModel C L hL)) := rfl

end ArithCoh.Deligne
