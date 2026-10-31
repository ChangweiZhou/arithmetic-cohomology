module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedShortExactCore
public import RequestProject.TwistGeneration.ModuleSheafBaseMapCore

/-! The exact original supported quotient sequence under the original abelian-sheaf functor and canonical base-ring action. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.TwistGeneration
namespace ArithCoh.DRR.Divisor
variable {K : Type} [Field K] [NumberField K]

/-- The original global double-supported sheaf short complex, with
exactness preserved by the ALREADY CONSTRUCTED module-sheaf-to-abelian-
sheaf exact functor. All three are literally the original sheaves
under the canonical functor; no alternate Čech model appears. -/
def originalDoubleSupportedAbelianShortComplex
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ShortComplex
      (Sheaf (Opens.grothendieckTopology C.X) AddCommGrpCat.{0}) :=
  (originalDoubleSupportedShortComplex C E F N hN).map
    (moduleSheafToAb C.X)

/-- The ORIGINAL sequence remains short exact after forgetting from
module sheaves to abelian sheaves. This is Mathlib's genuine exact
functor theorem, not an assumed cohomological exactness statement. -/
theorem originalDoubleSupportedAbelianShortExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleSupportedAbelianShortComplex C E F N hN).ShortExact :=
  (originalDoubleSupportedShortExact C E F N hN).map_of_exact
    (moduleSheafToAb C.X)

/-- The first arrow is R-linear on the ORIGINAL base-action sheaves.
It is induced by the actual Cartier-supported inclusion. -/
theorem originalDoubleSupportedAbelian_first_baseComm
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (r : 𝓞 K) :
    (baseAction (baseHom C.f)
      (restrictQuot E.ι (twistDown F.ι N))).act r ≫
      (originalDoubleSupportedAbelianShortComplex C E F N hN).f =
      (originalDoubleSupportedAbelianShortComplex C E F N hN).f ≫
        (baseAction (baseHom C.f)
          (originalDoubleSupportedQuotient C E F N)).act r :=
  module_baseAct_naturality (baseHom C.f)
    (originalInnerSupportToDoubleQuotient C E F N hN) r

/-- The last arrow is R-linear on the ORIGINAL base-action sheaves.
It is induced by the genuine total-quotient-to-F restriction. -/
theorem originalDoubleSupportedAbelian_last_baseComm
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (r : 𝓞 K) :
    (baseAction (baseHom C.f)
      (originalDoubleSupportedQuotient C E F N)).act r ≫
      (originalDoubleSupportedAbelianShortComplex C E F N hN).g =
      (originalDoubleSupportedAbelianShortComplex C E F N hN).g ≫
        (baseAction (baseHom C.f) (restrictQuot F.ι N)).act r :=
  module_baseAct_naturality (baseHom C.f)
    (originalDoubleSupportedQuotientToLast C E F N) r

end ArithCoh.DRR.Divisor
