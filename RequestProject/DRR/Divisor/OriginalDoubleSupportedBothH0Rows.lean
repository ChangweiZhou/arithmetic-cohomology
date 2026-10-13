module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedS6Determinant

/-!
# BOTH exact original global H0 supported quotient filtrations

The first original global H0 exact row was constructed using the true
O_X-sheaf ShortExact E/F filtration and the existing R-linear Ext long
exact sequence. The other original short exact sheaf filtration is
already present on the SAME total quotient Q_{E,F}(N), transported
through the true geometric cokernel-swap isomorphism.

This module applies the SAME exact functor and the SAME cohomological
long exact sequence to that second original sequence, yielding:

  0 → H0(Q_F(N(-E))) → H0(Q_{E,F}(N)) → H0(Q_E(N)) → 0.

The two actual H0 exact rows have exactly the SAME middle
O_K-module, not two independently constructed finite models. The four
maps are induced by the original supported sheaf maps and therefore
agree with the unchanged S6 source maps through the previously
established H0 naturality theorems.

All finite-flat endpoint projectivity and the finite projectivity of
the common middle H0 are inherited from the original geometry.
The determinant comparison and Koszul sign remain separate tasks.

Uncompiled source candidates, no kernel/axiom audit executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.TwistGeneration ArithCoh.DRR.InsertionMaps

local instance bothH0HasSheafify {D : Type} [Category D]
    (J : GrothendieckTopology D) : HasSheafify J AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := J) (D := AddCommGrpCat.{0})
local instance bothH0HasWeakSheafify {D : Type} [Category D]
    (J : GrothendieckTopology D) : HasWeakSheafify J AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance bothH0AbGrothendieck :
    IsGrothendieckAbelian.{0} AddCommGrpCat.{0} :=
  IsGrothendieckAbelian.of_equivalence
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (ULift.ringEquiv (R := ℤ))).symm.trans
        (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence)
local instance bothH0HasExt (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  inferInstance

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The SECOND original supported ShortExact under the exact
underlying-abelian-sheaf functor, still with the SAME literal middle
global quotient Q_{E,F}(N). -/
def originalDoubleOtherSupportedAbelianShortComplex
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ShortComplex (Sheaf (Opens.grothendieckTopology C.X)
      AddCommGrpCat.{0}) :=
  (originalDoubleSupportedOtherShortComplex C E F N hN).map
    (moduleSheafToAb C.X)

/-- The exact forgetful functor preserves the second original
supported global ShortExact sequence, not merely the first one. -/
theorem originalDoubleOtherSupportedAbelianShortExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleOtherSupportedAbelianShortComplex
      C E F N hN).ShortExact :=
  (originalDoubleSupportedOtherShortExact C E F N hN).map_of_exact
    (moduleSheafToAb C.X)

/-- Original base-scalar commutativity for the opposite supported
INJECTION from the actual F-supported quotient of N(-E). -/
theorem originalDoubleOtherSupportedAbelian_first_baseComm
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (r : 𝓞 K) :
    (baseAction (baseHom C.f)
      (restrictQuot F.ι (twistDown E.ι N))).act r ≫
      (originalDoubleOtherSupportedAbelianShortComplex C E F N hN).f =
      (originalDoubleOtherSupportedAbelianShortComplex C E F N hN).f ≫
        (baseAction (baseHom C.f)
          (originalDoubleSupportedQuotient C E F N)).act r :=
  module_baseAct_naturality (baseHom C.f)
    (originalOtherInnerSupportToDoubleQuotient C E F N hN) r

/-- Original base-scalar commutativity for the opposite
supported PROJECTION into the actual E-supported quotient of N. -/
theorem originalDoubleOtherSupportedAbelian_last_baseComm
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (r : 𝓞 K) :
    (baseAction (baseHom C.f)
      (originalDoubleSupportedQuotient C E F N)).act r ≫
      (originalDoubleOtherSupportedAbelianShortComplex C E F N hN).g =
      (originalDoubleOtherSupportedAbelianShortComplex C E F N hN).g ≫
        (baseAction (baseHom C.f) (restrictQuot E.ι N)).act r :=
  module_baseAct_naturality (baseHom C.f)
    (originalDoubleSupportedQuotientToFirst C E F N hN) r

/-- The O_K-linear exact H0 row from the SECOND original
finite-flat Cartier supported filtration, with literally the
SAME middle total quotient cohomology module as the first. -/
def originalDoubleOtherSupportedH0Row
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExactRow (𝓞 K)
      (HR (baseHom C.f)
        (restrictQuot F.ι (twistDown E.ι N)) 0)
      (HR (baseHom C.f)
        (originalDoubleSupportedQuotient C E F N) 0)
      (HR (baseHom C.f) (restrictQuot E.ι N) 0) := by
  let ρA := baseAction (baseHom C.f)
    (restrictQuot F.ι (twistDown E.ι N))
  let ρQ := baseAction (baseHom C.f)
    (originalDoubleSupportedQuotient C E F N)
  let ρB := baseAction (baseHom C.f) (restrictQuot E.ι N)
  haveI : Subsingleton (RH ρA 1 ⊤) :=
    originalInnerSupportedH1_subsingleton C F E N hN
  exact supportedH0ExactRowOfAcyclicFirst
    (originalDoubleOtherSupportedAbelianShortExact C E F N hN)
    ρA ρQ ρB
    (originalDoubleOtherSupportedAbelian_first_baseComm C E F N hN)
    (originalDoubleOtherSupportedAbelian_last_baseComm C E F N hN)
    ⊤

/-- The second H0-row injection is the SAME original
cohomology map whose original S6 H0 naturality was proved. -/
theorem originalDoubleOtherSupportedH0Row_i
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleOtherSupportedH0Row C E F N hN).i =
      cohomologyLinearMap (baseHom C.f)
        (originalOtherInnerSupportToDoubleQuotient C E F N hN) 0 := rfl

/-- The second H0-row projection is literally the original
cohomological E-supported restriction from the SAME total quotient. -/
theorem originalDoubleOtherSupportedH0Row_q
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleOtherSupportedH0Row C E F N hN).q =
      cohomologyLinearMap (baseHom C.f)
        (originalDoubleSupportedQuotientToFirst C E F N hN) 0 := rfl

end ArithCoh.DRR.Divisor
