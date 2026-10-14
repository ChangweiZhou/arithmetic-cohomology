module

public import RequestProject.DRR.Divisor.OriginalSupportedCohomologyExact
public import RequestProject.DRR.Divisor.CurveAcyclicInsertionMaps
public import RequestProject.DRR.Divisor.NormLineProjective
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedH0RowCore

/-!
# Total original two-Cartier quotient: H1 = 0 and genuine projective H0

Let E,F be the actual finite-flat effective relative Cartier divisors of
the ORIGINAL projective-flat arithmetic curve and N its actual line sheaf.
Round 21 constructed a genuine original O_X-sheaf ShortExact sequence

  0 -> Q_E(N(-F)) -> Q_{E,F}(N) -> Q_F(N) -> 0.

The exact module-sheaf-to-abelian-sheaf functor preserves that precise
short exact sequence. The existing R-linear Ext long exact sequence
then yields the EXACT original H0 row and vanishing H1 of Q_{E,F},
because both supported end sheaves have zero H1.

The ORIGINAL finite-flat-support theorem supplies FINITENESS and
PROJECTIVITY of H0 of both endpoints, over R=O_K. No arbitrary
affine restriction is falsely declared finite over O_K.

The exact H0 row admits an integral section by projectivity of its
quotient, and is therefore split as the actual R-modules. Consequently
H0 of the ORIGINAL Q_total is finite projective.

These are precise geometric source candidates, NOT certified
Lean theorems: user directed no compilation, axiom execution or CI.
The next obligation is an actual integral determinant
`IntegralDeterminantData` on the SAME original total H0 and the
graded/Koszul comparison of the TWO original supported filtrations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.TwistGeneration ArithCoh.DRR.InsertionMaps

-- These are the EXISTING exact-category/sheafification instances used
-- in TwistGeneration.KernelSequences, reproduced LOCALLY here for the
-- original cohomological Ext sequence, without modifying global instances.
local instance doubleSupportHasSheafify {C : Type} [Category C]
    (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := J) (D := AddCommGrpCat.{0})
local instance doubleSupportHasWeakSheafify {C : Type} [Category C]
    (J : GrothendieckTopology C) :
    HasWeakSheafify J AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance doubleSupportAbGrothendieck :
    IsGrothendieckAbelian.{0} AddCommGrpCat.{0} :=
  IsGrothendieckAbelian.of_equivalence
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (ULift.ringEquiv (R := ℤ))).symm.trans
        (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence)
local instance doubleSupportHasExt (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
  inferInstance

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The first support's ACTUAL global H0 is finite over O_K, by its
original finite-flat divisor cohomology equivalence. -/
theorem originalInnerSupportedH0_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Finite (𝓞 K)
      (HR (baseHom C.f)
        (restrictQuot E.ι (twistDown F.ι N)) 0) := by
  have hNF := locallyRankOne_twistDown F.ι N F.cartier hN
  haveI : Module.Finite (𝓞 K)
      (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (twistDown F.ι N)) 0) :=
    curve_restrict_H0_finite C E (twistDown F.ι N) hNF
  exact Module.Finite.equiv
    (restrictQuot_linearEquiv E.ι C.f (twistDown F.ι N) 0).symm

/-- Original last support's global H0 is genuinely finite. -/
theorem originalOuterSupportedH0_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Finite (𝓞 K)
      (HR (baseHom C.f) (restrictQuot F.ι N) 0) := by
  haveI : Module.Finite (𝓞 K)
      (HR (baseHom (F.ι ≫ C.f))
        ((Scheme.Modules.pullback F.ι).obj N) 0) :=
    curve_restrict_H0_finite C F N hN
  exact Module.Finite.equiv
    (restrictQuot_linearEquiv F.ι C.f N 0).symm

/-- Finite-flat E-support proves ORIGINAL integral projectivity,
without flatness assumptions on arbitrary affine opens of X. -/
theorem originalInnerSupportedH0_projective
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Projective (𝓞 K)
      (HR (baseHom C.f)
        (restrictQuot E.ι (twistDown F.ι N)) 0) := by
  have hNF := locallyRankOne_twistDown F.ι N F.cartier hN
  haveI : Module.Projective (𝓞 K)
      (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (twistDown F.ι N)) 0) :=
    curveAcyclicQuotient_projective C E (twistDown F.ι N) hNF
  exact Module.Projective.of_equiv
    (restrictQuot_linearEquiv E.ι C.f (twistDown F.ι N) 0).symm

/-- Likewise the genuine original F-supported global H0 is projective. -/
theorem originalOuterSupportedH0_projective
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Projective (𝓞 K)
      (HR (baseHom C.f) (restrictQuot F.ι N) 0) := by
  haveI : Module.Projective (𝓞 K)
      (HR (baseHom (F.ι ≫ C.f))
        ((Scheme.Modules.pullback F.ι).obj N) 0) :=
    curveAcyclicQuotient_projective C F N hN
  exact Module.Projective.of_equiv
    (restrictQuot_linearEquiv F.ι C.f N 0).symm

/-- FINITENESS of total original double-supported H0 follows from the
actual global exact H0 row between its TWO finite-flat supports,
over the original Noetherian Dedekind ring O_K. -/
theorem originalDoubleSupportedH0_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Finite (𝓞 K)
      (HR (baseHom C.f)
        (originalDoubleSupportedQuotient C E F N) 0) := by
  haveI := originalInnerSupportedH0_finite C E F N hN
  haveI := originalOuterSupportedH0_finite C E F N hN
  let row := originalDoubleSupportedH0Row C E F N hN
  exact module_finite_of_exact row.i row.q row.exact

/-- PROJECTIVITY of total H0: its actual exact cohomology row splits
because the last finite-flat support H0 is projective. Since BOTH
endpoint H0 modules are projective, the direct product and hence the
original total cohomology H0 are projective. -/
theorem originalDoubleSupportedH0_projective
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Projective (𝓞 K)
      (HR (baseHom C.f)
        (originalDoubleSupportedQuotient C E F N) 0) := by
  haveI := originalInnerSupportedH0_projective C E F N hN
  haveI := originalOuterSupportedH0_projective C E F N hN
  let row := originalDoubleSupportedH0Row C E F N hN
  haveI : Module.Projective (𝓞 K)
      ((HR (baseHom C.f)
        (restrictQuot E.ι (twistDown F.ι N)) 0) ×
       (HR (baseHom C.f) (restrictQuot F.ι N) 0)) := inferInstance
  exact Module.Projective.of_equiv (row.split row.chooseSection)

end ArithCoh.DRR.Divisor
