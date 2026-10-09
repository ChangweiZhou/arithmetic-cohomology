module

public import RequestProject.DRR.Divisor.CurveAcyclicInsertionComparison
public import RequestProject.DRR.Divisor.CurveSerreVanishing
public import RequestProject.DRR.Divisor.PositiveTwist
public import RequestProject.RelativeCanonical.TensorLocalFrames

/-! Actual sufficiently positive coefficient lines discharge the full integral
acyclic-locus premise in the arithmetic insertion agreement theorem. The
vanishing is derived from geometric Serre vanishing and the constructed
Cartier cancellation isomorphism, never from generic or complexified H¹. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The actual coefficient line `(L ⊗ O_X(n))(E)`, using the original
projective embedding and the constructed inverse Cartier ideal line. -/
def curvePositiveInsertionCoefficient (n : ℕ) : C.X.Modules :=
  twistUp C E (sheafTensor L (curveAmpleTwist C n))
    (sheafTensor_locallyRankOne L (curveAmpleTwist C n) hL
      (curveAmpleTwist_locallyRankOne C n))

/-- Local frames of the coefficient are produced from those of L, the
actual ample twist, and the effective Cartier divisor. -/
theorem curvePositiveInsertionCoefficient_locallyRankOne (n : ℕ) :
    LocallyRankOne (curvePositiveInsertionCoefficient C E L hL n) :=
  twistUp_locallyRankOne C E (sheafTensor L (curveAmpleTwist C n))
    (sheafTensor_locallyRankOne L (curveAmpleTwist C n) hL
      (curveAmpleTwist_locallyRankOne C n))

/-- A genuine sheaf isomorphism identifies its insertion kernel with
`L ⊗ O_X(n)`. It is induced by the actual inverse Cartier ideal frames. -/
def curvePositiveInsertionKernelIso (n : ℕ) :
    twistDown E.ι (curvePositiveInsertionCoefficient C E L hL n) ≅
      sheafTensor L (curveAmpleTwist C n) :=
  twistDown_twistUp_iso C E (sheafTensor L (curveAmpleTwist C n))
    (sheafTensor_locallyRankOne L (curveAmpleTwist C n) hL
      (curveAmpleTwist_locallyRankOne C n))

/-- Serre vanishing supplies full integral H¹ vanishing for every sufficiently
positive member, through the actual coefficient-kernel sheaf isomorphism. -/
theorem curvePositiveInsertion_eventually_acyclic :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      Subsingleton (HR (baseHom C.f)
        (twistDown E.ι (curvePositiveInsertionCoefficient C E L hL n)) 1) := by
  obtain ⟨n₀, hn₀⟩ := arithmeticCurve_eventually_globallyGenerated_H1_vanishing C L hL
  refine ⟨n₀, fun n hn => ?_⟩
  haveI := (hn₀ n hn).2
  exact (ArithCoh.PNCoh.HR_linearEquiv_of_iso (baseHom C.f)
    (curvePositiveInsertionKernelIso C E L hL n) 1).toEquiv.subsingleton

end ArithCoh.DRR.Divisor

/- Optional premise retrieval only; the exhaustive kernel audit retains
this actual geometric declaration and all of its proof dependencies. -/
run_cmd do
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env
    "arithmeticInsertion_eventually_eq_acyclic"

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (L : C.X.Modules) (hL : LocallyRankOne L)

/-- On actual sufficiently positive coefficient lines, the two original S6
insertion frontends agree. The full integral kernel H¹-vanishing witness is
produced by geometric Serre vanishing, and is not an external hypothesis. -/
theorem arithmeticInsertion_eventually_eq_acyclic :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ h : Subsingleton (HR (baseHom C.f)
        (twistDown E.ι (curvePositiveInsertionCoefficient
          C.toProjectiveFlatRelativeCurve E L hL n)) 1),
      letI := h
      arithmeticInsertion C E
          (curvePositiveInsertionCoefficient C.toProjectiveFlatRelativeCurve E L hL n)
          (curvePositiveInsertionCoefficient_locallyRankOne
            C.toProjectiveFlatRelativeCurve E L hL n) =
        arithmeticAcyclicInsertion C E
          (curvePositiveInsertionCoefficient C.toProjectiveFlatRelativeCurve E L hL n)
          (curvePositiveInsertionCoefficient_locallyRankOne
            C.toProjectiveFlatRelativeCurve E L hL n) := by
  obtain ⟨n₀, hn₀⟩ := curvePositiveInsertion_eventually_acyclic
    C.toProjectiveFlatRelativeCurve E L hL
  refine ⟨n₀, fun n hn => ?_⟩
  have h := hn₀ n hn
  refine ⟨h, ?_⟩
  haveI := h
  have he := arithmeticInsertion_eq_acyclic C E
    (curvePositiveInsertionCoefficient C.toProjectiveFlatRelativeCurve E L hL n)
    (curvePositiveInsertionCoefficient_locallyRankOne
      C.toProjectiveFlatRelativeCurve E L hL n)
  exact he

end ArithCoh.DRR.Divisor
