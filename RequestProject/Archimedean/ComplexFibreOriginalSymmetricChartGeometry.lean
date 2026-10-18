import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleSwapCartesian
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricInvariantQuadratic
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Restrict

/-!
# Original curve chart geometry for the symmetric-square quotient

Unlike the abstract affine-line model, the construction below uses an
ACTUAL affine open U of the original complex fibre X. Let i_U:U→X be
its true scheme open immersion, and f:X→Spec ℂ the actual curve map.

The genuine relative Cartesian square B_U=U×_{Spec ℂ}U carries a
tautological morphism j_U:B_U→B=X×_{Spec ℂ}X. Both its projections are
the original scheme maps. The ORIGINAL transposition on B restricts
along j_U to the TRUE factor-exchange involution on B_U. This produces
the geometric commuting square j_U∘τ_U=τ_B∘j_U, not an identification
of U with an affine line or a synthetic quadratic ring.

The further work is to prove the true B_U is affine, explicitly
identify its invariant coordinate subring and glue these charts,
including a proof that suitable charts cover the whole ordered base.
These are NOT inferred here.

Uncompiled Lean source candidate U; no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- Genuine affine-open SCHEME of the original curve, not Spec ℂ[x]. -/
abbrev complexFibreOriginalSymmetricChartCurve : Scheme :=
  U.1.toScheme

/-- Original open immersion U→X_ℂ. -/
def complexFibreOriginalSymmetricChartCurveInclusion :
    complexFibreOriginalSymmetricChartCurve C σ U ⟶
      complexFibre C σ :=
  U.1.ι

/-- Original affine-chart structure morphism to Spec ℂ. -/
def complexFibreOriginalSymmetricChartCurveToBase :
    complexFibreOriginalSymmetricChartCurve C σ U ⟶
      Spec (CommRingCat.of ℂ) :=
  complexFibreOriginalSymmetricChartCurveInclusion C σ U ≫
    complexFibreMap C σ

/-- The TRUE scheme-theoretic square of the original affine curve chart. -/
abbrev complexFibreOriginalSymmetricOrderedChart : Scheme :=
  pullback
    (complexFibreOriginalSymmetricChartCurveToBase C σ U)
    (complexFibreOriginalSymmetricChartCurveToBase C σ U)

/-- The first actual chart-coordinate projection. -/
def complexFibreOriginalSymmetricOrderedChartFirst :
    complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      complexFibreOriginalSymmetricChartCurve C σ U :=
  pullback.fst
    (complexFibreOriginalSymmetricChartCurveToBase C σ U)
    (complexFibreOriginalSymmetricChartCurveToBase C σ U)

/-- The second actual chart-coordinate projection. -/
def complexFibreOriginalSymmetricOrderedChartSecond :
    complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      complexFibreOriginalSymmetricChartCurve C σ U :=
  pullback.snd
    (complexFibreOriginalSymmetricChartCurveToBase C σ U)
    (complexFibreOriginalSymmetricChartCurveToBase C σ U)

/-- The true chart inclusion U×U→X×X, obtained by universal properties
of the ACTUAL original complex-scheme fibre products. -/
def complexFibreOriginalSymmetricOrderedChartToPair :
    complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      complexFibreOriginalOrderedPairBase C σ :=
  pullback.lift
    (complexFibreOriginalSymmetricOrderedChartFirst C σ U ≫
      complexFibreOriginalSymmetricChartCurveInclusion C σ U)
    (complexFibreOriginalSymmetricOrderedChartSecond C σ U ≫
      complexFibreOriginalSymmetricChartCurveInclusion C σ U)
    (by
      simpa only [Category.assoc,
        complexFibreOriginalSymmetricChartCurveToBase] using
        (pullback.condition
          (f := complexFibreOriginalSymmetricChartCurveToBase C σ U)
          (g := complexFibreOriginalSymmetricChartCurveToBase C σ U)))

theorem complexFibreOriginalSymmetricOrderedChartToPair_first :
    complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫
      complexFibreOriginalOrderedFirst C σ =
    complexFibreOriginalSymmetricOrderedChartFirst C σ U ≫
      complexFibreOriginalSymmetricChartCurveInclusion C σ U :=
  pullback.lift_fst _ _ _

theorem complexFibreOriginalSymmetricOrderedChartToPair_second :
    complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫
      complexFibreOriginalOrderedSecond C σ =
    complexFibreOriginalSymmetricOrderedChartSecond C σ U ≫
      complexFibreOriginalSymmetricChartCurveInclusion C σ U :=
  pullback.lift_snd _ _ _

/-- Swap on the TRUE original U×U chart, not on a chosen coordinate ring. -/
def complexFibreOriginalSymmetricOrderedChartSwap :
    complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      complexFibreOriginalSymmetricOrderedChart C σ U :=
  pullback.lift
    (complexFibreOriginalSymmetricOrderedChartSecond C σ U)
    (complexFibreOriginalSymmetricOrderedChartFirst C σ U)
    pullback.condition.symm

theorem complexFibreOriginalSymmetricOrderedChartSwap_first :
    complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫
      complexFibreOriginalSymmetricOrderedChartFirst C σ U =
    complexFibreOriginalSymmetricOrderedChartSecond C σ U :=
  pullback.lift_fst _ _ _

theorem complexFibreOriginalSymmetricOrderedChartSwap_second :
    complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫
      complexFibreOriginalSymmetricOrderedChartSecond C σ U =
    complexFibreOriginalSymmetricOrderedChartFirst C σ U :=
  pullback.lift_snd _ _ _

/-- The real original chart exchange is an INVOLUTION of schemes. -/
theorem complexFibreOriginalSymmetricOrderedChartSwap_involutive :
    complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫
      complexFibreOriginalSymmetricOrderedChartSwap C σ U =
    𝟙 (complexFibreOriginalSymmetricOrderedChart C σ U) := by
  apply pullback.hom_ext
  · simp [complexFibreOriginalSymmetricOrderedChartSwap,
      complexFibreOriginalSymmetricOrderedChartFirst,
      complexFibreOriginalSymmetricOrderedChartSecond]
  · simp [complexFibreOriginalSymmetricOrderedChartSwap,
      complexFibreOriginalSymmetricOrderedChartFirst,
      complexFibreOriginalSymmetricOrderedChartSecond]

/-- The ORIGINAL ordered-pair involution restricts along the ACTUAL
chart morphism. No coordinate identification is assumed. -/
theorem complexFibreOriginalSymmetricOrderedChartSwap_natural :
    complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫
      complexFibreOriginalSymmetricOrderedChartToPair C σ U =
    complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫
      complexFibreOriginalOrderedPairSwap C σ := by
  apply pullback.hom_ext
  · calc
      (complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫
          complexFibreOriginalSymmetricOrderedChartToPair C σ U) ≫
          complexFibreOriginalOrderedFirst C σ =
        (complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫
          complexFibreOriginalSymmetricOrderedChartFirst C σ U) ≫
          complexFibreOriginalSymmetricChartCurveInclusion C σ U := by
            rw [Category.assoc,
              complexFibreOriginalSymmetricOrderedChartToPair_first,
              ← Category.assoc]
      _ = complexFibreOriginalSymmetricOrderedChartSecond C σ U ≫
          complexFibreOriginalSymmetricChartCurveInclusion C σ U := by
            rw [complexFibreOriginalSymmetricOrderedChartSwap_first]
      _ =
        (complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫
          complexFibreOriginalOrderedPairSwap C σ) ≫
          complexFibreOriginalOrderedFirst C σ := by
            rw [Category.assoc, complexFibreOriginalOrderedPairSwap_first,
              complexFibreOriginalSymmetricOrderedChartToPair_second]
  · calc
      (complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫
          complexFibreOriginalSymmetricOrderedChartToPair C σ U) ≫
          complexFibreOriginalOrderedSecond C σ =
        (complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫
          complexFibreOriginalSymmetricOrderedChartSecond C σ U) ≫
          complexFibreOriginalSymmetricChartCurveInclusion C σ U := by
            rw [Category.assoc,
              complexFibreOriginalSymmetricOrderedChartToPair_second,
              ← Category.assoc]
      _ = complexFibreOriginalSymmetricOrderedChartFirst C σ U ≫
          complexFibreOriginalSymmetricChartCurveInclusion C σ U := by
            rw [complexFibreOriginalSymmetricOrderedChartSwap_second]
      _ =
        (complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫
          complexFibreOriginalOrderedPairSwap C σ) ≫
          complexFibreOriginalOrderedSecond C σ := by
            rw [Category.assoc, complexFibreOriginalOrderedPairSwap_second,
              complexFibreOriginalSymmetricOrderedChartToPair_first]

end ArithCoh.Archimedean
