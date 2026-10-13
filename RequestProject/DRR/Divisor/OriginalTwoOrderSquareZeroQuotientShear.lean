module

public import RequestProject.DRR.Divisor.OriginalTwoOrderConnectingReverseKernelDefect
public import RequestProject.DRR.Divisor.OriginalForcedQuotientConnectingNaturality
public import RequestProject.DRR.Divisor.OriginalTwoOrderSplitTransitionInvolution

/-!
# DRR R30 — the ORIGINAL two-order transition defect is a square-zero shear

We have two genuine integral quotient H0 maps from the E/F original
finite model's total-supported quotient to the opposite F/E one:

  T_strict, the R29 map induced by strictifying the ACTUAL
    finite-projective ambient model comparison over the true
    double-Cartier kernel inclusion;

  T_geom, the R28 FORCED genuine geometric quotient transition
    theta_EF ≫ actual total cokernel swap ≫ theta_FE⁻¹,
    an integral O_K-linear isomorphism.

R29 established the difference Delta=T_strict-T_geom vanishes on
ker(delta_EF), while R30 additionally shows it takes values in
ker(delta_FE) because BOTH true maps preserve the full Snake
connecting class into the integral H1 of the original double kernel.

We now transport Delta back by T_geom⁻¹. The resulting TRUE
original endomorphism of the finite-projective quotient H0 is

     S := T_geom⁻¹ ∘ (T_strict-T_geom).

Its image lies in ker(delta_EF) by geometric boundary naturality
and the fact that the original finite kernel comparison is a
quasi-isomorphism on H1. But S vanishes ON ker(delta_EF)
because the original Delta does. Hence

     S² = 0

as an ACTUAL O_K-linear map on every original quotient cycle,
without assuming H1(N)=0, vanishing of the original connecting
map, or that Delta itself is zero. Thus

     T_strict = T_geom ∘ (id+S).

This is a much stronger and more useful invariant than a
conditional Omega=0 claim. Over the fraction field K of O_K
(characteristic zero), a square-zero endomorphism is nilpotent,
so the field determinant of (id+S) is 1; the remaining task is
to attach this equality to the SAME integral determinant
lattices and original graded/Koszul insertion convention.

All Lean declarations here are SOURCE candidates, not compiled
or certified, and the full published DRR equality is not asserted.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The forced E/F↔F/E total quotient transition is a genuine
integral LINEAR equivalence also on the H0 of the concentrated
two-term supported quotient models (whose degree-one terms are
zero). This is not an invented scalar or generic-fibre equivalence. -/
def originalTwoOrderForcedConcentratedH0Equiv
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermH0 (ExtensionModel.quotientDifferential
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) ≃ₗ[𝓞 K]
    TwoTermH0 (ExtensionModel.quotientDifferential
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C F E N))) where
  toFun := (originalTwoOrderSplitQuotientConcentratedTransition
    C E F N hN).H0map
  invFun := (originalTwoOrderSplitQuotientConcentratedTransition
    C F E N hN).H0map
  left_inv := by
    intro x
    apply Subtype.ext
    have h := LinearEquiv.congr_fun
      (originalTwoOrderSplitQuotientTransition_involution
        C E F N hN) x.1
    exact h
  right_inv := by
    intro x
    apply Subtype.ext
    have h := LinearEquiv.congr_fun
      (originalTwoOrderSplitQuotientTransition_involution
        C F E N hN) x.1
    exact h
  map_add' := by
    intro x y
    exact map_add
      (originalTwoOrderSplitQuotientConcentratedTransition C E F N hN).H0map x y
  map_smul' := by
    intro r x
    exact map_smul
      (originalTwoOrderSplitQuotientConcentratedTransition C E F N hN).H0map r x

/-- The specific original integral shear from the TRUE
finite E/F total quotient to itself, using the inverse of
the forced original geometric transition. -/
def originalTwoOrderIntegralQuotientShear
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermH0 (ExtensionModel.quotientDifferential
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) →ₗ[𝓞 K]
    TwoTermH0 (ExtensionModel.quotientDifferential
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) :=
  (originalTwoOrderForcedConcentratedH0Equiv C E F N hN).symm.toLinearMap ∘ₗ
    ((originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map -
      (originalTwoOrderSplitQuotientConcentratedTransition
        C E F N hN).H0map)

/-- Original reverse-order Snake boundary kills the TWO transition
discrepancy (R30), so after inverse forced transport it lands in
the FIRST original connecting kernel. This is the actual
integral image containment needed for square-zero shear. -/
theorem originalTwoOrderIntegralQuotientShear_mem_firstKer
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : TwoTermH0 (ExtensionModel.quotientDifferential
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)))) :
    originalTwoOrderIntegralQuotientShear C E F N hN x ∈
      LinearMap.ker
        (originalFiniteStageTotalExact C E F N hN).connecting := by
  let EF := originalFiniteStageTotalExact C E F N hN
  let FE := originalFiniteStageTotalExact C F E N hN
  let ξ := originalTwoOrderKernelFiniteComparison C E F N hN
  let F := originalTwoOrderForcedConcentratedH0Equiv C E F N hN
  let strict := originalTwoOrderStrictSplitQuotientChainMap C E F N hN
  let forced := originalTwoOrderSplitQuotientConcentratedTransition C E F N hN
  let d := strict.H0map - forced.H0map
  let y := originalTwoOrderIntegralQuotientShear C E F N hN x
  have hs := LinearMap.congr_fun
    (originalTwoOrderStrictFiniteTotalConnecting_naturality
      C E F N hN) x
  have hf := LinearMap.congr_fun
    (originalTwoOrderForcedConnecting_naturality
      C E F N hN) x
  have hzero : FE.connecting (d x) = 0 := by
    change FE.connecting (strict.H0map x - forced.H0map x) = 0
    rw [map_sub, hs, hf, sub_self]
  have hF : F y = d x := by
    change F (F.symm (d x)) = d x
    exact F.apply_symm_apply _
  have hn := LinearMap.congr_fun
    (originalTwoOrderForcedConnecting_naturality
      C E F N hN) y
  have hξ : ξ.H1map (EF.connecting y) = 0 := by
    rw [← hn, hF]
    exact hzero
  apply LinearMap.mem_ker.mpr
  apply (originalTwoOrderKernelFiniteComparison_isQuasiIso
    C E F N hN).2.1
  simpa only [map_zero] using hξ

/-- The original quotient shear actually VANISHES on the
genuine first Snake connecting kernel, as an immediate
consequence of the R29 exact obstruction factorization. -/
theorem originalTwoOrderIntegralQuotientShear_vanishes_on_firstKer
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : TwoTermH0 (ExtensionModel.quotientDifferential
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))))
    (hx : x ∈ LinearMap.ker
      (originalFiniteStageTotalExact C E F N hN).connecting) :
    originalTwoOrderIntegralQuotientShear C E F N hN x = 0 := by
  have h := originalTwoOrderTransitionDifference_kills_connectingKernel
    C E F N hN hx
  have hz := LinearMap.mem_ker.mp h
  change
    (originalTwoOrderForcedConcentratedH0Equiv C E F N hN).symm
      (((originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map -
          (originalTwoOrderSplitQuotientConcentratedTransition
            C E F N hN).H0map) x) = 0
  rw [hz, map_zero]

/-- SQUARE-ZERO for the ACTUAL ORIGINAL integer-linear shear
on the finite-projective total Cartier quotient H0.
The connecting image can be NONZERO and non-torsion; the
statement does not impose Ω=0 or destroy any extension class. -/
theorem originalTwoOrderIntegralQuotientShear_square_zero
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoOrderIntegralQuotientShear C E F N hN) ∘ₗ
      (originalTwoOrderIntegralQuotientShear C E F N hN) = 0 := by
  apply LinearMap.ext
  intro x
  exact originalTwoOrderIntegralQuotientShear_vanishes_on_firstKer
    C E F N hN
    (originalTwoOrderIntegralQuotientShear C E F N hN x)
    (originalTwoOrderIntegralQuotientShear_mem_firstKer C E F N hN x)

/-- The ACTUAL original strict finite-projective quotient comparison
is the genuine geometric theta-corrected E/F→F/E
transition followed by a SQUARE-ZERO shear:

      T_strict = T_geom ∘ (id + S).

This is an equality on the FULL integral finite supported
quotient H0, not just on image(H0 ambient) or on the fraction field. -/
theorem originalTwoOrderStrictQuotient_eq_forced_comp_shear
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoOrderStrictSplitQuotientChainMap C E F N hN).H0map =
      (originalTwoOrderForcedConcentratedH0Equiv
        C E F N hN).toLinearMap ∘ₗ
          (LinearMap.id +
            originalTwoOrderIntegralQuotientShear C E F N hN) := by
  apply LinearMap.ext
  intro x
  let F := originalTwoOrderForcedConcentratedH0Equiv C E F N hN
  let strict := (originalTwoOrderStrictSplitQuotientChainMap
    C E F N hN).H0map
  have h : F (originalTwoOrderIntegralQuotientShear C E F N hN x) =
      strict x - F x := by
    change F (F.symm (strict x - F x)) = strict x - F x
    exact F.apply_symm_apply _
  change strict x = F (x + originalTwoOrderIntegralQuotientShear
    C E F N hN x)
  rw [map_add, h]
  abel

end ArithCoh.DRR.Divisor
