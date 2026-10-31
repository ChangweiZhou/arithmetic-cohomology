module

public import RequestProject.DRR.Divisor.OriginalTwoOrderFiniteTowerComparison
public import RequestProject.DRR.Divisor.OriginalTwoStageStrictKernelComparison
public import RequestProject.DRR.Divisor.OriginalFiniteSplitTotalRow

/-!
# R29: STRICT finite two-order kernel square and its induced total quotient map

R28 proved that the two original E/F and F/E total quotient projections
are compatible with the forced integral chosen-coordinate transition
on the image of the TRUE ambient S6 H0 map. Cancellation outside that
image is forbidden: its cokernel is controlled by the original
Snake connecting map into H1 of the double kernel.

To reach the omitted classes, we work in the ACTUAL FINITE PROJECTIVE
TWO-TERM COMPLEXES, not the possibly nonprojective raw Cech cochains.
The E/F and F/E towers already have a genuine chain homotopy between
their double-Cartier finite kernel inclusion routes (R24).

The common ORIGINAL source E/F kernel injection has IDENTITY
degree-one component. The already constructed R27
`TwoTermHom.strictifyByHomotopy_kernel` therefore corrects the
two-order ambient projective-model comparison by that relative
homotopy, producing a true finite-projective chain map whose
square with the ORIGINAL double-kernel source comparison commutes
STRICTLY IN BOTH DEGREES, not merely on H0.

As both R26 total quotient `ExactRow`s are surjective,
the strict map induces one actual O_K-linear map on their full
degree-zero total-supported quotient modules. It is determined by
the original E/F exact row section and is proved to satisfy the
FULL DEGREE-ZERO QUOTIENT SQUARE. This is stronger than the previous
R28 image-of-H0 result and uses no H1(N)=0 assumption.

The induced finite quotient map is *not yet identified* with the
forced correction-coordinate transition from R28 on all classes:
the possible difference factors through the original connecting
H1 obstruction. We do not assert that difference vanishes.

All new Lean declarations are UNCOMPILED SOURCE CANDIDATES.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Actual E/F→F/E finite projective ambient comparison, corrected
by the PREEXISTING original double-kernel-relative homotopy.
Its source and target retain their actual nonacyclic differentials. -/
def originalTwoOrderStrictAmbientFiniteComparison
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (originalTwoStageAmbientFiniteModel C E F N hN).d
      (originalTwoStageAmbientFiniteModel C F E N hN).d :=
  (originalTwoOrderAmbientFiniteComparison C E F N hN).strictifyByHomotopy
    (originalTwoOrderFiniteKernelSquareHomotopy C E F N hN).some.h

/-- Strictification is an ACTUAL original integral chain homotopy,
so H0 and H1, including torsion, are preserved. -/
def originalTwoOrderStrictAmbientFiniteComparison_homotopy
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHomotopy
      (originalTwoOrderAmbientFiniteComparison C E F N hN)
      (originalTwoOrderStrictAmbientFiniteComparison C E F N hN) :=
  (originalTwoOrderAmbientFiniteComparison C E F N hN)
    |>.strictifyByHomotopy_homotopy
      (originalTwoOrderFiniteKernelSquareHomotopy C E F N hN).some.h

/-- The correction has the same full integral H0/H1 quasi-isomorphism
as the original finite-model comparison, without any ambient H1 vanishing. -/
theorem originalTwoOrderStrictAmbientFiniteComparison_isQuasiIso
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IsQuasiIso
      (originalTwoOrderStrictAmbientFiniteComparison C E F N hN) :=
  IsQuasiIso.of_homotopy
    (originalTwoOrderStrictAmbientFiniteComparison_homotopy C E F N hN)
    (originalTwoOrderAmbientFiniteComparison_isQuasiIso C E F N hN)

/-- CRITICAL: the ORIGINAL finite kernel inclusion square of the
two independently chosen double-Cartier models is STRICT
in degree ZERO and ONE after correcting by the relative homotopy.
The source side is the genuine original E/F kernel model swap. -/
theorem originalTwoOrderStrictAmbientFiniteComparison_kernelSquare
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoOrderStrictAmbientFiniteComparison C E F N hN).comp
      (originalTwoStageFiniteCompositeInjection C E F N hN) =
    (originalTwoStageFiniteCompositeInjection C F E N hN).comp
      (originalTwoOrderKernelFiniteComparison C E F N hN) := by
  let i := originalTwoStageFiniteCompositeInjection C E F N hN
  let j := originalTwoStageFiniteCompositeInjection C F E N hN
  let u := originalTwoOrderAmbientFiniteComparison C E F N hN
  let v := originalTwoOrderKernelFiniteComparison C E F N hN
  let H := (originalTwoOrderFiniteKernelSquareHomotopy
    C E F N hN).some
  have hi : i.f1 = LinearMap.id := rfl
  exact TwoTermHom.strictifyByHomotopy_kernel i (j.comp v) u hi H

/-- The genuine induced quotient-coordinate map of the STRICT
original E/F→F/E finite comparison, evaluated using the
actual R26 integral short-exact total row section.

Unlike the R28 forced geometric transition, this map is determined
on ALL quotient coordinates by the FULL finite degree-zero map. -/
def originalTwoOrderStrictSplitQuotientMap
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermH0 (commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N)) →ₗ[𝓞 K]
    TwoTermH0 (commonCechTruncation C
      (originalDoubleSupportedQuotient C F E N)) := by
  haveI := originalDoubleSupportedS6H0_projective C E F N hN
  let rowEF := originalFiniteStageTotalRow0 C E F N hN
  let rowFE := originalFiniteStageTotalRow0 C F E N hN
  exact rowFE.q ∘ₗ
    (originalTwoOrderStrictAmbientFiniteComparison C E F N hN).f0 ∘ₗ
      (rowEF.chooseSection).1

/-- The finite original two-order comparison carries the TRUE
double-kernel degree-zero inclusion into the opposite kernel.
Consequently the opposite total quotient map annihilates it. -/
theorem originalTwoOrderStrictFiniteQuotient_kernel_zero
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalFiniteStageTotalRow0 C F E N hN).q ∘ₗ
      (originalTwoOrderStrictAmbientFiniteComparison C E F N hN).f0 ∘ₗ
      (originalFiniteStageTotalRow0 C E F N hN).i = 0 := by
  have hh := originalTwoOrderStrictAmbientFiniteComparison_kernelSquare
    C E F N hN
  apply LinearMap.ext
  intro a
  have h0 := congrArg (fun f : TwoTermHom
    (originalTwoStageKernelFiniteModel C E F N hN).d
    (originalTwoStageAmbientFiniteModel C F E N hN).d => f.f0 a) hh
  change
    (originalTwoOrderStrictAmbientFiniteComparison C E F N hN).f0
      ((originalFiniteStageTotalRow0 C E F N hN).i a) =
    (originalFiniteStageTotalRow0 C F E N hN).i
      ((originalTwoOrderKernelFiniteComparison C E F N hN).f0 a) at h0
  change
    (originalFiniteStageTotalRow0 C F E N hN).q
      ((originalTwoOrderStrictAmbientFiniteComparison C E F N hN).f0
        ((originalFiniteStageTotalRow0 C E F N hN).i a)) = 0
  rw [h0]
  exact (originalFiniteStageTotalRow0 C F E N hN).exact.apply_apply_eq_zero _

/-- The induced finite quotient map is the ACTUAL quotient of the
STRICT original two-order projective model comparison:
a FULL DEGREE-ZERO O_K-linear commutative square, not just a
statement on global H0 cycles or after scalar extension.

It uses the original total ExactRow split only to prove existence;
the map is uniquely determined by the surjective quotient arrow. -/
theorem originalTwoOrderStrictSplitQuotientMap_square
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoOrderStrictSplitQuotientMap C E F N hN) ∘ₗ
      (originalFiniteStageTotalRow0 C E F N hN).q =
    (originalFiniteStageTotalRow0 C F E N hN).q ∘ₗ
      (originalTwoOrderStrictAmbientFiniteComparison C E F N hN).f0 := by
  haveI := originalDoubleSupportedS6H0_projective C E F N hN
  let row := originalFiniteStageTotalRow0 C E F N hN
  let σ := row.chooseSection
  let g := (originalFiniteStageTotalRow0 C F E N hN).q ∘ₗ
    (originalTwoOrderStrictAmbientFiniteComparison C E F N hN).f0
  have hz : ∀ a, g (row.i a) = 0 := by
    intro a
    exact LinearMap.congr_fun
      (originalTwoOrderStrictFiniteQuotient_kernel_zero C E F N hN) a
  apply LinearMap.ext
  intro x
  let z := (row.split σ).symm x
  have hx : row.split σ z = x := (row.split σ).apply_symm_apply x
  have hq : z.2 = row.q x := row.split_symm_snd σ x
  calc
    (originalTwoOrderStrictSplitQuotientMap C E F N hN) (row.q x) =
      g (σ.1 (row.q x)) := rfl
    _ = g (σ.1 z.2) := by rw [hq]
    _ = g (row.i z.1 + σ.1 z.2) := by
      rw [map_add, hz, zero_add]
    _ = g x := by rw [hx]

end ArithCoh.DRR.Divisor
