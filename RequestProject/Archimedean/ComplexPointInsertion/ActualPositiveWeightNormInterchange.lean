import RequestProject.Archimedean.ComplexPointInsertion.ActualNormalizedOriginalNormProduct
import RequestProject.Archimedean.ComplexPointInsertion.ActualOffSupportTensorMetricProduct
import RequestProject.Archimedean.ComplexPointInsertion.GreenNormProductCancellation

/-!
Two orders of actual point-down norm transport, for the constructed off-support
tensor metrics and symmetric positive scalar weights. All quotient transports
are the original cross maps and the source transport is the original kernel
swap. No metric compatibility premise or quotient-frame choice occurs in the
final proposition. Instantiation by an analytic Green function is separate.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualPositiveWeightNormInterchange
open PointPair ActualSwapCohomology ActualQuotientExteriorSwap
open ActualCrossExteriorFibreCompatibility ActualCrossFibreCompatibility
open ActualOffSupportFibreTensor ComplexPointTotalSwapNaturality

/-- Replace the two real factors without rewriting inside an actual
cohomology expression. -/
theorem transportProductFactors {A B x y x' y' g g' : ℝ}
    (H : (A * x) * y = (B * y') * x')
    (hx : x = x' / g) (hy : y' = y / g') :
    (A * (x' / g)) * y = (B * (y / g')) * x' := by
  rw [← hx, ← hy]
  exact H

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (hne : p ≠ q)
  (N : (complexFibre C σ).Modules)

/-- Reverse exterior transport returns the original quotient vector, so the
original reverse cross inclusion recovers the original untwisted fibre vector. -/
theorem crossExterior_inverse_fibre
    (hN : LocallyRankOne N) (hMp : LocallyRankOne (middle C σ p N))
    (v : TopExterior (pointH C σ (Q2 C σ q N) 0)) :
    fibreCrossMap C σ q p N
        (pointQuotientDetFibreEquiv C σ q (middle C σ p N) hMp
          (topExteriorTransport (crossH0 C σ q p hne.symm N).symm v)) =
      pointQuotientDetFibreEquiv C σ q N hN v := by
  have H := crossExterior_fibre C σ q p hne.symm N hN hMp
    (topExteriorTransport (crossH0 C σ q p hne.symm N).symm v)
  have hi := rankOneTransport_inverse (crossH0 C σ q p hne.symm N)
    (supportedH0PointFibre_finrank_one (complexFibreMap C σ) q.val q.property
      (middle C σ p N) hMp)
    (supportedH0PointFibre_finrank_one (complexFibreMap C σ) q.val q.property N hN) v
  rw [hi] at H
  exact H.symm

variable [IsSeparated (complexFibreMap C σ)]
  [SmoothOfRelativeDimension 1 (complexFibreMap C σ)]

/-- The first twisted quotient factor is its original cross-fibre length
with the reciprocal positive divisor weight. -/
theorem twistQuotient_norm
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N))
    (cNp : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N p.val))
    (g : ℝ) (hg : 0 < g)
    (u : TopExterior (pointH C σ (Q1 C σ p q N) 0)) :
    coreNorm (twistGreenCore C σ p q hne N cNp g hg)
        (pointQuotientDetFibreEquiv C σ p (middle C σ q N) hMq u) =
      coreNorm cNp (pointQuotientDetFibreEquiv C σ p N hN
        (topExteriorTransport (crossH0 C σ p q hne N) u)) / g := by
  rw [twistGreenCore_norm, crossExterior_fibre C σ p q hne N hN hMq u]

/-- The reverse twisted factor uses the inverse original quotient transport;
no assumed comparison of fibre norms is needed. -/
theorem twistQuotient_inverse_norm
    (hN : LocallyRankOne N) (hMp : LocallyRankOne (middle C σ p N))
    (cNq : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (g : ℝ) (hg : 0 < g)
    (v : TopExterior (pointH C σ (Q2 C σ q N) 0)) :
    coreNorm (twistGreenCore C σ q p hne.symm N cNq g hg)
        (pointQuotientDetFibreEquiv C σ q (middle C σ p N) hMp
          (topExteriorTransport (crossH0 C σ q p hne.symm N).symm v)) =
      coreNorm cNq (pointQuotientDetFibreEquiv C σ q N hN v) / g := by
  rw [twistGreenCore_norm, crossExterior_inverse_fibre C σ p q hne N hN hMp v]

variable
  [HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf
    (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]

/-- The literal equality to be proved. The four middle finite instances are
derived from the two ambient seeds. This is a proposition, not comparison data. -/
def positiveWeightNormEquality
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N))
    (hMp : LocallyRankOne (middle C σ p N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (cNp : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N p.val))
    (cNq : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (gpq gqp : ℝ) (hgpq : 0 < gpq) (hgqp : 0 < gqp)
    (z : pointLambda C σ (source C σ p q N)) : Prop :=
  letI := middle_H0_finite C σ q N hN
  letI := middle_H1_finite C σ q N hN
  letI := middle_H0_finite C σ p N hN
  letI := middle_H1_finite C σ p N hN
  let s := originalSequenceSwap C σ p q N hne
  pointDownNorm C σ p (middle C σ q N) hMq
      (pointDownNorm C σ q N hN ν (coreNorm cNq))
      (coreNorm (twistGreenCore C σ p q hne N cNp gpq hgpq)) z =
    pointDownNorm C σ q (middle C σ p N) hMp
      (pointDownNorm C σ p N hN ν (coreNorm cNp))
      (coreNorm (twistGreenCore C σ q p hne.symm N cNq gqp hgqp))
      (cohomologyExteriorTransport
        (A0 := pointH C σ (source C σ p q N) 0)
        (A1 := pointH C σ (source C σ p q N) 1)
        (A0' := pointH C σ (source C σ q p N) 0)
        (A1' := pointH C σ (source C σ q p N) 1)
        (cohomologyEquiv (pairBase C σ) (A := source C σ p q N)
          (B := source C σ q p N) (ShortComplex.π₁.mapIso s) 0)
        (cohomologyEquiv (pairBase C σ) (A := source C σ p q N)
          (B := source C σ q p N) (ShortComplex.π₁.mapIso s) 1) z)

/-- Specialize the original product comparison to the genuine constructed
cores and derive both reciprocal factors, without choosing quotient vectors. -/
def positiveWeightRawProduct
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N))
    (hMp : LocallyRankOne (middle C σ p N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    (cNp : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N p.val))
    (cNq : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (gpq gqp : ℝ) (hgpq : 0 < gpq) (hgqp : 0 < gqp)
    (z : pointLambda C σ (source C σ p q N))
    (u : TopExterior (pointH C σ (Q1 C σ p q N) 0))
    (v : TopExterior (pointH C σ (Q2 C σ q N) 0)) := by
  letI := middle_H0_finite C σ q N hN
  letI := middle_H1_finite C σ q N hN
  letI := middle_H0_finite C σ p N hN
  letI := middle_H1_finite C σ p N hN
  exact ActualOriginalDiagram.actualNormalizedDoubleNormProduct C σ p q hne N
    hN hMq hMp ν hν
    (coreNorm cNp) (coreNorm cNq)
    (coreNorm (twistGreenCore C σ p q hne N cNp gpq hgpq))
    (coreNorm (twistGreenCore C σ q p hne.symm N cNq gqp hgqp))
    (coreNorm_smul cNp) (coreNorm_smul cNq)
    (coreNorm_smul (twistGreenCore C σ p q hne N cNp gpq hgpq))
    (coreNorm_smul (twistGreenCore C σ q p hne.symm N cNq gqp hgqp))
    (ActualDoubleDownNorm.coreNorm_pos cNp) (ActualDoubleDownNorm.coreNorm_pos cNq)
    (ActualDoubleDownNorm.coreNorm_pos (twistGreenCore C σ p q hne N cNp gpq hgpq))
    (ActualDoubleDownNorm.coreNorm_pos (twistGreenCore C σ q p hne.symm N cNq gqp hgqp))
    z u v

def positiveWeightNormProduct
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N))
    (hMp : LocallyRankOne (middle C σ p N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    (cNp : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N p.val))
    (cNq : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (gpq gqp : ℝ) (hgpq : 0 < gpq) (hgqp : 0 < gqp)
    (z : pointLambda C σ (source C σ p q N))
    (u : TopExterior (pointH C σ (Q1 C σ p q N) 0))
    (v : TopExterior (pointH C σ (Q2 C σ q N) 0)) := by
  letI := middle_H0_finite C σ q N hN
  letI := middle_H1_finite C σ q N hN
  letI := middle_H0_finite C σ p N hN
  letI := middle_H1_finite C σ p N hN
  have H := positiveWeightRawProduct C σ p q hne N hN hMq hMp ν hν
    cNp cNq gpq gqp hgpq hgqp z u v
  have hL := twistQuotient_norm C σ p q hne N hN hMq cNp gpq hgpq u
  have hR := twistQuotient_inverse_norm C σ p q hne N hN hMp cNq gqp hgqp v
  exact transportProductFactors H hL hR

/-- Actual two-order point-down norm equality for the constructed tensor
metrics. Nonzero quotient witnesses are chosen inside the proof and disappear
from the result. Only symmetry and positivity of the two scalar weights are
required here; analytic Green-function instantiation is a later theorem. -/
def pointDownNorm_two_order
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N))
    (hMp : LocallyRankOne (middle C σ p N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    (cNp : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N p.val))
    (cNq : InnerProductSpace.Core ℂ (GeometricComplexPointFibre N q.val))
    (gpq gqp : ℝ) (hgpq : 0 < gpq) (hgqp : 0 < gqp) (hsym : gpq = gqp)
    (z : pointLambda C σ (source C σ p q N)) := by
  letI := middle_H0_finite C σ q N hN
  letI := middle_H1_finite C σ q N hN
  letI := middle_H0_finite C σ p N hN
  letI := middle_H1_finite C σ p N hN
  let ep := pointNormFibreCoordinate C σ p N hN
  let eq := pointNormFibreCoordinate C σ q N hN
  let x : GeometricComplexPointFibre N p.val := ep.symm 1
  let y : GeometricComplexPointFibre N q.val := eq.symm 1
  have hx : x ≠ 0 := pointFibreFrame_ne_zero C σ p N ep
  have hy : y ≠ 0 := pointFibreFrame_ne_zero C σ q N eq
  let eU := pointQuotientDetFibreEquiv C σ p (middle C σ q N) hMq
  let eV := pointQuotientDetFibreEquiv C σ q N hN
  let fc := fibreCrossEquiv C σ p q hne N
  let u : TopExterior (pointH C σ (Q1 C σ p q N) 0) := eU.symm (fc.symm x)
  let v : TopExterior (pointH C σ (Q2 C σ q N) 0) := eV.symm y
  have hfu : pointQuotientDetFibreEquiv C σ p N hN
      (topExteriorTransport (crossH0 C σ p q hne N) u) = x := by
    calc
      _ = fibreCrossMap C σ p q N (eU u) :=
        crossExterior_fibre C σ p q hne N hN hMq u
      _ = fc (eU u) := (fibreCrossEquiv_apply C σ p q hne N (eU u)).symm
      _ = x := by
        rw [show eU u = fc.symm x from eU.apply_symm_apply (fc.symm x)]
        exact fc.apply_symm_apply x
  have hfv : pointQuotientDetFibreEquiv C σ q N hN v = y := eV.apply_symm_apply y
  have H := positiveWeightNormProduct C σ p q hne N hN hMq hMp ν hν
    cNp cNq gpq gqp hgpq hgqp z u v
  have hXp : 0 < coreNorm cNp (pointQuotientDetFibreEquiv C σ p N hN
      (topExteriorTransport (crossH0 C σ p q hne N) u)) := by
    rw [hfu]
    exact ActualDoubleDownNorm.coreNorm_pos cNp x hx
  have hYp : 0 < coreNorm cNq (pointQuotientDetFibreEquiv C σ q N hN v) := by
    rw [hfv]
    exact ActualDoubleDownNorm.coreNorm_pos cNq y hy
  exact reciprocalProduct_cancel (ne_of_gt hXp) (ne_of_gt hYp)
    (ne_of_gt hgpq) hsym H

end ArithCoh.Archimedean.ComplexPointInsertion.ActualPositiveWeightNormInterchange
