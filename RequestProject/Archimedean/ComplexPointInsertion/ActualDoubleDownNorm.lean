import RequestProject.Archimedean.ComplexPointInsertion.RawPointImageNormCompatibility
import RequestProject.Archimedean.ComplexPointInsertion.ActualOriginalNormSuccessive
import RequestProject.Archimedean.ComplexPointInsertion.ActualOffSupportTensorMetric
import RequestProject.Archimedean.ComplexPointInsertion.ActualCrossExteriorFibreCompatibility
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualDoubleDownNorm

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (N : (complexFibre C σ).Modules)


open PointPair RawPointImageNormCompatibility
theorem coreNorm_pos {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : InnerProductSpace.Core ℂ V) (x : V) (hx : x ≠ 0) : 0 < coreNorm c x := by
  letI := c
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  exact norm_pos_iff.mpr hx

def successive_downNorm
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (middle C σ q N))
    [FiniteDimensional ℂ (pointH C σ N 0)] [FiniteDimensional ℂ (pointH C σ N 1)]
    (ν : pointLambda C σ N → ℝ)
    (κq : GeometricComplexPointFibre N q.val → ℝ)
    (κp : GeometricComplexPointFibre (middle C σ q N) p.val → ℝ)
    (hν : ∀ (c : ℂ) w, ν (c • w) = ‖c‖ * ν w)
    (hκq : ∀ (c : ℂ) w, κq (c • w) = ‖c‖ * κq w)
    (hκp : ∀ (c : ℂ) w, κp (c • w) = ‖c‖ * κp w)
    (hκqpos : ∀ w, w ≠ 0 → 0 < κq w)
    (hκppos : ∀ w, w ≠ 0 → 0 < κp w)
    (z : pointLambda C σ (source C σ p q N))
    (u : TopExterior (pointH C σ (Q1 C σ p q N) 0))
    (v : TopExterior (pointH C σ (Q2 C σ q N) 0)) :=
  letI := middle_H0_finite C σ q N hN;
  letI := middle_H1_finite C σ q N hN;
  letI := source_H0_finite C σ p q N hN hMq;
  letI := source_H1_finite C σ p q N hN hMq;
  letI := Q1_H0_finite C σ p q N hMq;
  letI := Q2_H0_finite C σ q N hN;
  let w := imageFiveTermInsertion
    (A₀ := pointH C σ (source C σ p q N) 0)
    (B₀ := pointH C σ (middle C σ q N) 0)
    (Q := pointH C σ (Q1 C σ p q N) 0)
    (A₁ := pointH C σ (source C σ p q N) 1)
    (B₁ := pointH C σ (middle C σ q N) 1)
    (pointInclusion C σ p (middle C σ q N) 0)
    (pointRestriction C σ p (middle C σ q N) 0)
    (pointConnecting C σ p (middle C σ q N) hMq)
    (pointInclusion C σ p (middle C σ q N) 1)
    (pointInclusion_zero_injective C σ p (middle C σ q N) hMq)
    (pointInclusion_restriction_exact C σ p (middle C σ q N) hMq 0)
    (pointRestriction_connecting_exact C σ p (middle C σ q N) hMq)
    (pointConnecting_inclusion_exact C σ p (middle C σ q N) hMq)
    (pointInclusion_one_surjective C σ p (middle C σ q N) hMq) (z ⊗ₜ[ℂ] u);
  (rawPointImageInsertion_downNorm C σ q N hN ν κq hν hκq hκqpos w v).trans
    (congrArg (fun t : ℝ => t * κq (pointQuotientDetFibreEquiv C σ q N hN v))
      (rawPointImageInsertion_downNorm C σ p (middle C σ q N) hMq
        (pointDownNorm C σ q N hN ν κq) κp
        (pointDownNorm_smul C σ q N hN ν κq hν) hκp hκppos z u))

end ArithCoh.Archimedean.ComplexPointInsertion.ActualDoubleDownNorm
