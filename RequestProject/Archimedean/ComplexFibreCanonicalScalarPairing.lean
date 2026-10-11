module

public import RequestProject.Archimedean.ComplexFibreUnitScalarReconstruction
public import RequestProject.Archimedean.ComplexFibreIntegratedLinePairing

/-!
# The original integrated unit-line pairing is the literal scalar chart integral

The proved canonical unit metric cancels its actual frame coefficients.
Thus the original integrated Hermitian pairing, applied to actual global
smooth scalars, is precisely the finite partition integral of their scalar
product against the original area density. The area density is still the
explicit supplied geometric A; no identification with mu_can is inferred.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The existing top-open equivalence puts the actual scalar core in the
precise source of the original integrated line pairing. -/
def complexFibreScalarOpenUnitCoreEquiv :
    complexFibreSmoothScalarSubmodule C σ hSmooth ≃ₗ[ℂ]
      complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤ :=
  (complexFibreScalarUnitCoreEquiv C σ hSmooth).trans
    (complexFibreOpenLineZeroTopEquiv C σ hSmooth O).symm

/-- The original totalized coefficient on its actual target is the
genuine unit coefficient times the scalar at the inverse-chart point. -/
theorem complexFibreScalarOpenUnitCore_coefficient
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    complexFibreOriginalLineCoefficient C σ hSmooth O
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f) i z =
      complexFibreCanonicalUnitCoefficient C σ hSmooth i z *
        f.val ((complexFibreLineFrameChart C σ hSmooth O i).symm z) := by
  rw [complexFibreOriginalLineCoefficient, dif_pos hz]
  rfl

/-- Canonical scalar multiplication is an isometry for the full mixed
Hermitian pairing in each original frame, not merely for its diagonal. -/
theorem complexFibreCanonicalUnitMetric_scalar_pairing
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target)
    (a b : ℂ) :
    ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i z : ℂ) *
      star (complexFibreCanonicalUnitCoefficient C σ hSmooth i z * a) *
        (complexFibreCanonicalUnitCoefficient C σ hSmooth i z * b) = star a * b := by
  let u := complexFibreCanonicalUnitCoefficient C σ hSmooth i z
  have hu : ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i z : ℂ) *
      (star u * u) = 1 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_one,
      Complex.normSq_eq_conj_mul_self, Complex.star_def] using
      congrArg (fun r : ℝ => (r : ℂ))
        (complexFibreCanonicalUnitWeight_unit_norm C σ hSmooth i z hz)
  change ((complexFibreCanonicalUnitMetric C σ hSmooth).weight i z : ℂ) *
    star (u * a) * (u * b) = _
  rw [star_mul]
  calc
    _ = (((complexFibreCanonicalUnitMetric C σ hSmooth).weight i z : ℂ) *
        (star u * u)) * star a * b := by ring
    _ = _ := by rw [hu, one_mul]

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- Exact equality of the original supported pairing density and the
scalar area-density expression, including off-target zero extensions. -/
theorem complexFibreSupportedLinePairingDensity_scalar
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (i : P.frames) (z : ℂ) :
    complexFibreSupportedLinePairingDensity C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth)
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g) i z =
      complexFibrePartitionChartWeight C σ hSmooth O P i z •
        ((A.weight i.val z : ℂ) *
          star (f.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z)) *
            g.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z)) := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i.val).target
  · unfold complexFibreSupportedLinePairingDensity
    rw [complexFibreScalarOpenUnitCore_coefficient C σ hSmooth f i.val z hz,
      complexFibreScalarOpenUnitCore_coefficient C σ hSmooth g i.val z hz]
    simp only [Complex.ofReal_mul]
    congr 1
    calc
      _ = (A.weight i.val z : ℂ) *
          (((complexFibreCanonicalUnitMetric C σ hSmooth).weight i.val z : ℂ) *
            star (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
              f.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z)) *
            (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
              g.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z))) := by ring
      _ = _ := by
        rw [complexFibreCanonicalUnitMetric_scalar_pairing C σ hSmooth i.val z hz]
        exact (mul_assoc _ _ _).symm
  · have hw : complexFibrePartitionChartWeight C σ hSmooth O P i z = 0 := by
      exact if_neg hz
    unfold complexFibreSupportedLinePairingDensity
    rw [hw, zero_smul, zero_smul]

/-- The actual integrated line pairing is exactly the original scalar
chart sum. The constructed canonical line metric is no longer a free input. -/
theorem complexFibreIntegratedLinePairing_scalar
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreIntegratedLinePairing C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth)
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f)
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth g) =
      ∑ i : P.frames, ∫ z : ℂ,
        complexFibrePartitionChartWeight C σ hSmooth O P i z •
          ((A.weight i.val z : ℂ) *
            star (f.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z)) *
              g.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z)) := by
  unfold complexFibreIntegratedLinePairing
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  exact Filter.Eventually.of_forall
    (complexFibreSupportedLinePairingDensity_scalar C σ hSmooth P A f g i)

end ArithCoh.Archimedean
