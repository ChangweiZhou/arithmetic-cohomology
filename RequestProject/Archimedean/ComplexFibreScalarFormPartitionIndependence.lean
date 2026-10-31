module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarFormalAdjoint
public import RequestProject.Archimedean.ComplexFibreSupportedDensityPartition

/-!
# Partition independence of the literal scalar one-form pairing

For the original coherent smooth scalar (0,1)-forms,
the actual coefficient transition law supplies the norm-square Jacobian.
Multiplying by one receiving partition weight gives a supported density to
which the checked single-chart collapse theorem applies. A finite double-sum
calculation then removes the partition choice.

Neither a pairing identity, a measure identification, an area density, nor a
line metric is an input to the final theorem. The positivity lemmas use the
already checked canonical-unit comparison only as proofs of properties of
the independently defined scalar chart integral.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarFormPartitionIndependencePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The original coefficient product before inserting any partition. -/
def complexFibreScalarFormPairingDensity
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ) : ℂ :=
  star (complexFibreOriginalScalarFormCoefficient C σ hSmooth ω i z) *
    complexFibreOriginalScalarFormCoefficient C σ hSmooth η i z

theorem complexFibreScalarFormPairingDensity_zero_outside
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∉ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    complexFibreScalarFormPairingDensity C σ hSmooth ω η i z = 0 := by
  classical
  simp only [complexFibreScalarFormPairingDensity,
    complexFibreOriginalScalarFormCoefficient, dif_neg hz, star_zero, mul_zero]

theorem complexFibreScalarFormPairingDensity_continuousOn
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) :
    ContinuousOn (complexFibreScalarFormPairingDensity C σ hSmooth ω η i)
      (complexFibreLineFrameChart C σ hSmooth O i).target :=
  (continuous_star.comp_continuousOn
    (complexFibreOriginalScalarFormCoefficient_smooth C σ hSmooth ω i).continuousOn).mul
      (complexFibreOriginalScalarFormCoefficient_smooth C σ hSmooth η i).continuousOn

/-- Both actual anti-holomorphic coefficients contribute the true area
Jacobian. This is derived from their checked coefficient law. -/
theorem complexFibreScalarFormPairingDensity_transition
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i j : ComplexFibreLineFrameChartIndex C σ O) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth O j)).source) :
    complexFibreScalarFormPairingDensity C σ hSmooth ω η i z =
      (Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth O j)) z) : ℂ) *
        complexFibreScalarFormPairingDensity C σ hSmooth ω η j
          (((complexFibreLineFrameChart C σ hSmooth O i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth O j)) z) := by
  unfold complexFibreScalarFormPairingDensity
  rw [complexFibreOriginalScalarFormCoefficient_transition C σ hSmooth ω i j hz,
    complexFibreOriginalScalarFormCoefficient_transition C σ hSmooth η i j hz]
  simp only [Complex.star_def, map_mul, Complex.conj_conj, Complex.normSq_eq_conj_mul_self]
  ring

/-- A receiving partition weight localizes the actual density to the source
of its own chart, while being expressed in any input chart. -/
def complexFibreScalarFormReceivingDensity
    (Q : ComplexFibreFiniteFramePartition C σ hSmooth O) (j : Q.frames)
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ) : ℂ :=
  (Q.weight j ((complexFibreLineFrameChart C σ hSmooth O i).symm z) : ℂ) *
    complexFibreScalarFormPairingDensity C σ hSmooth ω η i z

/-- Every double-weight term is integrable: the original input partition
has compact support inside the chart, and the remaining factors are smooth
there. No common-refinement integrability premise is introduced. -/
theorem complexFibreScalarFormReceivingDensity_integrable
    (P Q : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (i : P.frames) (j : Q.frames)
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    Integrable (fun z : ℂ =>
      (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) *
        complexFibreScalarFormReceivingDensity C σ hSmooth Q j ω η i.val z) := by
  have hc : Continuous (fun z : ℂ =>
      complexFibrePartitionChartWeight C σ hSmooth O P i z •
        complexFibreScalarFormReceivingDensity C σ hSmooth Q j ω η i.val z) := by
    apply chartSupportedComplexProduct_continuous
      (Ω := complexFibreLineFrameTarget C σ hSmooth O i.val)
      (complexFibrePartitionChartWeight_contDiff C σ hSmooth O P i).continuous
      ((complexFibrePartitionChartWeight_tsupport C σ hSmooth O P i).trans
        (complexFibrePartitionChartCompact_subset C σ hSmooth O P i))
    exact (Complex.continuous_ofReal.comp_continuousOn (Q.smooth j i.val).continuousOn).mul
      (complexFibreScalarFormPairingDensity_continuousOn C σ hSmooth ω η i.val)
  have hs : HasCompactSupport (fun z : ℂ =>
      complexFibrePartitionChartWeight C σ hSmooth O P i z •
        complexFibreScalarFormReceivingDensity C σ hSmooth Q j ω η i.val z) :=
    (complexFibrePartitionChartWeight_hasCompactSupport C σ hSmooth O P i).smul_right
  simpa only [Complex.real_smul] using hc.integrable_of_hasCompactSupport hs

/-- The accepted supported-density collapse, specialized to the original
form coefficients and an actual receiving partition weight. -/
theorem complexFibreScalarFormReceivingDensity_partition_integral
    (P Q : ComplexFibreFiniteFramePartition C σ hSmooth O) (j : Q.frames)
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    (∑ i : P.frames, ∫ z : ℂ,
      (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) *
        complexFibreScalarFormReceivingDensity C σ hSmooth Q j ω η i.val z) =
      ∫ z : ℂ, complexFibreSupportedScalarFormPairingDensity C σ hSmooth Q ω η j z := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth O
  let ρ := complexFibreScalarFormReceivingDensity C σ hSmooth Q j ω η
  have hzero : ∀ i z, z ∉ (φ i).target → ρ i z = 0 := by
    intro i z hz
    simp only [ρ, complexFibreScalarFormReceivingDensity,
      complexFibreScalarFormPairingDensity_zero_outside C σ hSmooth ω η i z hz, mul_zero]
  have hreceiving : ∀ i z, z ∈ (φ i).target →
      (φ i).symm z ∉ (φ j.val).source → ρ i z = 0 := by
    intro i z _ hz
    have hw : Q.weight j ((φ i).symm z) = 0 := by
      by_contra h
      exact hz (Q.support j (subset_tsupport _ (Function.mem_support.mpr h)))
    change (Q.weight j ((φ i).symm z) : ℂ) *
      complexFibreScalarFormPairingDensity C σ hSmooth ω η i z = 0
    rw [hw, Complex.ofReal_zero, zero_mul]
  have htransport : ∀ i z, z ∈ ((φ i).symm.trans (φ j.val)).source →
      ρ i z = (Complex.normSq (deriv ((φ i).symm.trans (φ j.val)) z) : ℂ) *
        ρ j.val (((φ i).symm.trans (φ j.val)) z) := by
    intro i z hz
    have hinv : (φ j.val).symm (((φ i).symm.trans (φ j.val)) z) = (φ i).symm z :=
      (φ j.val).left_inv hz.2
    dsimp only [ρ, complexFibreScalarFormReceivingDensity]
    rw [complexFibreScalarFormPairingDensity_transition C σ hSmooth ω η i j.val hz,
      hinv]
    ring
  have hcollapse := complexFibreSupportedDensity_partition_integral C σ hSmooth O
    P j.val ρ hzero hreceiving htransport
    (fun i => complexFibreScalarFormReceivingDensity_integrable C σ hSmooth P Q i j ω η)
  calc
    _ = ∫ z : ℂ, ρ j.val z := hcollapse
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        by_cases hz : z ∈ (φ j.val).target
        · simp only [ρ, complexFibreScalarFormReceivingDensity,
            complexFibreSupportedScalarFormPairingDensity,
            complexFibrePartitionChartWeight_apply C σ hSmooth O Q j hz,
            complexFibreScalarFormPairingDensity, mul_assoc]
        · rw [hzero j.val z hz]
          change z ∉ (complexFibreLineFrameChart C σ hSmooth O j.val).target at hz
          simp only [complexFibreSupportedScalarFormPairingDensity,
            complexFibrePartitionChartWeight, if_neg hz, Complex.ofReal_zero, zero_mul]

/-- The literal scalar one-form integral is independent of the actual finite
subordinate partition. Its only inputs are the geometry, two actual
partitions, and the original coherent smooth scalar forms. -/
theorem complexFibreIntegratedScalarFormPairing_partition_independent
    (P Q : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreIntegratedScalarFormPairing C σ hSmooth P ω η =
      complexFibreIntegratedScalarFormPairing C σ hSmooth Q ω η := by
  classical
  let R := fun (i : P.frames) (j : Q.frames) (z : ℂ) =>
    (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) *
      complexFibreScalarFormReceivingDensity C σ hSmooth Q j ω η i.val z
  have hint (i : P.frames) (j : Q.frames) : Integrable (R i j) :=
    complexFibreScalarFormReceivingDensity_integrable C σ hSmooth P Q i j ω η
  have hsum (i : P.frames) (z : ℂ) :
      complexFibreSupportedScalarFormPairingDensity C σ hSmooth P ω η i z =
        ∑ j : Q.frames, R i j z := by
    simp only [R, complexFibreScalarFormReceivingDensity,
      complexFibreScalarFormPairingDensity, complexFibreSupportedScalarFormPairingDensity,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, Q.sum_one,
      Complex.ofReal_one, one_mul, mul_assoc]
  unfold complexFibreIntegratedScalarFormPairing
  calc
    _ = ∑ i : P.frames, ∫ z : ℂ, ∑ j : Q.frames, R i j z := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_congr_ae (Eventually.of_forall (hsum i))
    _ = ∑ i : P.frames, ∑ j : Q.frames, ∫ z : ℂ, R i j z := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finset_sum _ (fun j _ => hint i j)
    _ = ∑ j : Q.frames, ∑ i : P.frames, ∫ z : ℂ, R i j z := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      exact complexFibreScalarFormReceivingDensity_partition_integral C σ hSmooth P Q j ω η

/-- Positivity follows from the actual canonical-unit comparison, with no
additional area, harmonic representative, or base-point-freeness premise. -/
theorem complexFibreIntegratedScalarFormPairing_nonneg
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (ω : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    0 ≤ (complexFibreIntegratedScalarFormPairing C σ hSmooth P ω ω).re := by
  rw [complexFibreIntegratedScalarFormPairing_eq_unitInner]
  exact inner_self_nonneg (𝕜 := ℂ)
    (x := complexFibreScalarFormToUnitL2 C σ hSmooth P ω)

theorem complexFibreIntegratedScalarFormPairing_eq_zero_iff
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (ω : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreIntegratedScalarFormPairing C σ hSmooth P ω ω = 0 ↔ ω = 0 := by
  rw [complexFibreIntegratedScalarFormPairing_eq_unitInner, inner_self_eq_zero]
  constructor
  · intro h
    apply complexFibreScalarFormToUnitL2_injective C σ hSmooth P
    simpa only [map_zero] using h
  · rintro rfl
    exact map_zero _

theorem complexFibreIntegratedScalarFormPairing_pos
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (ω : complexFibreCoherentSmooth01Submodule C σ hSmooth) (hω : ω ≠ 0) :
    0 < (complexFibreIntegratedScalarFormPairing C σ hSmooth P ω ω).re := by
  rw [complexFibreIntegratedScalarFormPairing_eq_unitInner]
  apply (re_inner_self_pos (𝕜 := ℂ)
    (x := complexFibreScalarFormToUnitL2 C σ hSmooth P ω)).mpr
  intro h
  apply hω
  apply complexFibreScalarFormToUnitL2_injective C σ hSmooth P
  simpa only [map_zero] using h

end ArithCoh.Archimedean
