module

public import RequestProject.Archimedean.ComplexFibreScalarDirichletVariation
public import RequestProject.Archimedean.ComplexFibreGlobalChartTests
public import RequestProject.Archimedean.ComplexFibreAdjointScalarCutoff

set_option autoImplicit false

/-! Compact original chart tests give genuine disk-vanishing variations.
The scalar is recovered by the actual canonical-unit equivalence, and its
vanishing is transported to the actual scalar area L2 restriction. The final
cutoff is the literal original partition weight times the plane test. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance dirichletTestSupportTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance dirichletTestSupportMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance dirichletTestSupportBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- The actual scalar recovered from a global chart-test lift vanishes
outside the inverse-chart image of the test's compact support. -/
theorem complexFibreScalarChartTest_zero_off_compact
    (i : ComplexFibreLineFrameChartIndex C σ O)
    (q : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i, ℂ))
    (p : ComplexRationalPoint C σ)
    (hp : p ∉ complexFibreGlobalChartTestCompact C σ hSmooth O i q) :
    ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm
      (complexFibreGlobalChartTest C σ hSmooth O i q)).val p = 0 := by
  let k := complexFibreCanonicalUnitFrameChart C σ p
  let φ := complexFibreLineFrameChart C σ hSmooth O k
  have hpφ : p ∈ φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth O k
  change (complexFibreGlobalChartTest C σ hSmooth O i q).val k
    ⟨φ p, φ.map_source hpφ, mem_univ _⟩ = 0
  apply complexFibreGlobalChartTest_zero_off_compact C σ hSmooth O i q k
    ⟨φ p, φ.map_source hpφ, mem_univ _⟩
  change φ.symm (φ p) ∉ complexFibreGlobalChartTestCompact C σ hSmooth O i q
  rwa [φ.left_inv hpφ]

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a : ℝ)

local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "B" => OpenPartialHomeomorph.symm
  (complexFibreLineFrameChart C σ hSmooth O j) '' Metric.ball (0 : ℂ) (Real.exp a)
local notation "V" => complexFibreScalarDirichletVariations C σ hSmooth P A j a

/-- Literal vanishing on the prescribed physical disk gives membership in
the actual graph variation space. No measurability hypothesis on the disk is
needed: the zero set of the smooth scalar is itself measurable. -/
theorem complexFibreScalarEnergyGraphOfSmooth_mem_dirichletVariations
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hzero : ∀ p ∈ B, f.val p = 0) :
    complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f ∈ V := by
  apply (mem_complexFibreScalarDirichletVariations_iff C σ hSmooth P A j a _).2
  rw [complexFibreScalarEnergyInput_ofSmooth]
  have hmeas : MeasurableSet {p | f.val p = 0} :=
    (isClosed_eq (complexFibreSmoothScalar_continuous C σ hSmooth f)
      continuous_const).measurableSet
  have hz : f.val =ᵐ[(μ).restrict B] (0 : ComplexRationalPoint C σ → ℂ) :=
    (ae_restrict_iff hmeas).2 (Filter.Eventually.of_forall hzero)
  have hrep : complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f
      =ᵐ[(μ).restrict B] f.val :=
    (complexFibreSmoothScalarToAreaL2_ae C σ hSmooth P A f).restrict
  exact hrep.trans hz

/-- A compactly supported original chart lift is an actual disk-vanishing
graph variation whenever its physical compact support avoids the disk. -/
theorem complexFibreScalarChartTest_mem_dirichletVariations
    (i : ComplexFibreLineFrameChartIndex C σ O)
    (q : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i, ℂ))
    (havoid : ∀ p ∈ complexFibreGlobalChartTestCompact C σ hSmooth O i q, p ∉ B) :
    complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A
      ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm
        (complexFibreGlobalChartTest C σ hSmooth O i q)) ∈ V := by
  apply complexFibreScalarEnergyGraphOfSmooth_mem_dirichletVariations
    C σ hSmooth P A j a
  intro p hp
  apply complexFibreScalarChartTest_zero_off_compact C σ hSmooth i q p
  intro hsupport
  exact havoid p hsupport hp

/-- Multiplication by the original partition cannot enlarge the support
of the varying plane test. This is the right-factor support inclusion needed
for exterior-local Euler testing. -/
theorem complexFibreScalarDirichletCutoffTest_tsupport
    (i : P.frames) (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    tsupport (complexFibreAdjointPlaneCutoffTest C σ hSmooth O P i t : ℂ → ℂ) ⊆
      tsupport (t : ℂ → ℂ) := by
  exact tsupport_mul_subset_right

/-- The original partition-cutoff lift of a plane test supported in an
exterior coordinate set belongs to the actual disk-constrained variation
space. No assumption that the completed derivative has a global adjoint is
used in this geometric support statement. -/
theorem complexFibreScalarDirichletCutoffTest_mem_variations
    (i : P.frames) (t : 𝓓((⊤ : Opens ℂ), ℂ)) {U : Set ℂ}
    (ht : tsupport (t : ℂ → ℂ) ⊆ U)
    (havoid : ∀ z ∈ U,
      (complexFibreLineFrameChart C σ hSmooth O i.val).symm z ∉ B) :
    complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A
      ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm
        (complexFibreGlobalChartTest C σ hSmooth O i.val
          (complexFibreAdjointPlaneCutoffTest C σ hSmooth O P i t))) ∈ V := by
  apply complexFibreScalarChartTest_mem_dirichletVariations C σ hSmooth P A j a
  rintro _ ⟨z, hz, rfl⟩
  exact havoid z (ht
    (complexFibreScalarDirichletCutoffTest_tsupport C σ hSmooth P i t hz))

end ArithCoh.Archimedean
end
