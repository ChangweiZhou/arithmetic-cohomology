module

public import RequestProject.Archimedean.ComplexFibreScalarDirichletTestSupport
public import RequestProject.Archimedean.ComplexFibreScalarDirichletMinimizer
public import RequestProject.Archimedean.ComplexFibreIntegratedAdjointLocalization
public import RequestProject.Archimedean.ChartWeakDbarSmoothRegularity

set_option autoImplicit false

/-! The constrained Euler equation is a genuine exterior-local distributional
equation for the original completed derivative. Tests are the original global
chart lifts, proved to vanish on the constrained disk. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology Distributions InnerProductSpace
namespace ArithCoh.Archimedean
private theorem chartWeakDbarOn_conj_of_test_pairing
    (M E : ChartL2) (U : Set ℂ)
    (h : ∀ t : 𝓓((⊤ : Opens ℂ), ℂ), tsupport (t : ℂ → ℂ) ⊆ U →
      inner ℂ E (chartTestL2 t) + inner ℂ M (chartTestL2 (chartDbar ⊤ t)) = 0) :
    ChartHasWeakDbarOn (chartL2Conj M) (chartL2Conj E) U := by
  intro t ht
  have hf := h t ht
  rw [chartL2_inner_test, chartL2_inner_test] at hf
  have hE : (∫ z, chartL2Conj E z * t z) = ∫ z, star (E z) * t z := by
    apply integral_congr_ae
    filter_upwards [coeFn_chartL2Conj E] with z hz
    rw [hz]
  have hM : (∫ z, chartL2Conj M z * localDbar t z) =
      ∫ z, star (M z) * chartDbar ⊤ t z := by
    apply integral_congr_ae
    filter_upwards [coeFn_chartL2Conj M] with z hz
    rw [hz, chartDbar_apply]
  rw [hE, hM]
  exact eq_neg_of_add_eq_zero_left hf

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance : MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a : ℝ)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance dirichletEulerGraphNormedSpace : NormedSpace ℂ G :=
  Submodule.normedSpace (complexFibreIntegratedGlobalGraph C σ hSmooth O P A H)
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local notation "V" => complexFibreScalarDirichletVariations C σ hSmooth P A j a
local notation "B" => OpenPartialHomeomorph.symm (complexFibreLineFrameChart C σ hSmooth O j) ''
  Metric.ball (0 : ℂ) (Real.exp a)

/-- The original smooth scalar lift has its literal original differential. -/
theorem complexFibreScalarEnergyGraphOfSmooth_unitCore_derivative
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤) :
    D (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A
      ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm s)) =
    complexFibreSmoothFormToL2 C σ hSmooth O P H
      (complexFibreOpenLineDbar C σ hSmooth O ⊤ s) := by
  unfold complexFibreScalarEnergyGraphOfSmooth
  rw [complexFibreIntegratedGlobalGraphOfSmooth_derivative]
  change complexFibreSmoothFormToL2 C σ hSmooth O P H
    (complexFibreOpenLineDbar C σ hSmooth O ⊤
      ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H)
        ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm
          ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth)
            ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm s))))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Euler orthogonality against an admissible original scalar lift is
orthogonality against its literal original completed differential. -/
theorem complexFibreScalarDirichletEuler_test
    (u : G) (hEuler : ∀ w : V, inner ℂ (D u) (D (w : G)) = 0)
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤)
    (hs : complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A
      ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm s) ∈ V) :
    inner ℂ (D u) (complexFibreSmoothFormToL2 C σ hSmooth O P H
      (complexFibreOpenLineDbar C σ hSmooth O ⊤ s)) = 0 := by
  have he := hEuler ⟨complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A
    ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm s), hs⟩
  change inner ℂ (D u) (D (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A
    ((complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm s))) = 0 at he
  rwa [complexFibreScalarEnergyGraphOfSmooth_unitCore_derivative] at he

/-- The original supported test and the proved Euler identity give the
literal completed cutoff pairing. -/
theorem complexFibreScalarDirichletEuler_cutoff_pairing
    (u : G) (hEuler : ∀ w : V, inner ℂ (D u) (D (w : G)) = 0)
    (i : P.frames) {U : Set ℂ}
    (havoid : ∀ z ∈ U, (complexFibreLineFrameChart C σ hSmooth O i.val).symm z ∉ B)
    (t : 𝓓((⊤ : Opens ℂ), ℂ)) (ht : tsupport (t : ℂ → ℂ) ⊆ U) :
    inner ℂ (complexFibreFormL2AdjointCutoffError C σ hSmooth O P H i (D u))
      (chartTestL2 t) +
    inner ℂ (complexFibreFormL2MetricCutoff C σ hSmooth O P H i (D u))
      (chartTestL2 (chartDbar ⊤ t)) = 0 := by
  have he := complexFibreScalarDirichletEuler_test C σ hSmooth P A j a u hEuler
    (complexFibreGlobalChartTest C σ hSmooth O i.val
      (complexFibreAdjointPlaneCutoffTest C σ hSmooth O P i t))
    (complexFibreScalarDirichletCutoffTest_mem_variations C σ hSmooth P A j a
      i t ht havoid)
  have hf := congrArg (starRingEnd ℂ)
    (complexFibreAdjointFormCutoff_pairing C σ hSmooth O P H i t (D u))
  simp only [map_add, inner_conj_symm] at hf
  rw [he] at hf
  exact hf.symm

/-- Constrained minimization gives the actual local weak equation at every
coordinate set whose physical points avoid the fixed disk. -/
theorem complexFibreScalarDirichletEuler_hasWeakDbarOn
    (u : G) (hEuler : ∀ w : V, inner ℂ (D u) (D (w : G)) = 0)
    (i : P.frames) {U : Set ℂ}
    (havoid : ∀ z ∈ U, (complexFibreLineFrameChart C σ hSmooth O i.val).symm z ∉ B) :
    ChartHasWeakDbarOn
      (chartL2Conj (complexFibreFormL2MetricCutoff C σ hSmooth O P H i (D u)))
      (chartL2Conj (complexFibreFormL2AdjointCutoffError C σ hSmooth O P H i (D u))) U := by
  apply chartWeakDbarOn_conj_of_test_pairing
  intro t ht
  exact complexFibreScalarDirichletEuler_cutoff_pairing C σ hSmooth P A j a
    u hEuler i havoid t ht

/-- Every original smooth datum admits an actual disk-constrained weak
exterior solution with the derived energy bound and literal local equation. -/
theorem complexFibreScalarDirichletWeakExterior_exists
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ∃ u : G,
      u - complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f ∈ V ∧
      (∀ (i : P.frames) (U : Set ℂ),
        (∀ z ∈ U, (complexFibreLineFrameChart C σ hSmooth O i.val).symm z ∉ B) →
        ChartHasWeakDbarOn
          (chartL2Conj (complexFibreFormL2MetricCutoff C σ hSmooth O P H i (D u)))
          (chartL2Conj (complexFibreFormL2AdjointCutoffError C σ hSmooth O P H i (D u))) U) ∧
      ‖D u‖ ≤ ‖D (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)‖ := by
  apply Exists.imp _ (complexFibreScalarDirichletMinimizer_smooth_exists
    C σ hSmooth P A j a f)
  intro u hu
  refine ⟨hu.1, ?_, hu.2.2⟩
  intro i U havoid
  exact complexFibreScalarDirichletEuler_hasWeakDbarOn C σ hSmooth P A j a
    u hu.2.1 i havoid


end ArithCoh.Archimedean
end
