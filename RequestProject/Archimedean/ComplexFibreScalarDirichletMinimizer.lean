module

public import RequestProject.Archimedean.ComplexFibreScalarDirichletVariation
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

set_option autoImplicit false

/-! Actual disk-constrained Dirichlet energy minimization.
Projection is applied to the derived closed range of original differentials. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean

/-- Orthogonal projection onto the proved closed differential range gives
a minimum in the original affine variation space. -/
private theorem dirichlet_minimizer_of_closed_range
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (D : E →L[ℂ] F) (V : Submodule ℂ E)
    (hclosed : IsClosed (Set.range (D.comp V.subtypeL))) (f : E) :
    ∃ u : E, u - f ∈ V ∧
      (∀ w : V, inner ℂ (D u) (D (w : E)) = 0) ∧
      ‖D u‖ ≤ ‖D f‖ ∧
      ∀ g : E, g - f ∈ V → ‖D u‖ ≤ ‖D g‖ := by
  let DV := (D).comp (V).subtypeL
  let W : Submodule ℂ F := DV.toLinearMap.range
  letI : CompleteSpace W :=
    hclosed.completeSpace_coe
  let p : W := W.orthogonalProjection (-D f)
  obtain ⟨v, hv⟩ := p.property
  change DV v = (p : F) at hv
  let u : E := f + (v : E)
  have hDu : D u = D f - W.starProjection (D f) := by
    change D (f + (v : E)) = _
    rw [map_add]
    change D f + DV v = _
    rw [hv]
    change D f + W.starProjection (-D f) = _
    rw [map_neg, sub_eq_add_neg]
  have horth : ∀ w : V, inner ℂ (D u) (D (w : E)) = 0 := by
    intro w
    rw [hDu]
    exact W.starProjection_inner_eq_zero (D f) (DV w) (LinearMap.mem_range_self _ w)
  refine ⟨u, ?_, horth, ?_, ?_⟩
  · change f + (v : E) - f ∈ V
    simpa only [add_sub_cancel_left] using v.property
  · rw [hDu, ← W.starProjection_orthogonal_val]
    exact (Wᗮ).norm_starProjection_apply_le (D f)
  · intro g hg
    have hu : u - f ∈ V := by
      change f + (v : E) - f ∈ V
      simpa only [add_sub_cancel_left] using v.property
    have hgu : g - u ∈ V := by
      have h := (V).sub_mem hg hu
      convert h using 1 <;> abel
    have heq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (D u) (D (g - u))
      (horth ⟨g - u, hgu⟩)
    have hsum : u + (g - u) = g := by abel
    rw [← map_add, hsum] at heq
    nlinarith [norm_nonneg (D u), norm_nonneg (D g), sq_nonneg ‖D (g - u)‖]

private theorem dirichlet_minimizer_restrictedEuler
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (D : E →L[ℂ] F) (V : Submodule ℂ E)
    (hclosed : IsClosed (Set.range (D.comp V.subtypeL))) (f : E) :
    ∃ u : E, u - f ∈ V ∧
      (∀ w : V, inner ℂ (D u) (D (w : E)) = 0) ∧ ‖D u‖ ≤ ‖D f‖ := by
  obtain ⟨u, hu, he, hb, _⟩ := dirichlet_minimizer_of_closed_range D V hclosed f
  exact ⟨u, hu, he, hb⟩

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance dirichletMinimizerTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance dirichletMinimizerMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance dirichletMinimizerBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local instance dirichletMinimizerGraphNormedSpace : NormedSpace ℂ G :=
  Submodule.normedSpace (complexFibreIntegratedGlobalGraph C σ hSmooth O P A H)

variable (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a : ℝ)
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local notation "V" => complexFibreScalarDirichletVariations C σ hSmooth P A j a

/-- Every actual graph datum has an energy-minimizing representative with the
same values on the smaller disk. The Euler identity is restricted to genuine
disk-vanishing variations; no global harmonicity or boundary regularity is claimed. -/
theorem complexFibreScalarDirichletMinimizer_exists (f : G) :
    ∃ u : G, u - f ∈ V ∧
      (∀ w : V, inner ℂ (D u) (D (w : G)) = 0) ∧
      ‖D u‖ ≤ ‖D f‖ ∧
      ∀ g : G, g - f ∈ V → ‖D u‖ ≤ ‖D g‖ := by
  exact dirichlet_minimizer_of_closed_range
    (E := G) (F := ComplexFibreFormL2 C σ hSmooth O P H) D V
    (complexFibreScalarDirichletDerivative_isClosed_range C σ hSmooth P A j a) f

/-- In particular, the prescribed graph datum can be an original smooth
scalar; its actual area-L² values on the disk are fixed by construction. -/
theorem complexFibreScalarDirichletMinimizer_smooth_exists
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ∃ u : G,
      u - complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f ∈ V ∧
      (∀ w : V, inner ℂ (D u) (D (w : G)) = 0) ∧
      ‖D u‖ ≤ ‖D (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)‖ := by
  exact dirichlet_minimizer_restrictedEuler
    (E := G) (F := ComplexFibreFormL2 C σ hSmooth O P H) D V
    (complexFibreScalarDirichletDerivative_isClosed_range C σ hSmooth P A j a)
    (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)

end ArithCoh.Archimedean
end
