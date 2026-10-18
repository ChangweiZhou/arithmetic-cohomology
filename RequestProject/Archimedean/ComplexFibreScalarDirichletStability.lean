module

public import RequestProject.Archimedean.ComplexFibreScalarDirichletMinimizer

set_option autoImplicit false

/-!
# Stability of the actual constrained Dirichlet minimizer

The constraint is the original scalar-area L² restriction to the actual
coordinate disk. The energy derivative is the genuine completed global
Dolbeault graph derivative. Orthogonality of the constructed minimizers
gives a one-Lipschitz estimate in the derivative seminorm, without any
abstract exterior DtN operator or trace-density hypothesis.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance dirichletStabilityTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance dirichletStabilityMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance dirichletStabilityBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a : ℝ)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance dirichletStabilityGraphNormed : NormedSpace ℂ G :=
  Submodule.normedSpace (complexFibreIntegratedGlobalGraph C σ hSmooth O P A H)
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local notation "R" => complexFibreScalarDiskRestriction C σ hSmooth P A j a
local notation "V" => complexFibreScalarDirichletVariations C σ hSmooth P A j a

/-- Abstract nonexpansiveness of Euler solutions for a continuous linear
derivative on an arbitrary normed space with values in an inner product space. -/
private theorem euler_derivative_sub_norm_le_of_orthogonal
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] F) (S : Submodule ℂ E)
    (f₁ f₂ g₁ g₂ : E)
    (hv₁ : g₁ - f₁ ∈ S) (hv₂ : g₂ - f₂ ∈ S)
    (he₁ : ∀ w : S, inner ℂ (T g₁) (T (w : E)) = 0)
    (he₂ : ∀ w : S, inner ℂ (T g₂) (T (w : E)) = 0) :
    ‖T (g₁ - g₂)‖ ≤ ‖T (f₁ - f₂)‖ := by
  have hV : (g₁ - g₂) - (f₁ - f₂) ∈ S := by
    have h := S.sub_mem hv₁ hv₂
    convert h using 1; abel
  have hW : (f₁ - f₂) - (g₁ - g₂) ∈ S := by
    have h := S.neg_mem hV
    convert h using 1; abel
  have horth (w : S) : inner ℂ (T (g₁ - g₂)) (T (w : E)) = 0 := by
    rw [map_sub, inner_sub_left, he₁ w, he₂ w, sub_self]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (T (g₁ - g₂)) (T ((f₁ - f₂) - (g₁ - g₂)))
    (horth ⟨(f₁ - f₂) - (g₁ - g₂), hW⟩)
  have hsum : (g₁ - g₂) + ((f₁ - f₂) - (g₁ - g₂)) = f₁ - f₂ := by abel
  rw [← map_add, hsum] at hp
  have hsq : ‖T (g₁ - g₂)‖ ^ 2 ≤ ‖T (f₁ - f₂)‖ ^ 2 := by
    nlinarith [sq_nonneg ‖T ((f₁ - f₂) - (g₁ - g₂))‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Two actual Euler minimizers with possibly different prescribed inputs
cannot separate in derivative norm more than the inputs themselves. This
is the geometric Dirichlet-energy projection's nonexpansiveness. -/
theorem complexFibreScalarDirichletEuler_derivative_sub_norm_le
    (f₁ f₂ g₁ g₂ : G)
    (hv₁ : g₁ - f₁ ∈ V) (hv₂ : g₂ - f₂ ∈ V)
    (he₁ : ∀ w : V, inner ℂ (D g₁) (D (w : G)) = 0)
    (he₂ : ∀ w : V, inner ℂ (D g₂) (D (w : G)) = 0) :
    ‖D (g₁ - g₂)‖ ≤ ‖D (f₁ - f₂)‖ :=
  euler_derivative_sub_norm_le_of_orthogonal
    (E := G) (F := ComplexFibreFormL2 C σ hSmooth O P H) D V
    f₁ f₂ g₁ g₂ hv₁ hv₂ he₁ he₂

/-- Two constrained solutions may be selected for arbitrary actual graph
inputs, with exact equality of the *original restricted scalar L² data*
and the derivative one-Lipschitz estimate. -/
theorem complexFibreScalarDirichletMinimizer_pair_stable (f₁ f₂ : G) :
    ∃ g₁ g₂ : G,
      R g₁ = R f₁ ∧ R g₂ = R f₂ ∧
        ‖D (g₁ - g₂)‖ ≤ ‖D (f₁ - f₂)‖ := by
  have hex₁ := complexFibreScalarDirichletMinimizer_exists C σ hSmooth P A j a f₁
  have hex₂ := complexFibreScalarDirichletMinimizer_exists C σ hSmooth P A j a f₂
  let g₁ := hex₁.choose
  let g₂ := hex₂.choose
  have hv₁ : g₁ - f₁ ∈ V := hex₁.choose_spec.1
  have he₁ : ∀ w : V, inner ℂ (D g₁) (D (w : G)) = 0 := hex₁.choose_spec.2.1
  have hv₂ : g₂ - f₂ ∈ V := hex₂.choose_spec.1
  have he₂ : ∀ w : V, inner ℂ (D g₂) (D (w : G)) = 0 := hex₂.choose_spec.2.1
  have hr₁ : R g₁ = R f₁ := by
    have h : R (g₁ - f₁) = 0 := hv₁
    rw [map_sub, sub_eq_zero] at h
    exact h
  have hr₂ : R g₂ = R f₂ := by
    have h : R (g₂ - f₂) = 0 := hv₂
    rw [map_sub, sub_eq_zero] at h
    exact h
  exact ⟨g₁, g₂, hr₁, hr₂,
    complexFibreScalarDirichletEuler_derivative_sub_norm_le
      C σ hSmooth P A j a f₁ f₂ g₁ g₂ hv₁ hv₂ he₁ he₂⟩

/-- The actual constrained minimizer differs from its prescribed input by
at most twice the original derivative norm, and the restricted scalar-area
L² data agree literally. This is the bound used in the anchored collar
trace-density argument; no trace theorem is assumed. -/
theorem complexFibreScalarDirichletMinimizer_difference_bound (f : G) :
    ∃ g : G, R g = R f ∧
      (∀ w : V, inner ℂ (D g) (D (w : G)) = 0) ∧
      ‖D (g - f)‖ ≤ 2 * ‖D f‖ := by
  have hex := complexFibreScalarDirichletMinimizer_exists C σ hSmooth P A j a f
  let g := hex.choose
  have hv : g - f ∈ V := hex.choose_spec.1
  have he : ∀ w : V, inner ℂ (D g) (D (w : G)) = 0 := hex.choose_spec.2.1
  have hb : ‖D g‖ ≤ ‖D f‖ := hex.choose_spec.2.2.1
  have hr : R g = R f := by
    have h : R (g - f) = 0 := hv
    rw [map_sub, sub_eq_zero] at h
    exact h
  have hd : ‖D (g - f)‖ ≤ 2 * ‖D f‖ := by
    calc
      ‖D (g - f)‖ = ‖D g - D f‖ := by rw [map_sub]
      _ ≤ ‖D g‖ + ‖D f‖ := norm_sub_le _ _
      _ ≤ 2 * ‖D f‖ := by linarith
  exact ⟨g, hr, he, hd⟩

end ArithCoh.Archimedean
end
