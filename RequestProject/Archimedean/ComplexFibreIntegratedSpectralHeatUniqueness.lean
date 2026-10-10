module

public import RequestProject.Archimedean.ComplexFibreIntegratedSpectralHeat
public import RequestProject.Archimedean.ScalarIntegratedHeatUniqueness
public import RequestProject.Archimedean.ComplexFibreIntegratedSmoothTestExtension

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.

Uniqueness from the integrated equation against original smooth sections.
The published smooth graph is dense in the genuine closed graph. This
extends the integrated tests to actual weak eigenvectors, whose genuine
adjoint-domain membership is already proved on the original carrier.
Smoothness of the eigenvectors is not an input. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance reconstructedHeatUniquenessPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H

local instance reconstructedHeatUniquenessFormReal : NormedSpace ℝ F :=
  NormedSpace.restrictScalars ℝ ℂ F

/-- Every actual spectral basis vector is an eligible graph test, with its
form pairing proved using the genuine adjoint domain. -/
theorem complexFibreIntegratedResolventHilbertBasis_graph_test (i : I) :
    ∃ g : G, J g = B i ∧ ∀ v : (T).domain,
      ⟪D g, T v⟫_ℂ = (eigenvalue i : ℂ) * ⟪B i, (v : E)⟫_ℂ := by
  obtain ⟨_, hbi, hdi, heig⟩ :=
    complexFibreIntegratedResolventHilbertBasis_laplacian C σ hSmooth L P A H i
  refine ⟨complexFibreIntegratedDbarDomainGraphLift C σ hSmooth L P A H ⟨B i, hbi⟩,
    rfl, ?_⟩
  intro v
  change ⟪T ⟨B i, hbi⟩, T v⟫_ℂ = _
  have ha := LinearPMap.adjoint_isFormalAdjoint («T» := T)
    (complexFibreIntegratedDbarOperator_denseDomain C σ hSmooth L P A H)
    ⟨T ⟨B i, hbi⟩, hdi⟩ v
  change ⟪(T).adjoint ⟨T ⟨B i, hbi⟩, hdi⟩, (v : E)⟫_ℂ =
    ⟪T ⟨B i, hbi⟩, T v⟫_ℂ at ha
  rw [heig, inner_smul_left] at ha
  simpa using ha.symm

/-- The original spectral heat is the unique continuous integrated weak
solution with a genuine first-domain graph pair and integrable derivative. -/
theorem complexFibreIntegratedHeatReal_unique_of_integrated_smooth_tests
    {τ : ℝ} (u : ℝ → E) (d : ℝ → F)
    (hu : ContinuousOn u (Icc 0 τ))
    (hgraph : ∀ s ∈ Ioc 0 τ, (u s, d s) ∈ (T).graph)
    (hd : ∀ t ∈ Icc 0 τ, IntervalIntegrable d volume 0 t)
    (heq : ∀ t ∈ Icc 0 τ,
      ∀ v : ComplexFibreLineEnergySection C σ hSmooth L P A H,
        ⟪complexFibreLineL2Embedding C σ hSmooth L P A H v, u t⟫_ℂ =
          ⟪complexFibreLineL2Embedding C σ hSmooth L P A H v, u 0⟫_ℂ -
            ∫ s in 0..t, ⟪complexFibreLineL2SmoothDbar C σ hSmooth L P H A v, d s⟫_ℂ)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    u t = complexFibreIntegratedHeatReal C σ hSmooth L P A H t (u 0) := by
  apply (B).repr.injective
  apply lp.ext
  funext i
  obtain ⟨g, hg, hpair⟩ :=
    complexFibreIntegratedResolventHilbertBasis_graph_test C σ hSmooth L P A H i
  let c : ℝ → ℂ := fun s => ⟪B i, u s⟫_ℂ
  have hc : ContinuousOn c (Icc 0 τ) := continuousOn_const.inner hu
  have hscalar : ∀ r ∈ Icc 0 τ,
      c r = c 0 - ∫ s in 0..r, (eigenvalue i : ℂ) * c s := by
    intro r hr
    have hh := complexFibreIntegrated_smooth_integrated_tests_extend C σ hSmooth L P A H
      (u 0) (u r) d r (hd r hr) (heq r hr) g
    rw [hg] at hh
    change c r = c 0 - _ at hh
    rw [hh]
    congr 1
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    have hs' : s ∈ Ioc 0 r := by simpa only [Set.uIoc_of_le hr.1] using hs
    have hgs := hgraph s ⟨hs'.1, hs'.2.trans hr.2⟩
    let v : (T).domain := ⟨u s, LinearPMap.mem_domain_of_mem_graph hgs⟩
    have hv : T v = d s := (T).mem_graph_snd_inj ((T).mem_graph v) hgs rfl
    simpa only [hv, v, c] using hpair v
  rw [complexFibreIntegratedHeatReal_repr C σ hSmooth L P A H ht.1]
  simp only [HilbertBasis.repr_apply_apply]
  exact scalarHeat_unique_of_integrated (eigenvalue i) c hc hscalar ht

end ArithCoh.Archimedean
