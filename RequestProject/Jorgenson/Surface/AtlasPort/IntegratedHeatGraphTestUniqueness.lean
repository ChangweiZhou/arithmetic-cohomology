module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedSpectralHeatUniqueness

/-! Integrated smooth tests and an integrable original graph derivative
already imply heat uniqueness. The tests give continuity of every spectral
coefficient through its Bochner primitive; no separate continuity hypothesis
on the candidate trajectory is needed. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "E" => ComplexFibreLineL2 𝔛 P A H
local notation "F" => ComplexFibreFormL2 𝔛 P H
local notation "G" => complexFibreIntegratedGlobalGraph 𝔛 P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput 𝔛 P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "T" => complexFibreIntegratedDbarOperator 𝔛 P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis 𝔛 P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H

local instance integrableGraphHeatUniquenessFormReal : NormedSpace ℝ F :=
  NormedSpace.restrictScalars ℝ ℂ F

theorem complexFibreIntegratedHeatReal_unique_of_integrable_graph_tests
    {τ : ℝ} (u : ℝ → E) (d : ℝ → F)
    (hgraph : ∀ s ∈ Ioc 0 τ, (u s, d s) ∈ (T).graph)
    (hd : ∀ t ∈ Icc 0 τ, IntervalIntegrable d volume 0 t)
    (heq : ∀ t ∈ Icc 0 τ,
      ∀ v : ComplexFibreLineEnergySection 𝔛 P A H,
        ⟪complexFibreLineL2Embedding 𝔛 P A H v, u t⟫_ℂ =
          ⟪complexFibreLineL2Embedding 𝔛 P A H v, u 0⟫_ℂ -
            ∫ s in 0..t, ⟪complexFibreLineL2SmoothDbar 𝔛 P H A v, d s⟫_ℂ)
    {t : ℝ} (ht : t ∈ Icc 0 τ) :
    u t = complexFibreIntegratedHeatReal 𝔛 P A H t (u 0) := by
  apply (B).repr.injective
  apply lp.ext
  funext i
  obtain ⟨g, hg, hpair⟩ :=
    complexFibreIntegratedResolventHilbertBasis_graph_test 𝔛 P A H i
  let c : ℝ → ℂ := fun s => ⟪B i, u s⟫_ℂ
  have htest : ∀ r ∈ Icc 0 t,
      c r = c 0 - ∫ s in 0..r, ⟪D g,d s⟫_ℂ := by
    intro r hr
    have hrτ : r ∈ Icc 0 τ := ⟨hr.1,hr.2.trans ht.2⟩
    have hh := complexFibreIntegrated_smooth_integrated_tests_extend 𝔛 P A H
      (u 0) (u r) d r (hd r hrτ) (heq r hrτ) g
    rw [hg] at hh
    exact hh
  have hi : IntervalIntegrable (fun s => ⟪D g,d s⟫_ℂ) volume 0 t :=
    ⟨(innerSL ℂ (D g)).integrable_comp (hd t ht).1,
      (innerSL ℂ (D g)).integrable_comp (hd t ht).2⟩
  have hc : ContinuousOn c (Icc 0 t) := by
    have hp : ContinuousOn (fun r => ∫ s in 0..r, ⟪D g,d s⟫_ℂ) (Icc 0 t) := by
      simpa only [uIcc_of_le ht.1] using
        (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc)
    exact (continuousOn_const.sub hp).congr (fun r hr => htest r hr)
  have hscalar : ∀ r ∈ Icc 0 t,
      c r = c 0 - ∫ s in 0..r, (eigenvalue i : ℂ) * c s := by
    intro r hr
    have hh := htest r hr
    rw [hh]
    congr 1
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s hs
    have hs' : s ∈ Ioc 0 r := by simpa only [Set.uIoc_of_le hr.1] using hs
    have hgs := hgraph s ⟨hs'.1, (hs'.2.trans hr.2).trans ht.2⟩
    let v : (T).domain := ⟨u s, LinearPMap.mem_domain_of_mem_graph hgs⟩
    have hv : T v = d s := (T).mem_graph_snd_inj ((T).mem_graph v) hgs rfl
    simpa only [hv, v, c] using hpair v
  rw [complexFibreIntegratedHeatReal_repr 𝔛 P A H ht.1]
  simp only [HilbertBasis.repr_apply_apply]
  exact scalarHeat_unique_of_integrated (eigenvalue i) c hc hscalar ⟨ht.1,le_rfl⟩


end ArithCoh.Archimedean.AtlasPort