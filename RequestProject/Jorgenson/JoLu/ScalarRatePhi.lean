module

public import RequestProject.Jorgenson.JoLu.ScalarHS
public import RequestProject.Jorgenson.JoLu.ScalarInfGate

/-!
# The input `hΦ` of `toSchurBlockDataInf`: `Φ`-integrability from the Laplace identity

`D.Φ m = Σ± kreinTrace` is integrable on `(0, ∞)` by the committed four-surface Laplace identity
with zero modes (`ScalarLaplace.atlas_logDet_doubleDifference_eq_integral_kreinTrace_zeroModes`),
which is **not** circular: its inputs are

* the zero-mode count cancellation (one zero mode per connected surface,
  `ScalarForms.scalarFibre_zeroModes_card`, `ScalarForms.scalarCapped_zeroModes_card`);
* `FourSurfaceLaplaceInputs` of the four scalar forms: R3b is discharged
  (`ScalarHS.scalarCutData_hHS*`), R3c is the Dirichlet cancellation `hδ`
  (**`scalarCutData_laplaceInputs`**, the `ScalarKreinCore.laplaceInputs` argument without the rest
  of the core);
* the heat-coefficient cancellations (T7) `scalarHeatLeadDD D m = 0`,
  `scalarHeatConstDD D m = 0` (area and local log integrals of the four surfaces).

Proved:

* **`hΦ_of_heat`**: `∀ m, IntegrableOn (D.Φ m) (Ioi 0)` from `hδ` and the two cancellations;
* **`hΦ_of_majorant`**: the converse direction of `hχ_of_majorant`, `Φ` integrable from `χ₄`
  integrable, an integrable majorant of `Ψ₄` and a.e.-measurability of `Ψ₄`.

Note on the alternative (`Φ = Ψ₄ + χ₄`): the committed `Ψ₄` majorant bounds `Ψ₄`, but `χ₄` is a
sum of derivatives `∂_λ log det sᵢ`, and only the values `log det sᵢ` (not their derivatives) have
committed small- and large-`λ` asymptotics; integrability of `χ₄` on `(0, ∞)` does not follow from
these (each `∂_λ log det sᵢ ≥ 0` is non-integrable at both ends, and only the alternating sum
converges), and `Ψ₄`'s measurability is not committed either. The Laplace route avoids both.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarRate

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.CappedHS ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarLaplace
open ArithCoh.Jorgenson.JoLu.ScalarAssembly ArithCoh.Jorgenson.JoLu.ScalarHS
open ArithCoh.Jorgenson.JoLu.ScalarFour

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀} (D : ScalarCutData p)

/-- `Σ± leading heat coefficient` of the four scalar surfaces at `m` (T7, area). -/
def scalarHeatLeadDD (m : ℕ) : ℝ :=
  (complexFibreIntegratedHeatTwoTermExpansion _
      (plumbingPartition p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
      (flatScalarArea p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
      (plumbingUnitMetric p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)).leading -
    (complexFibreIntegratedHeatTwoTermExpansion _
      (plumbingPartition p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
      (flatScalarArea p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
      (plumbingUnitMetric p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)).leading -
    (complexFibreIntegratedHeatTwoTermExpansion _
      (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁)
      (matchedScalarArea p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ (D.Lcap m))
      (CitedInputs.baseUnitMetric p.S₁ p.hcharts₁ p.A₁)).leading +
    (complexFibreIntegratedHeatTwoTermExpansion _
      (CitedInputs.basePartition p.S₀ p.hcharts₀ p.A₀)
      (matchedScalarArea p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (D.Lcap m))
      (CitedInputs.baseUnitMetric p.S₀ p.hcharts₀ p.A₀)).leading

/-- `Σ± constant heat coefficient` of the four scalar surfaces at `m` (T7, local log terms). -/
def scalarHeatConstDD (m : ℕ) : ℝ :=
  (complexFibreIntegratedHeatTwoTermExpansion _
      (plumbingPartition p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
      (flatScalarArea p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
      (plumbingUnitMetric p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)).constantTerm -
    (complexFibreIntegratedHeatTwoTermExpansion _
      (plumbingPartition p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
      (flatScalarArea p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
      (plumbingUnitMetric p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)).constantTerm -
    (complexFibreIntegratedHeatTwoTermExpansion _
      (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁)
      (matchedScalarArea p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ (D.Lcap m))
      (CitedInputs.baseUnitMetric p.S₁ p.hcharts₁ p.A₁)).constantTerm +
    (complexFibreIntegratedHeatTwoTermExpansion _
      (CitedInputs.basePartition p.S₀ p.hcharts₀ p.A₀)
      (matchedScalarArea p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (D.Lcap m))
      (CitedInputs.baseUnitMetric p.S₀ p.hcharts₀ p.A₀)).constantTerm

/-- R3c in the shape of the `hδ` field of `ScalarKreinCore`. -/
def ScalarHδ : Prop :=
  ∀ m lam (hlam : 0 < lam) (T₁ : KreinSpectralInputs (D.F₁ m) lam hlam)
    (T₀ : KreinSpectralInputs (D.F₀ m) lam hlam)
    (T₁' : KreinSpectralInputs (D.C₁ m) lam hlam)
    (T₀' : KreinSpectralInputs (D.C₀ m) lam hlam),
    ∀ t, 0 < t → spectralTrace T₁.m t - spectralTrace T₀.m t - spectralTrace T₁'.m t +
      spectralTrace T₀'.m t = 0

set_option maxHeartbeats 4000000 in
/-- **The four-surface Laplace inputs** of the scalar forms at `m`, from R3b (discharged) and
R3c. -/
theorem scalarCutData_laplaceInputs (hδ : ScalarHδ D) (m : ℕ) :
    FourSurfaceLaplaceInputs
      (plumbingPartition p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
      (flatScalarArea p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
      (plumbingUnitMetric p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
      (plumbingPartition p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
      (flatScalarArea p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
      (plumbingUnitMetric p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
      (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁)
      (matchedScalarArea p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ (D.Lcap m))
      (CitedInputs.baseUnitMetric p.S₁ p.hcharts₁ p.A₁)
      (CitedInputs.basePartition p.S₀ p.hcharts₀ p.A₀)
      (matchedScalarArea p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (D.Lcap m))
      (CitedInputs.baseUnitMetric p.S₀ p.hcharts₀ p.A₀)
      (D.F₁ m) (D.F₀ m) (D.C₁ m) (D.C₀ m) := by
  intro lam hlam
  obtain ⟨T₁, h₁⟩ := scalarFibre_kreinSpectralInputs _ _ _ _ _ _ _ _ _ _
    (scalarCutData_hHSf₁ D m) hlam
  obtain ⟨T₀, h₀⟩ := scalarFibre_kreinSpectralInputs _ _ _ _ _ _ _ _ _ _
    (scalarCutData_hHSf₀ D m) hlam
  obtain ⟨T₁', h₁'⟩ := scalarCapped_kreinSpectralInputs _ _ _ _ _ _ _ _ _ _ _
    (scalarCutData_hHSc₁ D m) hlam
  obtain ⟨T₀', h₀'⟩ := scalarCapped_kreinSpectralInputs _ _ _ _ _ _ _ _ _ _ _
    (scalarCutData_hHSc₀ D m) hlam
  exact ⟨T₁, T₀, T₁', T₀', h₁, h₀, h₁', h₀', hδ m lam hlam T₁ T₀ T₁' T₀'⟩

set_option maxHeartbeats 4000000 in
/-- **`hΦ` from the Laplace identity with zero modes**: for connected bases, R3c (`hδ`) and the
heat-coefficient cancellations of the four scalar surfaces, `D.Φ m` is integrable on `(0, ∞)`
for every `m`. -/
theorem hΦ_of_heat [ConnectedSpace X₁] [ConnectedSpace X₀] (hδ : ScalarHδ D)
    (hlead : ∀ m, scalarHeatLeadDD D m = 0) (hconst : ∀ m, scalarHeatConstDD D m = 0) :
    ∀ m, IntegrableOn (D.Φ m) (Ioi 0) := by
  intro m
  have hcard := zeroModeCancel_of_one _ _ _ _ _ _ _ _ _ _ _ _
    (scalarFibre_zeroModes_card p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
    (scalarFibre_zeroModes_card p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
    (scalarCapped_zeroModes_card p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ (D.Lcap m))
    (scalarCapped_zeroModes_card p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (D.Lcap m))
  have h := atlas_logDet_doubleDifference_eq_integral_kreinTrace_zeroModes _ _ _ _ _ _ _ _ _ _ _ _
    hcard (hlead m) (hconst m) (scalarCutData_laplaceInputs D hδ m)
  exact h.1

/-- **`hΦ` from `χ₄`-integrability and an integrable majorant of a measurable `Ψ₄`.** -/
theorem hΦ_of_majorant (Z : ScalarSchurFrames4 D) (hχ : ∀ m, IntegrableOn (Z.χ₄ m) (Ioi 0))
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hmeas : ∀ m, AEStronglyMeasurable (Z.Ψ₄ m) (volume.restrict (Ioi 0)))
    (hb : ∀ m, ∀ lam ∈ Ioi (0 : ℝ), |Z.Ψ₄ m lam| ≤ g lam) :
    ∀ m, IntegrableOn (D.Φ m) (Ioi 0) := by
  intro m
  have hΨ : IntegrableOn (Z.Ψ₄ m) (Ioi 0) := by
    refine Integrable.mono' hg (hmeas m) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun lam hlam => ?_
    rw [Real.norm_eq_abs]
    exact hb m lam hlam
  exact IntegrableOn.congr_fun (hΨ.add (hχ m)) (fun lam hlam => (Z.hsplit m lam hlam).symm)
    measurableSet_Ioi

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarRate
