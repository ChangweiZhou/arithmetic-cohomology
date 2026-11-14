module

public import RequestProject.Jorgenson.JoLu.ScalarCutFibre
public import RequestProject.Jorgenson.JoLu.ScalarCutCapped

/-!
# R3c: the Dirichlet cancellation `hδ` of the scalar gate, per pair

Instances of the twist-generic splittings on the four scalar forms of `ScalarForms`:

* `scalarFibreAnnCut`: the scalar fibre cut `|z| = ρ₁ < ρ₂` as a `TwAnnCut` of twist `0` in the
  flat neck collar `[4|τ|, ¼]`; **`scalarFibreKerSplitting`**: the splitting of
  `scalarFibreForm` into `scalarFibreOutside` (`X°_fib`) and the twist-`0` annulus `scalarAnn`
  (no hypotheses);
* `scalarCapSplitting` (`ScalarCutCapped`): the splitting of `scalarCappedForm` into
  `scalarCapOutside` (`X°_cap`) and the cap pair `scalarCapPair` (no hypotheses);
  `scalarCapPairIso`: `ICap`.

With these, `ScalarDirichlet.scalar_hδ` leaves only the two **exterior isometries**
`X°_fib ≅ X°_cap` (one per member), packaged per pair as `ScalarExteriorIsos D`:

* **`scalarCutData_hδ`**: the `hδ` field of `ScalarKreinCore` for any `D : ScalarCutData p`,
  from `ScalarExteriorIsos D`;
* `ScalarKreinCore.ofCutDataExt`: `ScalarKreinCore` with R3b and R3c discharged up to
  `ScalarExteriorIsos`.

(The exterior isometries hold — and are only expected to hold — at the **matched radii**
`ρ₂ = r₀`, `ρ₁ = |τ|/r₀`, where the fibre exterior and the capped exterior are the same region
of the base with the same metric; this is the scalar analogue of `GluingAssembly.matched_IX`.)
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Manifold
open Set Filter MeasureTheory
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.CappedHS ArithCoh.Jorgenson.Gluing.CappedSplit
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarHS
open ArithCoh.Jorgenson.JoLu.ScalarDirichlet ArithCoh.Jorgenson.JoLu.ScalarAssembly

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCut

/-! ### The scalar fibre -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

/-- **The scalar fibre cut** in the flat neck collar `[4|τ|, ¼]` (twist `0`). -/
def scalarFibreAnnCut :
    TwAnnCut 0 (flatScalarArea B τ S hcharts hfirst hsecond A)
      (plumbingUnitMetric B τ S hcharts hfirst hsecond A) where
  C := neckCollar B τ S hcharts hfirst hsecond A (4 * ‖τ.value‖) (1 / 4) le_rfl
    (by linarith) le_rfl
  ρ₁ := ρ₁
  ρ₂ := ρ₂
  h₁ := h₁
  h₁₂ := h₁₂
  h₂ := h₂
  hi_le := by change (1 / 4 : ℝ) ≤ 1; norm_num
  T := plumbingScalarTwoCircleCut B τ S hcharts hfirst hsecond A ρ₁ ρ₂ h₁ h₁₂ h₂
  j₁ := rfl
  j₂ := rfl
  r₁ := rfl
  r₂ := rfl
  t₁ := rfl
  t₂ := rfl

/-- **`X°_fib`**: the outside piece of the scalar fibre. -/
abbrev scalarFibreOutside :=
  (scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).outside
    (plumbingPartition B τ S hcharts hfirst hsecond A)

set_option maxHeartbeats 1000000 in
/-- **The splitting of the scalar fibre form** into `X°_fib` and the twist-`0` flat annulus,
with no hypotheses. -/
def scalarFibreKerSplitting :
    KerClosedSplitting
      (KerClosedForm.ofClosedForm (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂))
      (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂)
      (scalarAnn (rho₁_pos τ h₁) h₁₂) :=
  (scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).kerSplitting
    (plumbingPartition B τ S hcharts hfirst hsecond A)

end Fibre

/-! ### `hδ` for a scalar pair -/

section Pair

open ArithCoh.Jorgenson.Degeneration.GeometricPair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀}

set_option maxHeartbeats 4000000 in
/-- **The residual of R3c**: the exterior isometries `X°_fib ≅ X°_cap` of both members, for
every `m`. -/
structure ScalarExteriorIsos (D : ScalarCutData p) where
  IX₁ : ∀ m, KerIso
    (scalarFibreOutside p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ (D.hρ₁ m)
      (D.hρ₁₂ m) (D.hρ₂ m))
    (scalarCapOutside p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ (D.Lcap m) (D.hr₁ m)
      D.hr₂ (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁))
  IX₀ : ∀ m, KerIso
    (scalarFibreOutside p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ (D.hρ₁ m)
      (D.hρ₁₂ m) (D.hρ₂ m))
    (scalarCapOutside p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (D.Lcap m) (D.hr₁ m)
      D.hr₂ (CitedInputs.basePartition p.S₀ p.hcharts₀ p.A₀))

set_option maxHeartbeats 4000000 in
/-- **R3c for a scalar pair**: the `hδ` field of `ScalarKreinCore` for any cut data `D`, from the
exterior isometries alone (splittings, densities, annulus and cap-pair isometries discharged). -/
theorem scalarCutData_hδ (D : ScalarCutData p) (R : ScalarExteriorIsos D) :
    ∀ m lam (hlam : 0 < lam) (T₁ : KreinSpectralInputs (D.F₁ m) lam hlam)
      (T₀ : KreinSpectralInputs (D.F₀ m) lam hlam)
      (T₁' : KreinSpectralInputs (D.C₁ m) lam hlam)
      (T₀' : KreinSpectralInputs (D.C₀ m) lam hlam),
      ∀ t, 0 < t → spectralTrace T₁.m t - spectralTrace T₀.m t - spectralTrace T₁'.m t +
        spectralTrace T₀'.m t = 0 := fun m _lam hlam T₁ T₀ T₁' T₀' =>
  scalar_hδ p.B₁ p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
    p.B₀ p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (p.τ m) (D.Lcap m)
    (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m) (D.hr₁ m) D.hr₂ hlam T₁ T₀ T₁' T₀'
    (scalarFibreKerSplitting p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ (D.hρ₁ m)
      (D.hρ₁₂ m) (D.hρ₂ m))
    (scalarFibreKerSplitting p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ (D.hρ₁ m)
      (D.hρ₁₂ m) (D.hρ₂ m))
    (scalarCapSplitting p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ (D.Lcap m)
      (D.hr₁ m) D.hr₂)
    (scalarCapSplitting p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (D.Lcap m)
      (D.hr₁ m) D.hr₂)
    (scalarCapPairIso p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
      p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (D.Lcap m) (D.hr₁ m) D.hr₂)
    (R.IX₁ m) (R.IX₀ m)

/-- **`ScalarKreinCore` with R3b discharged and R3c reduced to the exterior isometries.** -/
def ScalarKreinCore.ofCutDataExt (D : ScalarCutData p) (R : ScalarExteriorIsos D)
    (Ψ χ : ℕ → ℝ → ℝ)
    (hsplit : ∀ m, ∀ lam ∈ Ioi (0 : ℝ), D.Φ m lam = Ψ m lam + χ m lam)
    (hΨi : ∀ m, IntegrableOn (Ψ m) (Ioi 0)) (hχi : ∀ m, IntegrableOn (χ m) (Ioi 0))
    (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi 0))
    (hbound : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |Ψ m lam| ≤ g lam)
    (hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => Ψ m lam) atTop (𝓝 0)) :
    ScalarKreinCore p :=
  ScalarKreinCore.ofCutData D (scalarCutData_hδ D R) Ψ χ hsplit hΨi hχi g hg hbound hlim

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarCut
