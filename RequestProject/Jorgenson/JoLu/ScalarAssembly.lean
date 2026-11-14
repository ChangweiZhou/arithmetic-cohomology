module

public import RequestProject.Jorgenson.JoLu.ScalarDirichlet
public import RequestProject.Jorgenson.JoLu.ScalarSplit
public import RequestProject.Jorgenson.ForwardJorgensonM0v8

/-!
# R4: the scalar gate `GluingGateScalarMatched` from named Krein residuals

For a geometric one-node pair `p` with connected bases this file assembles R3a (scalar forms,
`ScalarForms`), R3d (Laplace identity with zero modes, `ScalarLaplace`) and the shape of R3e
(the constant-mode Schur block treated by hand, the rest by dominated convergence). The output
is the limit `hdd` of the scalar double difference `scalarDD` (structure constants
`c = log det* − log vol`).

**`ScalarCutData p`**: cap lengths `Lcap m`, fibre cut radii `4|τ_m| < ρ₁ m < ρ₂ m < ¼`, and a
cap cut radius `√2·capRadius(Lcap m) < r₀ < ¼`. It defines the four scalar forms (`D.F₁`,
`D.F₀`, `D.C₁`, `D.C₀`) and the integrand `D.Φ m λ = Σ± kreinTrace` (`ConvergenceLaplace`).

**`ScalarPairResiduals p`** (the named residuals):

* `hHS` (**R3b**): `PoissonHS` for the four forms, for every `m`;
* `hδ` (**R3c**): Dirichlet cancellation for every choice of spectral inputs.
  `ScalarDirichlet.scalar_hδ` reduces it to the concrete scalar splittings and `X°` isometries;
* `Ψ`, `χ`, `hsplit` (**R3e**): `Φ_m = Ψ_m + χ_m` on `(0, ∞)`. Here `χ_m = Σ± ∂_λ log det s_i`
  is the 2×2 constant-mode Schur block and `Ψ_m` the trace on `C⊥`. Both are integrable;
* `g`, `hbound`, `hlim` (**R3e, C⊥ part**): `Ψ_m → 0` pointwise, with an integrable majorant
  `g` (eventually in `m`). This is the `C⊥` analogue of the spin `PairComparison` bounds;
* `hzero` (**R3e, C part, with R1/R2 merged**):
  `−½ ∫ χ_m − Σ± log vol(m) → 0`, the explicit Schur-block computation.

Proved here:

* **`ScalarPairResiduals.logDet_eq`**: eventually
  `scalarLogDetDD = −½ ∫ (Ψ_m + χ_m)` (R3d, with `hlead`/`hconst` from T7 and one zero mode per
  surface);
* **`ScalarPairResiduals.hdd`**: `scalarDD p Lcap → 0`;
* **`ScalarKreinResiduals S`**, **`gluingGateScalarMatched_of_residuals`**,
  **`jorgenson_theorem_3_13_M0v8_scalarKrein`**: M0v8 with `Gs` replaced by the named scalar
  residuals.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarAssembly

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.CappedHS ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarLaplace

/-- Dominated convergence for `ℓ m = −½ ∫ Ψ_m + κ_m` with `κ_m → 0`. -/
theorem tendsto_of_eq_neg_half_integral_add {ld κ : ℕ → ℝ} {Ψ : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (heq : ∀ᶠ m in atTop, ld m = -(1 / 2) * (∫ lam in Ioi 0, Ψ m lam) + κ m)
    (hΨi : ∀ᶠ m in atTop, IntegrableOn (Ψ m) (Ioi 0))
    (hg : IntegrableOn g (Ioi 0))
    (hbound : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |Ψ m lam| ≤ g lam)
    (hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => Ψ m lam) atTop (𝓝 0))
    (hκ : Tendsto κ atTop (𝓝 0)) :
    Tendsto ld atTop (𝓝 0) := by
  have hΨ := (tendsto_setIntegral_Ioi_of_dominated
    (hΨi.mono fun m hm => hm.aestronglyMeasurable) hg hbound hlim).const_mul (-(1 / 2))
  rw [mul_zero] at hΨ
  have hsum := hΨ.add hκ
  rw [add_zero] at hsum
  exact hsum.congr' (heq.mono fun m hm => hm.symm)

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)

/-- **The cut data of the scalar pair**: cap lengths and the fibre / cap cut radii. -/
structure ScalarCutData where
  Lcap : ℕ → ℝ
  ρ₁ : ℕ → ℝ
  ρ₂ : ℕ → ℝ
  hρ₁ : ∀ m, 4 * ‖(p.τ m).value‖ < ρ₁ m
  hρ₁₂ : ∀ m, ρ₁ m < ρ₂ m
  hρ₂ : ∀ m, ρ₂ m < 1 / 4
  r₀ : ℝ
  hr₁ : ∀ m, Real.sqrt 2 * capRadius (Lcap m) < r₀
  hr₂ : r₀ < 1 / 4

namespace ScalarCutData

variable {p} (D : ScalarCutData p)

/-- The scalar form of the flat-neck fibre of member 1 at `τ_m`. -/
abbrev F₁ (m : ℕ) :=
  scalarFibreForm p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ (D.hρ₁ m) (D.hρ₁₂ m)
    (D.hρ₂ m)

/-- The scalar form of the flat-neck fibre of member 0 at `τ_m`. -/
abbrev F₀ (m : ℕ) :=
  scalarFibreForm p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ (D.hρ₁ m) (D.hρ₁₂ m)
    (D.hρ₂ m)

/-- The scalar form of the matched capped base of member 1 at cap length `Lcap m`. -/
abbrev C₁ (m : ℕ) :=
  scalarCappedForm p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ (D.Lcap m) (D.hr₁ m) D.hr₂

/-- The scalar form of the matched capped base of member 0 at cap length `Lcap m`. -/
abbrev C₀ (m : ℕ) :=
  scalarCappedForm p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (D.Lcap m) (D.hr₁ m) D.hr₂

/-- **The Krein integrand** `Φ_m(λ) = Σ± Tr(R(λ)⁻¹ R′(λ))` of the four scalar forms. -/
def Φ (m : ℕ) (lam : ℝ) : ℝ :=
  kreinTrace (D.F₁ m) lam - kreinTrace (D.F₀ m) lam - kreinTrace (D.C₁ m) lam +
    kreinTrace (D.C₀ m) lam

end ScalarCutData

/-- **The Krein core of the scalar residuals of one pair** (R3b, R3c, the `C⊥` part of R3e and
the split of the integrand). -/
structure ScalarKreinCore extends ScalarCutData p where
  /-- R3b: Hilbert–Schmidt Poisson operators. -/
  hHSf₁ : ∀ m, PoissonHS (toScalarCutData.F₁ m)
  hHSf₀ : ∀ m, PoissonHS (toScalarCutData.F₀ m)
  hHSc₁ : ∀ m, PoissonHS (toScalarCutData.C₁ m)
  hHSc₀ : ∀ m, PoissonHS (toScalarCutData.C₀ m)
  /-- R3c: Dirichlet cancellation (see `ScalarDirichlet.scalar_hδ`). -/
  hδ : ∀ m lam (hlam : 0 < lam) (T₁ : KreinSpectralInputs (toScalarCutData.F₁ m) lam hlam)
    (T₀ : KreinSpectralInputs (toScalarCutData.F₀ m) lam hlam)
    (T₁' : KreinSpectralInputs (toScalarCutData.C₁ m) lam hlam)
    (T₀' : KreinSpectralInputs (toScalarCutData.C₀ m) lam hlam),
    ∀ t, 0 < t → spectralTrace T₁.m t - spectralTrace T₀.m t - spectralTrace T₁'.m t +
      spectralTrace T₀'.m t = 0
  /-- R3e: the `C⊥` part of the Krein integrand. -/
  Ψ : ℕ → ℝ → ℝ
  /-- R3e: the constant-mode (2×2 Schur block) part of the Krein integrand. -/
  χ : ℕ → ℝ → ℝ
  hsplit : ∀ m, ∀ lam ∈ Ioi (0 : ℝ), toScalarCutData.Φ m lam = Ψ m lam + χ m lam
  hΨi : ∀ m, IntegrableOn (Ψ m) (Ioi 0)
  hχi : ∀ m, IntegrableOn (χ m) (Ioi 0)
  /-- R3e, `C⊥`: integrable majorant and pointwise decay. -/
  g : ℝ → ℝ
  hg : IntegrableOn g (Ioi 0)
  hbound : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |Ψ m lam| ≤ g lam
  hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => Ψ m lam) atTop (𝓝 0)

/-- **The named scalar residuals of one pair** (R3b, R3c, R3e; R1/R2 merged into `hzero`). -/
structure ScalarPairResiduals extends ScalarKreinCore p where
  /-- R3e, `C` (with the volume terms R1/R2): the explicit Schur-block limit. -/
  hzero : Tendsto (fun m => -(1 / 2) * (∫ lam in Ioi 0, χ m lam) -
    scalarLogVolDD p Lcap m) atTop (𝓝 0)

namespace ScalarKreinCore

variable {p} (R : ScalarKreinCore p)

set_option maxHeartbeats 4000000 in
/-- The four-surface Laplace inputs of the scalar forms at `m`, from R3b and R3c. -/
theorem laplaceInputs (m : ℕ) :
    FourSurfaceLaplaceInputs
      (plumbingPartition p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
      (flatScalarArea p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
      (plumbingUnitMetric p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
      (plumbingPartition p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
      (flatScalarArea p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
      (plumbingUnitMetric p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
      (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁)
      (matchedScalarArea p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ (R.Lcap m))
      (CitedInputs.baseUnitMetric p.S₁ p.hcharts₁ p.A₁)
      (CitedInputs.basePartition p.S₀ p.hcharts₀ p.A₀)
      (matchedScalarArea p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (R.Lcap m))
      (CitedInputs.baseUnitMetric p.S₀ p.hcharts₀ p.A₀)
      (R.F₁ m) (R.F₀ m) (R.C₁ m) (R.C₀ m) := by
  intro lam hlam
  obtain ⟨T₁, h₁⟩ := scalarFibre_kreinSpectralInputs _ _ _ _ _ _ _ _ _ _ (R.hHSf₁ m) hlam
  obtain ⟨T₀, h₀⟩ := scalarFibre_kreinSpectralInputs _ _ _ _ _ _ _ _ _ _ (R.hHSf₀ m) hlam
  obtain ⟨T₁', h₁'⟩ := scalarCapped_kreinSpectralInputs _ _ _ _ _ _ _ _ _ _ _ (R.hHSc₁ m) hlam
  obtain ⟨T₀', h₀'⟩ := scalarCapped_kreinSpectralInputs _ _ _ _ _ _ _ _ _ _ _ (R.hHSc₀ m) hlam
  exact ⟨T₁, T₀, T₁', T₀', h₁, h₀, h₁', h₀', R.hδ m lam hlam T₁ T₀ T₁' T₀'⟩

set_option maxHeartbeats 4000000 in
/-- **R3d on the scalar pair**: eventually `scalarLogDetDD = −½ ∫₀^∞ (Ψ_m + χ_m)`. -/
theorem logDet_eq [ConnectedSpace X₁] [ConnectedSpace X₀] :
    ∀ᶠ m in atTop, scalarLogDetDD p R.Lcap m =
      -(1 / 2) * ∫ lam in Ioi 0, (R.Ψ m lam + R.χ m lam) := by
  filter_upwards [R.hbound] with m hm
  have hcard := zeroModeCancel_of_one _ _ _ _ _ _ _ _ _ _ _ _
    (scalarFibre_zeroModes_card p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
    (scalarFibre_zeroModes_card p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
    (scalarCapped_zeroModes_card p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ (R.Lcap m))
    (scalarCapped_zeroModes_card p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (R.Lcap m))
  have hbd : ∀ lam ∈ Ioi (0 : ℝ), |kreinTrace (R.F₁ m) lam - kreinTrace (R.F₀ m) lam -
      kreinTrace (R.C₁ m) lam + kreinTrace (R.C₀ m) lam| ≤
        R.g lam + |R.χ m lam| := by
    intro lam hlam
    have e := R.hsplit m lam hlam
    unfold ScalarCutData.Φ at e
    rw [e]
    exact (abs_add_le _ _).trans (by linarith [hm lam hlam])
  have hgi : IntegrableOn (fun lam => R.g lam + |R.χ m lam|) (Ioi 0) :=
    R.hg.add (R.hχi m).abs
  have h := atlas_logDet_doubleDifference_zeroModes_of_bound _ _ _ _ _ _ _ _ _ _ _ _ hcard
    (R.laplaceInputs m) hgi hbd
  have hc : ∫ lam in Ioi 0, (kreinTrace (R.F₁ m) lam - kreinTrace (R.F₀ m) lam -
      kreinTrace (R.C₁ m) lam + kreinTrace (R.C₀ m) lam) =
      ∫ lam in Ioi 0, (R.Ψ m lam + R.χ m lam) :=
    setIntegral_congr_fun measurableSet_Ioi fun lam hlam => R.hsplit m lam hlam
  rw [hc] at h
  unfold scalarLogDetDD flatLogDet₁ flatLogDet₀ mcapLogDet₁ mcapLogDet₀ Lemma62Surface.logDet
  exact h.2

end ScalarKreinCore

namespace ScalarPairResiduals

variable {p} (R : ScalarPairResiduals p)

/-- **The scalar double-difference limit of the pair** from the named residuals. -/
theorem hdd [ConnectedSpace X₁] [ConnectedSpace X₀] :
    Tendsto (scalarDD p R.Lcap) atTop (𝓝 0) := by
  refine tendsto_of_eq_neg_half_integral_add (Ψ := R.Ψ) (g := R.g)
    (κ := fun m => -(1 / 2) * (∫ lam in Ioi 0, R.χ m lam) - scalarLogVolDD p R.Lcap m) ?_
    (Eventually.of_forall R.hΨi) R.hg R.hbound R.hlim R.hzero
  filter_upwards [R.toScalarKreinCore.logDet_eq] with m hm
  rw [scalarDD_eq_sub, hm, integral_add (R.hΨi m) (R.hχi m)]
  ring

include R in
/-- **C3 of the pair** from the named scalar residuals. -/
theorem c3 [ConnectedSpace X₁] [ConnectedSpace X₀] : p.C3 :=
  c3_of_scalarDD p R.Lcap R.hdd

end ScalarPairResiduals

end Pair

/-! ### On a supply -/

/-- **The named scalar residuals on a supply**: `ScalarPairResiduals` for every supplied pair. -/
def ScalarKreinResiduals (S : SupplyOfPairs) : Type :=
  ∀ n, ScalarPairResiduals (S.geom n).pair

/-- **The scalar gate from the named residuals.** -/
def gluingGateScalarMatched_of_residuals (S : SupplyOfPairs) (R : ScalarKreinResiduals S) :
    GluingGateScalarMatched S where
  Lcap n := (R n).Lcap
  hdd n := (R n).hdd

section M0v8

open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.ForwardJorgensonM0v3
open ArithCoh.Jorgenson.ForwardJorgensonM0v4 ArithCoh.Jorgenson.ForwardJorgensonM0v7
open ArithCoh.Jorgenson.Degeneration.TowerFayFinal

/-- **Milestone M0v8 with `Gs` replaced by the named scalar Krein residuals.** -/
theorem jorgenson_theorem_3_13_M0v8_scalarKrein (hD : CitedDeligne)
    (R : ScalarKreinResiduals towerSupply7)
    (T : CitedThetaEvV3 towerSupply7 towerFay7)
    (X : GeometricSurface) (hX : M0ClassV2 X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  ForwardJorgensonM0v8.jorgenson_theorem_3_13_M0v8 hD
    (gluingGateScalarMatched_of_residuals _ R) T X hX

end M0v8

end ArithCoh.Jorgenson.JoLu.ScalarAssembly
