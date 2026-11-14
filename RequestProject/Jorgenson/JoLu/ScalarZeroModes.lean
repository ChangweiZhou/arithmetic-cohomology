module

public import RequestProject.Jorgenson.JoLu.ScalarZeroAtlas

/-!
# R3e-C0, 4-mode version: `ScalarConstZeroModes4 D` for connected surfaces

For the scalar fibre form (`scalarFibreForm`, two twist-`0` circles in the plumbing neck) and the
scalar capped form (`scalarCappedForm`, twist-`0` circles in both marked disks) of a connected
surface:

* the Krein spectral inputs at `s = 1` (R3b, `scalarFibre_kreinSpectralInputs`,
  `scalarCapped_kreinSpectralInputs`) have `ℓ₂ > 0`, since `θ_F = 2 θ` and the AtlasPort scalar
  Laplacian has exactly one zero mode (`scalarFibre_zeroModes_card`,
  `scalarCapped_zeroModes_card`; `ScalarZero.ℓ_two_pos`);
* **`fibreZeroModeData4`**, **`cappedZeroModeData4`**: `ZeroModeData4 F constVec4` with
  `u₀ = 1`, `u₁ = i·1`, `Z = ∅`, `κ = ℓ₂` (`ScalarZero.atlasZeroModeData4`), masses `= vol`
  (`fibreZeroModeData4_mass₀` etc.);
* **`scalarConstZeroModes4 D`**: `ScalarConstZeroModes4 D` for every `D : ScalarCutData p` with
  connected `X₁`, `X₀`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarZero

open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarFour
open ArithCoh.Jorgenson.JoLu.ScalarAssembly ArithCoh.Jorgenson.JoLu.ScalarHS

/-! ### The flat-neck fibre -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (hP : PoissonHS (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂))

/-- The spectral inputs of the scalar fibre form at `s = 1` (chosen). -/
def fibreInputs : KreinSpectralInputs (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂)
    1 one_pos :=
  Classical.choose (scalarFibre_kreinSpectralInputs B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ hP
    one_pos)

theorem fibreInputs_ℓ_two_pos [ConnectedSpace X] :
    0 < (fibreInputs B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ hP).ℓ 2 :=
  ℓ_two_pos _ (complexFibreIntegratedHeatSpectralControl _ _ _ _)
    (scalarFibre_zeroModes_card B τ S hcharts hfirst hsecond A)
    (Classical.choose_spec (scalarFibre_kreinSpectralInputs B τ S hcharts hfirst hsecond A h₁
      h₁₂ h₂ hP one_pos))

/-- **The 4-mode zero-mode data of the scalar fibre form** (connected base). -/
def fibreZeroModeData4 [ConnectedSpace X] :
    ZeroModeData4 (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) constVec4 :=
  atlasZeroModeData4 (plumbingLineAtlas_isScalar B τ S hcharts hfirst hsecond A) _ _ _
    (plumbingScalarTwoCircleCut B τ S hcharts hfirst hsecond A ρ₁ ρ₂ h₁ h₁₂ h₂).c₁
    (plumbingScalarTwoCircleCut B τ S hcharts hfirst hsecond A ρ₁ ρ₂ h₁ h₁₂ h₂).c₂ rfl rfl
    _ (twoTrace_surjective _ _ _ _) (twoTrace_fst _ _ _ _) (twoTrace_snd _ _ _ _)
    (fibreInputs B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ hP)
    (fibreInputs_ℓ_two_pos B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ hP)

theorem fibreZeroModeData4_mass₀ [ConnectedSpace X] :
    (fibreZeroModeData4 B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ hP).mass₀ =
      Lemma62Surface.vol (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingPartition B τ S hcharts hfirst hsecond A)
        (flatScalarArea B τ S hcharts hfirst hsecond A) :=
  atlasZeroModeData4_mass₀ _ _ _ _ _ _ rfl rfl _ _ _ _ _ _
    (plumbingUnitMetric_weight B τ S hcharts hfirst hsecond A)

theorem fibreZeroModeData4_mass₁ [ConnectedSpace X] :
    (fibreZeroModeData4 B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ hP).mass₁ =
      Lemma62Surface.vol (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingPartition B τ S hcharts hfirst hsecond A)
        (flatScalarArea B τ S hcharts hfirst hsecond A) :=
  atlasZeroModeData4_mass₁ _ _ _ _ _ _ rfl rfl _ _ _ _ _ _
    (plumbingUnitMetric_weight B τ S hcharts hfirst hsecond A)

end Fibre

/-! ### The matched capped base -/

section Capped

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) (L : ℝ)
  {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀) (h₂ : r₀ < 1 / 4)
  (hP : PoissonHS (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂))

theorem baseLineAtlas_isScalar : IsScalarAtlas (CitedInputs.baseLineAtlas S hcharts A) := by
  unfold CitedInputs.baseLineAtlas; exact scalarLineAtlas_isScalar _ _ _

/-- The spectral inputs of the scalar capped form at `s = 1` (chosen). -/
def cappedInputs : KreinSpectralInputs (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂)
    1 one_pos :=
  Classical.choose (scalarCapped_kreinSpectralInputs B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂ hP
    one_pos)

theorem cappedInputs_ℓ_two_pos [ConnectedSpace X] :
    0 < (cappedInputs B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂ hP).ℓ 2 :=
  ℓ_two_pos _ (complexFibreIntegratedHeatSpectralControl _ _ _ _)
    (scalarCapped_zeroModes_card B S hcharts A e₁ e₂ he₁ he₂ L)
    (Classical.choose_spec (scalarCapped_kreinSpectralInputs B S hcharts A e₁ e₂ he₁ he₂ L h₁
      h₂ hP one_pos))

/-- **The 4-mode zero-mode data of the scalar capped form** (connected base). -/
def cappedZeroModeData4 [ConnectedSpace X] :
    ZeroModeData4 (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂) constVec4 :=
  atlasZeroModeData4 (baseLineAtlas_isScalar S hcharts A) _ _ _
    (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂).c₁
    (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂).c₂ rfl rfl
    _ (tcTrace_surjective _ _ _ _) (tcTrace_fst _ _ _ _) (tcTrace_snd _ _ _ _)
    (cappedInputs B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂ hP)
    (cappedInputs_ℓ_two_pos B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂ hP)

theorem cappedZeroModeData4_mass₀ [ConnectedSpace X] :
    (cappedZeroModeData4 B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂ hP).mass₀ =
      Lemma62Surface.vol (CitedInputs.baseLineAtlas S hcharts A)
        (CitedInputs.basePartition S hcharts A)
        (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L) :=
  atlasZeroModeData4_mass₀ _ _ _ _ _ _ rfl rfl _ _ _ _ _ _ (fun _ _ => rfl)

theorem cappedZeroModeData4_mass₁ [ConnectedSpace X] :
    (cappedZeroModeData4 B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂ hP).mass₁ =
      Lemma62Surface.vol (CitedInputs.baseLineAtlas S hcharts A)
        (CitedInputs.basePartition S hcharts A)
        (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L) :=
  atlasZeroModeData4_mass₁ _ _ _ _ _ _ rfl rfl _ _ _ _ _ _ (fun _ _ => rfl)

end Capped

/-! ### The pair -/

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀}

/-- **R3e-C0, 4-mode version, discharged for connected surfaces**: the zero-mode data
(`u₀ = 1`, `u₁ = i·1`, `Z = ∅`, Poincaré gap `κ = ℓ₂ > 0`) of the four scalar forms of any
`ScalarCutData p`, at every `m`. -/
def scalarConstZeroModes4 (D : ScalarCutData p) [ConnectedSpace X₁] [ConnectedSpace X₀] :
    ScalarConstZeroModes4 D where
  Y₁ m := fibreZeroModeData4 p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ (D.hρ₁ m)
    (D.hρ₁₂ m) (D.hρ₂ m) (scalarCutData_hHSf₁ D m)
  Y₀ m := fibreZeroModeData4 p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ (D.hρ₁ m)
    (D.hρ₁₂ m) (D.hρ₂ m) (scalarCutData_hHSf₀ D m)
  Y₁' m := cappedZeroModeData4 p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ (D.Lcap m)
    (D.hr₁ m) D.hr₂ (scalarCutData_hHSc₁ D m)
  Y₀' m := cappedZeroModeData4 p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (D.Lcap m)
    (D.hr₁ m) D.hr₂ (scalarCutData_hHSc₀ D m)

/-- The masses of `scalarConstZeroModes4 D` are the areas (`Lemma62Surface.vol`). -/
theorem scalarConstZeroModes4_mass (D : ScalarCutData p) [ConnectedSpace X₁] [ConnectedSpace X₀]
    (m : ℕ) :
    ((scalarConstZeroModes4 D).Y₁ m).mass₀ = ((scalarConstZeroModes4 D).Y₁ m).mass₁ ∧
    ((scalarConstZeroModes4 D).Y₀ m).mass₀ = ((scalarConstZeroModes4 D).Y₀ m).mass₁ ∧
    ((scalarConstZeroModes4 D).Y₁' m).mass₀ = ((scalarConstZeroModes4 D).Y₁' m).mass₁ ∧
    ((scalarConstZeroModes4 D).Y₀' m).mass₀ = ((scalarConstZeroModes4 D).Y₀' m).mass₁ :=
  ⟨(fibreZeroModeData4_mass₀ ..).trans (fibreZeroModeData4_mass₁ ..).symm,
    (fibreZeroModeData4_mass₀ ..).trans (fibreZeroModeData4_mass₁ ..).symm,
    (cappedZeroModeData4_mass₀ ..).trans (cappedZeroModeData4_mass₁ ..).symm,
    (cappedZeroModeData4_mass₀ ..).trans (cappedZeroModeData4_mass₁ ..).symm⟩

theorem scalarConstZeroModes4_mass₀_Y₁ (D : ScalarCutData p) [ConnectedSpace X₁]
    [ConnectedSpace X₀] (m : ℕ) :
    ((scalarConstZeroModes4 D).Y₁ m).mass₀ =
      Lemma62Surface.vol (plumbingLineAtlas p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
        (plumbingPartition p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
        (flatScalarArea p.B₁ (p.τ m) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁) :=
  fibreZeroModeData4_mass₀ ..

theorem scalarConstZeroModes4_mass₀_Y₀ (D : ScalarCutData p) [ConnectedSpace X₁]
    [ConnectedSpace X₀] (m : ℕ) :
    ((scalarConstZeroModes4 D).Y₀ m).mass₀ =
      Lemma62Surface.vol (plumbingLineAtlas p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
        (plumbingPartition p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
        (flatScalarArea p.B₀ (p.τ m) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀) :=
  fibreZeroModeData4_mass₀ ..

theorem scalarConstZeroModes4_mass₀_Y₁' (D : ScalarCutData p) [ConnectedSpace X₁]
    [ConnectedSpace X₀] (m : ℕ) :
    ((scalarConstZeroModes4 D).Y₁' m).mass₀ =
      Lemma62Surface.vol (CitedInputs.baseLineAtlas p.S₁ p.hcharts₁ p.A₁)
        (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁)
        (matchedScalarArea p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ (D.Lcap m)) :=
  cappedZeroModeData4_mass₀ ..

theorem scalarConstZeroModes4_mass₀_Y₀' (D : ScalarCutData p) [ConnectedSpace X₁]
    [ConnectedSpace X₀] (m : ℕ) :
    ((scalarConstZeroModes4 D).Y₀' m).mass₀ =
      Lemma62Surface.vol (CitedInputs.baseLineAtlas p.S₀ p.hcharts₀ p.A₀)
        (CitedInputs.basePartition p.S₀ p.hcharts₀ p.A₀)
        (matchedScalarArea p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ (D.Lcap m)) :=
  cappedZeroModeData4_mass₀ ..

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarZero
