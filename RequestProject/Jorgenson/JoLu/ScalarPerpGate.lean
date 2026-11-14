module

public import RequestProject.Jorgenson.JoLu.ScalarPerp
public import RequestProject.Jorgenson.JoLu.ScalarHS
public import RequestProject.Jorgenson.Gluing.GluingAssemblyPair

/-!
# R3e on `C⊥` wired into the scalar gate: the fields `g, hg, hbound, hlim`

For a `ScalarCutData p` with constant-mode frames `Z : ScalarSchurFrames D`, the `C⊥` part of the
Krein integrand is `Ψ_m = Σ± perpTrace` (`ScalarSchurFrames.Ψ`). Here:

* **`ScalarSchurFrames.abs_Ψ_le`**: from the `C⊥` comparisons `PerpComparison` of each fibre frame
  with the capped frame of the same base,
  `|Ψ_m(λ)| ≤ 2 (K² a M + K b)` on `(0, ∞)` (R3b, nuclearity of `R′`, is discharged by
  `ScalarHS.scalarCutData_hHS*`);
* **`ScalarSchurFrames.hbound_of_perp`**, **`hlim_of_perp`**: the fields `hbound`, `hlim` from an
  integrable `g ≥ 2 (K² a M + K b)` and `K² a M + K b → 0` pointwise;
* **`ScalarSchurFrames.toKreinCorePerp`**: `ScalarKreinCore p` with `Ψ, χ, hsplit, hΨi` (Schur
  identity), `hHS*` (R3b) and `g, hg, hbound, hlim` (this file) supplied;
* **`perpMajorant`**, **`ScalarSchurFrames.perp_fields_of_profile`**: the spin profiles
  (`capPairA`, `derivDecay`; `GluingAssemblyPair.matchedPair_hdd_core`) with constant `K₀, M₀`:
  the explicit integrable majorant
  `g = 4 c (1 + λ^{−1/2}) (1 + √λ) e^{−2√λ}`, `c = K₀² M₀ 64π + K₀ 16π (320 + 16 D₀)`,
  `hbound` (for all `m`) and `hlim`, from `ℓ_m ≥ 8`, `T_m ≥ 4`, `ℓ_m, T_m → ∞`;
* `ScalarSchurFrames.toKreinCoreProfile`: the core from the profile bounds.

The residual is the per-`(m, λ)` hypothesis `PerpComparison` with the spin profiles: the
twist-0 port of `CapDtNPair` / `CapRobinDerivPair` / `UniformGap` restricted to the modes
`ν = n ≠ 0` (`|ν| ≥ 1`), with a frame-compatible `X°` unitary.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarPerp

open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.GluingAssembly
open ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarSchurOpGate
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarAssembly
open ArithCoh.Jorgenson.JoLu.ScalarHS
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair

/-- The explicit integrable majorant of the profile version. -/
def perpMajorant (K₀ M₀ D₀ : ℝ) (lam : ℝ) : ℝ :=
  4 * (K₀ ^ 2 * M₀ * (64 * π) + K₀ * (16 * π * (320 + 16 * D₀))) *
    (1 + lam ^ (-(1 / 2 : ℝ))) * (1 + Real.sqrt lam) * Real.exp (-(2 * Real.sqrt lam))

theorem integrableOn_perpMajorant (K₀ M₀ D₀ : ℝ) :
    IntegrableOn (perpMajorant K₀ M₀ D₀) (Ioi 0) :=
  integrableOn_decayProfile _ two_pos

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀}

namespace ScalarSchurFrames

open ScalarSchurOpGate.ScalarSchurFrames

variable {D : ScalarCutData p} (Z : ScalarSchurFrames D) (K M a b : ℕ → ℝ → ℝ)

/-- **The `C⊥` pair bound**: `|Ψ_m(λ)| ≤ 2 (K² a M + K b)` on `(0, ∞)`. -/
theorem abs_Ψ_le
    (hcmp₁ : ∀ m lam, 0 < lam →
      PerpComparison (Z.E₁ m) (Z.E₁' m) lam (K m lam) (M m lam) (a m lam) (b m lam))
    (hcmp₀ : ∀ m lam, 0 < lam →
      PerpComparison (Z.E₀ m) (Z.E₀' m) lam (K m lam) (M m lam) (a m lam) (b m lam)) :
    ∀ m, ∀ lam ∈ Ioi (0 : ℝ),
      |Z.Ψ m lam| ≤ 2 * (K m lam ^ 2 * a m lam * M m lam + K m lam * b m lam) := by
  intro m lam (hlam : 0 < lam)
  have p₁ := (hcmp₁ m lam hlam).abs_perpTrace_sub_le hlam
    (ConstModeFrame.isNuclear_deriv_of_poissonHS (scalarCutData_hHSf₁ D m) hlam)
    (ConstModeFrame.isNuclear_deriv_of_poissonHS (scalarCutData_hHSc₁ D m) hlam)
  have p₀ := (hcmp₀ m lam hlam).abs_perpTrace_sub_le hlam
    (ConstModeFrame.isNuclear_deriv_of_poissonHS (scalarCutData_hHSf₀ D m) hlam)
    (ConstModeFrame.isNuclear_deriv_of_poissonHS (scalarCutData_hHSc₀ D m) hlam)
  have e : Z.Ψ m lam = ((Z.E₁ m).perpTrace lam - (Z.E₁' m).perpTrace lam) -
      ((Z.E₀ m).perpTrace lam - (Z.E₀' m).perpTrace lam) := by
    unfold ScalarSchurOpGate.ScalarSchurFrames.Ψ; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-- **The field `hbound`** from an integrable majorant of `2 (K² a M + K b)`. -/
theorem hbound_of_perp {g : ℝ → ℝ}
    (hcmp₁ : ∀ m lam, 0 < lam →
      PerpComparison (Z.E₁ m) (Z.E₁' m) lam (K m lam) (M m lam) (a m lam) (b m lam))
    (hcmp₀ : ∀ m lam, 0 < lam →
      PerpComparison (Z.E₀ m) (Z.E₀' m) lam (K m lam) (M m lam) (a m lam) (b m lam))
    (hdom : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ),
      2 * (K m lam ^ 2 * a m lam * M m lam + K m lam * b m lam) ≤ g lam) :
    ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |Z.Ψ m lam| ≤ g lam := by
  filter_upwards [hdom] with m hm lam hlam
  exact (abs_Ψ_le Z K M a b hcmp₁ hcmp₀ m lam hlam).trans (hm lam hlam)

/-- **The field `hlim`** from `K² a M + K b → 0` pointwise. -/
theorem hlim_of_perp
    (hcmp₁ : ∀ m lam, 0 < lam →
      PerpComparison (Z.E₁ m) (Z.E₁' m) lam (K m lam) (M m lam) (a m lam) (b m lam))
    (hcmp₀ : ∀ m lam, 0 < lam →
      PerpComparison (Z.E₀ m) (Z.E₀' m) lam (K m lam) (M m lam) (a m lam) (b m lam))
    (hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto
      (fun m => K m lam ^ 2 * a m lam * M m lam + K m lam * b m lam) atTop (𝓝 0)) :
    ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => Z.Ψ m lam) atTop (𝓝 0) := by
  intro lam hlam
  have h2 := (hlim lam hlam).const_mul 2
  rw [mul_zero] at h2
  refine squeeze_zero_norm (fun m => ?_) h2
  rw [Real.norm_eq_abs]
  exact abs_Ψ_le Z K M a b hcmp₁ hcmp₀ m lam hlam

/-- **The Krein core with the `C⊥` fields from `PerpComparison`.** Remaining inputs: `hδ`
(R3c), integrability of `Φ_m`, `χ_m`, and the comparisons with their majorant. -/
def toKreinCorePerp
    (hδ : ∀ m lam (hlam : 0 < lam)
      (T₁ : Gluing.SpectralInputs.KreinSpectralInputs (D.F₁ m) lam hlam)
      (T₀ : Gluing.SpectralInputs.KreinSpectralInputs (D.F₀ m) lam hlam)
      (T₁' : Gluing.SpectralInputs.KreinSpectralInputs (D.C₁ m) lam hlam)
      (T₀' : Gluing.SpectralInputs.KreinSpectralInputs (D.C₀ m) lam hlam),
      ∀ t, 0 < t → Archimedean.HeatZetaBridge.spectralTrace T₁.m t -
        Archimedean.HeatZetaBridge.spectralTrace T₀.m t -
        Archimedean.HeatZetaBridge.spectralTrace T₁'.m t +
        Archimedean.HeatZetaBridge.spectralTrace T₀'.m t = 0)
    (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0)) (hχ : ∀ m, IntegrableOn (Z.χ m) (Ioi 0))
    (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi 0))
    (hcmp₁ : ∀ m lam, 0 < lam →
      PerpComparison (Z.E₁ m) (Z.E₁' m) lam (K m lam) (M m lam) (a m lam) (b m lam))
    (hcmp₀ : ∀ m lam, 0 < lam →
      PerpComparison (Z.E₀ m) (Z.E₀' m) lam (K m lam) (M m lam) (a m lam) (b m lam))
    (hdom : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ),
      2 * (K m lam ^ 2 * a m lam * M m lam + K m lam * b m lam) ≤ g lam)
    (hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto
      (fun m => K m lam ^ 2 * a m lam * M m lam + K m lam * b m lam) atTop (𝓝 0)) :
    ScalarKreinCore p :=
  Z.toKreinCore (scalarCutData_hHSf₁ D) (scalarCutData_hHSf₀ D) (scalarCutData_hHSc₁ D)
    (scalarCutData_hHSc₀ D) hδ hΦ hχ g hg (hbound_of_perp Z K M a b hcmp₁ hcmp₀ hdom)
    (hlim_of_perp Z K M a b hcmp₁ hcmp₀ hlim)

/-! ### The spin profiles -/

variable (ℓ T : ℕ → ℝ) (K₀ M₀ D₀ : ℝ)

/-- **`hbound`, `hlim` from the spin profiles.** With constant `K₀, M₀ ≥ 0`, `D₀ ≥ 0`,
`a_m(λ) = capPairA ℓ_m T_m λ`, `b_m(λ) = derivDecay ℓ_m T_m D₀ λ`, `ℓ_m ≥ 8`, `T_m ≥ 4` and
`ℓ_m, T_m → ∞`: `|Ψ_m| ≤ perpMajorant K₀ M₀ D₀` for every `m` and `Ψ_m → 0` pointwise. -/
theorem perp_fields_of_profile (hK : 0 ≤ K₀) (hM : 0 ≤ M₀) (hD : 0 ≤ D₀)
    (hℓ : ∀ m, 8 ≤ ℓ m) (hT : ∀ m, 4 ≤ T m)
    (hℓ' : Tendsto ℓ atTop atTop) (hT' : Tendsto T atTop atTop)
    (hcmp₁ : ∀ m lam, 0 < lam → PerpComparison (Z.E₁ m) (Z.E₁' m) lam K₀ M₀
      (capPairA (ℓ m) (T m) lam) (derivDecay (ℓ m) (T m) D₀ lam))
    (hcmp₀ : ∀ m lam, 0 < lam → PerpComparison (Z.E₀ m) (Z.E₀' m) lam K₀ M₀
      (capPairA (ℓ m) (T m) lam) (derivDecay (ℓ m) (T m) D₀ lam)) :
    (∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ), |Z.Ψ m lam| ≤ perpMajorant K₀ M₀ D₀ lam) ∧
      ∀ lam ∈ Ioi (0 : ℝ), Tendsto (fun m => Z.Ψ m lam) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  set c := K₀ ^ 2 * M₀ * (64 * π) + K₀ * (16 * π * (320 + 16 * D₀)) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨hbound_of_perp Z (fun _ _ => K₀) (fun _ _ => M₀) (fun m lam => capPairA (ℓ m) (T m) lam)
      (fun m lam => derivDecay (ℓ m) (T m) D₀ lam) hcmp₁ hcmp₀ ?_,
    hlim_of_perp Z (fun _ _ => K₀) (fun _ _ => M₀) (fun m lam => capPairA (ℓ m) (T m) lam)
      (fun m lam => derivDecay (ℓ m) (T m) D₀ lam) hcmp₁ hcmp₀ ?_⟩
  · refine Eventually.of_forall fun m lam (hlam : 0 < lam) => ?_
    set φ := (1 + Real.sqrt (4 * lam)) * Real.exp (-Real.sqrt (4 * lam)) with hφ
    have h1 := comparison_le_of_bounds hK le_rfl hM le_rfl (capPairA_nonneg _ _ _)
      (capPairA_le_profile (lam := lam) (hℓ m) (hT m)) (derivDecay_nonneg _ _ lam hD)
      (derivDecay_le (D := D₀) (lam := lam) (hℓ m) (hT m) hD)
    have h2 := sqrtProfile_le hlam
    have e : 2 * (K₀ ^ 2 * M₀ * (64 * π * φ) + K₀ * (16 * π * (320 + 16 * D₀) * φ)) =
        2 * c * φ := by rw [hc]; ring
    rw [e] at h1
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * c)
    calc 2 * c * φ ≤ 2 * c * (2 * (1 + lam ^ (-(1 / 2 : ℝ))) * (1 + Real.sqrt lam) *
          Real.exp (-(2 * Real.sqrt lam))) := this
      _ = perpMajorant K₀ M₀ D₀ lam := by rw [perpMajorant, ← hc]; ring
  · intro lam _
    have ha := tendsto_capPairA hℓ' hT' lam
    have hb := tendsto_derivDecay hℓ' hT' D₀ lam
    have h := ((ha.const_mul (K₀ ^ 2)).mul_const M₀).add (hb.const_mul K₀)
    simpa using h

/-- **The Krein core from the spin profiles on `C⊥`.** -/
def toKreinCoreProfile
    (hδ : ∀ m lam (hlam : 0 < lam)
      (T₁ : Gluing.SpectralInputs.KreinSpectralInputs (D.F₁ m) lam hlam)
      (T₀ : Gluing.SpectralInputs.KreinSpectralInputs (D.F₀ m) lam hlam)
      (T₁' : Gluing.SpectralInputs.KreinSpectralInputs (D.C₁ m) lam hlam)
      (T₀' : Gluing.SpectralInputs.KreinSpectralInputs (D.C₀ m) lam hlam),
      ∀ t, 0 < t → Archimedean.HeatZetaBridge.spectralTrace T₁.m t -
        Archimedean.HeatZetaBridge.spectralTrace T₀.m t -
        Archimedean.HeatZetaBridge.spectralTrace T₁'.m t +
        Archimedean.HeatZetaBridge.spectralTrace T₀'.m t = 0)
    (hΦ : ∀ m, IntegrableOn (D.Φ m) (Ioi 0)) (hχ : ∀ m, IntegrableOn (Z.χ m) (Ioi 0))
    (hK : 0 ≤ K₀) (hM : 0 ≤ M₀) (hD : 0 ≤ D₀)
    (hℓ : ∀ m, 8 ≤ ℓ m) (hT : ∀ m, 4 ≤ T m)
    (hℓ' : Tendsto ℓ atTop atTop) (hT' : Tendsto T atTop atTop)
    (hcmp₁ : ∀ m lam, 0 < lam → PerpComparison (Z.E₁ m) (Z.E₁' m) lam K₀ M₀
      (capPairA (ℓ m) (T m) lam) (derivDecay (ℓ m) (T m) D₀ lam))
    (hcmp₀ : ∀ m lam, 0 < lam → PerpComparison (Z.E₀ m) (Z.E₀' m) lam K₀ M₀
      (capPairA (ℓ m) (T m) lam) (derivDecay (ℓ m) (T m) D₀ lam)) :
    ScalarKreinCore p :=
  Z.toKreinCore (scalarCutData_hHSf₁ D) (scalarCutData_hHSf₀ D) (scalarCutData_hHSc₁ D)
    (scalarCutData_hHSc₀ D) hδ hΦ hχ (perpMajorant K₀ M₀ D₀) (integrableOn_perpMajorant K₀ M₀ D₀)
    (perp_fields_of_profile Z ℓ T K₀ M₀ D₀ hK hM hD hℓ hT hℓ' hT' hcmp₁ hcmp₀).1
    (perp_fields_of_profile Z ℓ T K₀ M₀ D₀ hK hM hD hℓ hT hℓ' hT' hcmp₁ hcmp₀).2

end ScalarSchurFrames

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarPerp
