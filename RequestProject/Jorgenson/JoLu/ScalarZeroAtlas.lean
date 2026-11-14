module

public import RequestProject.Jorgenson.JoLu.ScalarZeroGap
public import RequestProject.Jorgenson.JoLu.ScalarFourGate
public import RequestProject.Jorgenson.Surface.AtlasScalarPolyakov
public import RequestProject.Jorgenson.Surface.AtlasPort.ForwardJorgensonLemma62Surface

/-!
# R3e-C0 on an AtlasPort scalar form: `u₀ = 1`, `u₁ = i·1` and their traces

On a scalar atlas (`IsScalarAtlas`) let `oneGraph` be the constant section `1` in the completed
graph `complexFibreIntegratedGlobalGraph`. For the realified AtlasPort form
`atlasClosedForm 𝔛 P A H γ hγ` (any trace map `γ`):

* `zeroU₀ = 1`, `zeroU₁ = i·1` (`Realify.up`); `q(uₖ, ·) = 0` (`∂̄ 1 = 0`);
* `ι u₀ = 1`, `ι u₁ = i·1` in `L²`, `⟪ι u₁, ι u₀⟫ = re ⟪i·1, 1⟫ = 0`;
  `‖ι uₖ‖² = vol` for the unit metric (`Lemma62Surface.vol`);
* `traceGraph_oneGraph`: on a twist-`0` neck circle the trace of `1` is `δ₀` (the `n = 0`
  Fourier mode with coefficient `1`), hence `⟪constVec4 k, γ u₀⟫ = 1, 1, 0, 0` and
  `⟪constVec4 k, γ u₁⟫ = 0, 0, 1, 1` for a two-circle trace `γ = (γ_{c₁}, γ_{c₂})`;
* **`atlasZeroModeData4`**: `ZeroModeData4 (atlasClosedForm …) constVec4` from Krein spectral
  inputs `S` with `ℓ₂ > 0` (`Z = ∅`, `κ = ℓ₂`; the gap is `ScalarZero.gap_of_two_zeroModes`).
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped InnerProductSpace Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarZero

open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.JoLu.ScalarFour

/-! ### Fourier coefficients of the constant `1` -/

theorem fourierCoeffOn_one (n : ℤ) :
    fourierCoeffOn neg_pi_lt_pi (fun _ : ℝ => (1 : ℂ)) n = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    rw [fourierCoeffOn_eq]
    simp only [fchar, neg_zero, fourier_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_const, sub_neg_eq_add]
    have hπ : (π + π : ℝ) ≠ 0 := by positivity
    rw [Complex.real_smul]
    push_cast
    field_simp
    simp [Complex.real_smul]
  · rw [fourierCoeffOn_of_hasDerivAt neg_pi_lt_pi hn (f' := fun _ => 0)
      (fun x _ => hasDerivAt_const x (1 : ℂ)) intervalIntegrable_const]
    rw [fourierCoeffOn_zero_fun]
    simp

theorem circleCoeff_const_one (r₀ : ℝ) {F : ℂ → ℂ}
    (hF : ∀ θ, F (cyl (Real.log r₀) θ) = 1) (n : ℤ) :
    circleCoeff r₀ F n = if n = 0 then 1 else 0 := by
  rw [circleCoeff_congr (F' := fun _ => 1) hF]
  exact fourierCoeffOn_one n

section Atlas

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (h𝔛 : IsScalarAtlas 𝔛)
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- **The constant section `1`** in the completed graph. -/
def oneGraph : complexFibreIntegratedGlobalGraph 𝔛 P A H :=
  complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H
    ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm (scalarOneSection h𝔛))

theorem oneGraph_input :
    complexFibreIntegratedGlobalGraphInput 𝔛 P A H (oneGraph h𝔛 P A H) =
      scalarOneL2 h𝔛 P A H := rfl

theorem oneGraph_derivative :
    complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H (oneGraph h𝔛 P A H) = 0 := by
  change complexFibreSmoothFormToL2 𝔛 P H
    (complexFibreOpenLineDbar 𝔛 ⊤ (scalarOneSection h𝔛)) = 0
  rw [scalarOneSection_dbar, map_zero]

/-- **The trace of `1` on a twist-`0` neck circle is the `n = 0` mode `δ₀`.** -/
theorem traceGraph_oneGraph (c : NeckCircle 𝔛) (hc : c.τ = 0) :
    traceGraph c P A H (oneGraph h𝔛 P A H) = lp.single 2 0 1 := by
  rw [oneGraph, traceGraph_ofSmooth]
  ext n
  rw [traceSmooth_apply, traceCoord, lp.single_apply]
  have hcoef : ∀ θ, complexFibreOriginalLineCoefficient 𝔛
      ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm (scalarOneSection h𝔛)) c.j
        (cyl (Real.log c.r₀) θ) = 1 := fun θ => by
    rw [complexFibreOriginalLineCoefficient, dif_pos (c.cyl_mem θ)]
    rfl
  rw [circleCoeff_const_one c.r₀ hcoef n]
  by_cases hn : n = 0
  · subst hn
    simp only [if_true, Pi.single_eq_same, mul_one]
    rw [NeckCircle.factor, hc, Real.rpow_zero, mul_one]
    simp [traceWeight]
  · simp [hn]

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] B)
  (hγ : Function.Surjective γ)

/-- `u₀ = 1`. -/
def zeroU₀ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) :=
  Realify.up (oneGraph h𝔛 P A H)

/-- `u₁ = i·1`. -/
def zeroU₁ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) :=
  Realify.up (Complex.I • oneGraph h𝔛 P A H)

theorem q_zeroU₀ (v : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    (atlasClosedForm 𝔛 P A H γ hγ).q (zeroU₀ h𝔛 P A H) v = 0 := by
  change (⟪complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H (oneGraph h𝔛 P A H), _⟫_ℂ).re = 0
  rw [oneGraph_derivative, inner_zero_left, Complex.zero_re]

theorem q_zeroU₁ (v : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    (atlasClosedForm 𝔛 P A H γ hγ).q (zeroU₁ h𝔛 P A H) v = 0 := by
  change (⟪complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
    (Complex.I • oneGraph h𝔛 P A H), _⟫_ℂ).re = 0
  rw [map_smul, oneGraph_derivative, smul_zero, inner_zero_left, Complex.zero_re]

theorem ι_zeroU₀ :
    (atlasClosedForm 𝔛 P A H γ hγ).ι (zeroU₀ h𝔛 P A H) = Realify.up (scalarOneL2 h𝔛 P A H) :=
  rfl

theorem ι_zeroU₁ :
    (atlasClosedForm 𝔛 P A H γ hγ).ι (zeroU₁ h𝔛 P A H) =
      Realify.up (Complex.I • scalarOneL2 h𝔛 P A H) := by
  change Realify.up (complexFibreIntegratedGlobalGraphInput 𝔛 P A H
    (Complex.I • oneGraph h𝔛 P A H)) = _
  rw [map_smul, oneGraph_input]

theorem inner_ι_zeroU₁_ι_zeroU₀ :
    ⟪(atlasClosedForm 𝔛 P A H γ hγ).ι (zeroU₁ h𝔛 P A H),
      (atlasClosedForm 𝔛 P A H γ hγ).ι (zeroU₀ h𝔛 P A H)⟫_ℝ = 0 := by
  rw [ι_zeroU₁, ι_zeroU₀, Realify.inner_up, inner_smul_left, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

theorem norm_ι_zeroU₀ :
    ‖(atlasClosedForm 𝔛 P A H γ hγ).ι (zeroU₀ h𝔛 P A H)‖ = ‖scalarOneL2 h𝔛 P A H‖ := rfl

theorem norm_ι_zeroU₁ :
    ‖(atlasClosedForm 𝔛 P A H γ hγ).ι (zeroU₁ h𝔛 P A H)‖ = ‖scalarOneL2 h𝔛 P A H‖ := by
  rw [ι_zeroU₁, Realify.norm_up, norm_smul, Complex.norm_I, one_mul]

/-- **Mass = area** (`Lemma62Surface.vol`) for the unit metric. -/
theorem norm_sq_ι_zeroU₀ (hH : ∀ i z, H.weight i z = 1) :
    ‖(atlasClosedForm 𝔛 P A H γ hγ).ι (zeroU₀ h𝔛 P A H)‖ ^ 2 = Lemma62Surface.vol 𝔛 P A := by
  rw [norm_ι_zeroU₀, scalarOneL2_norm_sq h𝔛 P A H hH]; rfl

theorem norm_sq_ι_zeroU₁ (hH : ∀ i z, H.weight i z = 1) :
    ‖(atlasClosedForm 𝔛 P A H γ hγ).ι (zeroU₁ h𝔛 P A H)‖ ^ 2 = Lemma62Surface.vol 𝔛 P A := by
  rw [norm_ι_zeroU₁, scalarOneL2_norm_sq h𝔛 P A H hH]; rfl

theorem ι_zeroU₀_ne_zero [Nonempty 𝔐] :
    (atlasClosedForm 𝔛 P A H γ hγ).ι (zeroU₀ h𝔛 P A H) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_ι_zeroU₀, norm_ne_zero_iff]
  exact scalarOneL2_ne_zero h𝔛 P A H

theorem ι_zeroU₁_ne_zero [Nonempty 𝔐] :
    (atlasClosedForm 𝔛 P A H γ hγ).ι (zeroU₁ h𝔛 P A H) ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_ι_zeroU₁, norm_ne_zero_iff]
  exact scalarOneL2_ne_zero h𝔛 P A H

/-! ### The traces against the four constant modes -/

section Trace

variable (c₁ c₂ : NeckCircle 𝔛) (h₁ : c₁.τ = 0) (h₂ : c₂.τ = 0)
  (γ₂ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] TwoCircleTraceSpace)
  (hfst : ∀ u, (γ₂ u).fst = neckTraceReal c₁ P A H u)
  (hsnd : ∀ u, (γ₂ u).snd = neckTraceReal c₂ P A H u)

include h₁ h₂ hfst hsnd

theorem down_twoComp_zeroU₀ (i : Fin 2) :
    Realify.down (twoComp i (γ₂ (zeroU₀ h𝔛 P A H))) = lp.single 2 0 1 := by
  fin_cases i
  · change Realify.down (γ₂ (zeroU₀ h𝔛 P A H)).fst = _
    rw [hfst, neckTraceReal, Realify.map_apply]
    exact traceGraph_oneGraph h𝔛 P A H c₁ h₁
  · change Realify.down (γ₂ (zeroU₀ h𝔛 P A H)).snd = _
    rw [hsnd, neckTraceReal, Realify.map_apply]
    exact traceGraph_oneGraph h𝔛 P A H c₂ h₂

theorem down_twoComp_zeroU₁ (i : Fin 2) :
    Realify.down (twoComp i (γ₂ (zeroU₁ h𝔛 P A H))) = Complex.I • lp.single 2 0 1 := by
  fin_cases i
  · change Realify.down (γ₂ (zeroU₁ h𝔛 P A H)).fst = _
    rw [hfst, neckTraceReal, Realify.map_apply]
    change traceGraph c₁ P A H (Complex.I • oneGraph h𝔛 P A H) = _
    rw [map_smul, traceGraph_oneGraph h𝔛 P A H c₁ h₁]
  · change Realify.down (γ₂ (zeroU₁ h𝔛 P A H)).snd = _
    rw [hsnd, neckTraceReal, Realify.map_apply]
    change traceGraph c₂ P A H (Complex.I • oneGraph h𝔛 P A H) = _
    rw [map_smul, traceGraph_oneGraph h𝔛 P A H c₂ h₂]

theorem inner_constVec4_zeroU₀ (k : Fin 4) :
    ⟪constVec4 k, γ₂ (zeroU₀ h𝔛 P A H)⟫_ℝ = if k.val < 2 then 1 else 0 := by
  rw [constVec4, inner_twoVec,
    down_twoComp_zeroU₀ h𝔛 P A H c₁ c₂ h₁ h₂ γ₂ hfst hsnd]
  fin_cases k <;> simp [constIdx4, coordOf, lp.single_apply]

theorem inner_constVec4_zeroU₁ (k : Fin 4) :
    ⟪constVec4 k, γ₂ (zeroU₁ h𝔛 P A H)⟫_ℝ = if k.val < 2 then 0 else 1 := by
  rw [constVec4, inner_twoVec,
    down_twoComp_zeroU₁ h𝔛 P A H c₁ c₂ h₁ h₂ γ₂ hfst hsnd]
  fin_cases k <;> simp [constIdx4, coordOf, lp.single_apply]

end Trace

/-! ### The zero-mode data -/

variable (c₁ c₂ : NeckCircle 𝔛) (h₁ : c₁.τ = 0) (h₂ : c₂.τ = 0)
  (γ₂ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] TwoCircleTraceSpace)
  (hγ₂ : Function.Surjective γ₂)
  (hfst : ∀ u, (γ₂ u).fst = neckTraceReal c₁ P A H u)
  (hsnd : ∀ u, (γ₂ u).snd = neckTraceReal c₂ P A H u)
  {s : ℝ} {hs : 0 < s} (S : KreinSpectralInputs (atlasClosedForm 𝔛 P A H γ₂ hγ₂) s hs)
  (hS : 0 < S.ℓ 2)

/-- **The 4-mode zero-mode data of an AtlasPort scalar form with a two-circle trace**:
`u₀ = 1`, `u₁ = i·1`, `Z = ∅`, `κ = ℓ₂`. -/
def atlasZeroModeData4 [Nonempty 𝔐] :
    ZeroModeData4 (atlasClosedForm 𝔛 P A H γ₂ hγ₂) constVec4 where
  u₀ := zeroU₀ h𝔛 P A H
  u₁ := zeroU₁ h𝔛 P A H
  hq₀ := q_zeroU₀ h𝔛 P A H γ₂ hγ₂ _
  hq₁ := q_zeroU₁ h𝔛 P A H γ₂ hγ₂ _
  h01 := inner_ι_zeroU₁_ι_zeroU₀ h𝔛 P A H γ₂ hγ₂
  ha := Or.inl (by
    change ⟪constVec4 0, γ₂ (zeroU₀ h𝔛 P A H)⟫_ℝ ≠ 0
    rw [inner_constVec4_zeroU₀ h𝔛 P A H c₁ c₂ h₁ h₂ γ₂ hfst hsnd]; norm_num)
  ha₂ := by
    change ⟪constVec4 2, γ₂ (zeroU₀ h𝔛 P A H)⟫_ℝ = 0
    rw [inner_constVec4_zeroU₀ h𝔛 P A H c₁ c₂ h₁ h₂ γ₂ hfst hsnd]; norm_num
  ha₃ := by
    change ⟪constVec4 3, γ₂ (zeroU₀ h𝔛 P A H)⟫_ℝ = 0
    rw [inner_constVec4_zeroU₀ h𝔛 P A H c₁ c₂ h₁ h₂ γ₂ hfst hsnd]; norm_num
  hb := Or.inl (by
    change ⟪constVec4 2, γ₂ (zeroU₁ h𝔛 P A H)⟫_ℝ ≠ 0
    rw [inner_constVec4_zeroU₁ h𝔛 P A H c₁ c₂ h₁ h₂ γ₂ hfst hsnd]; norm_num)
  hb₀ := by
    change ⟪constVec4 0, γ₂ (zeroU₁ h𝔛 P A H)⟫_ℝ = 0
    rw [inner_constVec4_zeroU₁ h𝔛 P A H c₁ c₂ h₁ h₂ γ₂ hfst hsnd]; norm_num
  hb₁ := by
    change ⟪constVec4 1, γ₂ (zeroU₁ h𝔛 P A H)⟫_ℝ = 0
    rw [inner_constVec4_zeroU₁ h𝔛 P A H c₁ c₂ h₁ h₂ γ₂ hfst hsnd]; norm_num
  Z := ∅
  hZq := fun _ h => absurd h (Set.notMem_empty _)
  hZu₀ := fun _ h => absurd h (Set.notMem_empty _)
  hZu₁ := fun _ h => absurd h (Set.notMem_empty _)
  hZe := fun _ h => absurd h (Set.notMem_empty _)
  κ := S.ℓ 2
  hκ := hS
  gap u hu₀ hu₁ _ := gap_of_two_zeroModes S hS (q_zeroU₀ h𝔛 P A H γ₂ hγ₂)
    (q_zeroU₁ h𝔛 P A H γ₂ hγ₂) (inner_ι_zeroU₁_ι_zeroU₀ h𝔛 P A H γ₂ hγ₂)
    (ι_zeroU₀_ne_zero h𝔛 P A H γ₂ hγ₂) (ι_zeroU₁_ne_zero h𝔛 P A H γ₂ hγ₂) u hu₀ hu₁

theorem atlasZeroModeData4_mass₀ [Nonempty 𝔐] (hH : ∀ i z, H.weight i z = 1) :
    (atlasZeroModeData4 h𝔛 P A H c₁ c₂ h₁ h₂ γ₂ hγ₂ hfst hsnd S hS).mass₀ =
      Lemma62Surface.vol 𝔛 P A :=
  norm_sq_ι_zeroU₀ h𝔛 P A H γ₂ hγ₂ hH

theorem atlasZeroModeData4_mass₁ [Nonempty 𝔐] (hH : ∀ i z, H.weight i z = 1) :
    (atlasZeroModeData4 h𝔛 P A H c₁ c₂ h₁ h₂ γ₂ hγ₂ hfst hsnd S hS).mass₁ =
      Lemma62Surface.vol 𝔛 P A :=
  norm_sq_ι_zeroU₁ h𝔛 P A H γ₂ hγ₂ hH

end Atlas

end ArithCoh.Jorgenson.JoLu.ScalarZero
