module

public import RequestProject.Jorgenson.Degeneration.TateSpinFiber
public import RequestProject.Jorgenson.Surface.AtlasIndependenceRestrict
public import RequestProject.Jorgenson.ForwardJorgensonGenusOne

/-!
# Codex's plumbed spin line on the Tate curve is `torusSpin true (tateDelta τ)`

**Result.** The base is P¹ with its unique spin structure S = O(−1) (`tateP1Spin`). On
`Fiber tateBase τ ≅ ℂ/(ℤ + τ′ℤ)`, Codex's spin line (`plumbingSpinAtlas`, an NS clutching of
`(dz)^{1/2}`) corresponds under the Tate biholomorphism Φ to the flat spin line
`torusSpin (tateA τ) (tateB τ) _ ε δ` with

* `ε = true`: antiperiodic around the A-cycle (the neck core circle ↦ first generator). This is
  forced, because `(dζ)^{1/2} = (du)^{1/2}/√(2πiu)`;
* `δ = tateDelta τ`: the B-cycle sign. It is `false` iff Codex's neck root `neckSpinRoot τ`
  equals `neckRootRef τ = i·exp(Log τ/2)`. The neck root is now pinned to the explicit root
  `−i·exp(Log τ/2) = −neckRootRef τ`, so `tateDelta τ = true` for every `τ`
  (`tateDelta_eq_true`); the results below are stated for the datum `tateDelta τ` and hold for
  both values.

**Statement (line-cocycle level).** `tateSpinCommon τ : SpinAtlas (tateSpinCombinedAtlas τ)` on
the combined atlas (Codex's charts `inl a` ⊕ pulled-back torus charts `inr k`). It restricts
* on `inl` to Codex's spin atlas: `tateSpinCommon_change_inl`, and at `LineAtlas` level
  `tateCommonLine_restrict_inl : restrictAtlas (tateCommonLine τ) Sum.inl _ = tateFiberSpinLine τ`
  (`rfl`);
* on `inr` to `torusSpin true (tateDelta τ)` pulled back along Φ: `tateSpinCommon_change_inr`,
  and at `LineAtlas` level `tateCommonLine_restrict_inr_chart` / `…_coeff`. The charts are
  `Φ ≫ torusChart k` and the coefficients are exactly those of
  `spinLineAtlas (torusSpin … true (tateDelta τ))`.

The mixed transitions are the explicit `tateFrame` (`TateSpinFiber`).

**Kind.** `tateSpinKind τ = if tateDelta τ then .diagonal else .x`. Both kinds are even, with
characteristics `[0,0]` (diagonal) and `[0,½]` (x). `.y` (periodic along A) never occurs
(`tateSpinKind_ne_y`). Theorem 8.2 gives `jorgensonGenusOneA … (tateSpinKind τ) = 0`, and
`flatTorusPaperJ_tate` gives the flat-torus paper J = 0 under the spectral identifications.

**Metrics.** `tateFrame_flat_metric`: `‖tateFrame‖⁴ · |dζ_k/dz_a|² = 1`, i.e. the flat spin
metric (weight 1 in torus charts) reads `‖tateFrame‖²` in Codex's charts.
`tateSpin_neck_metric`: Codex's grafted spin metric in the neck chart is
`‖tateFrame‖² / √(tateConformalFactor)`, i.e. `e^{−φ}` × the flat spin metric with
`e^{2φ} = tateConformalFactor` (`neckDensity_eq_factor_mul_flat`).
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold Real

namespace ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing

open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.ForwardFlatTorus ArithCoh.Jorgenson.ForwardElliptic

/-! ### The common spin atlas -/

/-- Transition functions on the combined atlas. -/
def tateSpinChange (τ : Parameter) :
    (tateP1Atlas.ι ⊕ Unit) ⊕ (Bool × Bool) → (tateP1Atlas.ι ⊕ Unit) ⊕ (Bool × Bool) →
      Fiber tateBase τ → ℂ
  | .inl a, .inl b => (tateFiberSpin τ).change a b
  | .inr k, .inr l => fun p => charExp true (tateDelta τ) (lift l (tateMap τ p) - lift k (tateMap τ p))
  | .inl a, .inr k => tateFrame τ a k
  | .inr k, .inl a => fun p => (tateFrame τ a k p)⁻¹

theorem charExp_zero' (ε δ : Bool) : charExp ε δ 0 = 1 := by simp [charExp]

theorem tateChart_transition_coe (τ : Parameter) (k l : Bool × Bool) :
    (transition (tateChart τ) k l : ℂ → ℂ) =
      transition (torusChart (tateA τ) (tateB τ) (tateB_pos τ)) k l := by
  funext w
  change torusChart _ _ _ l ((tateHomeomorph τ) ((tateHomeomorph τ).symm
    ((torusChart _ _ _ k).symm w))) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

/-- **The common spin atlas** on Codex's charts ⊕ the pulled-back torus charts. -/
def tateSpinCommon (τ : Parameter) : SpinAtlas (tateSpinCombinedAtlas τ) :=
  spinAtlasOfContinuousSquare (tateSpinCombinedAtlas τ) (tateSpinChange τ)
    (by
      rintro (a | k) (b | l)
      · exact (tateFiberSpin τ).change_continuousOn a b
      · exact tateFrame_continuousOn τ a l
      · exact ((tateFrame_continuousOn τ b k).mono fun p hp => ⟨hp.2, hp.1⟩).inv₀
          fun p hp => tateFrame_ne_zero τ b k hp.2
      · have h := ((torusSpin (tateA τ) (tateB τ) (tateB_pos τ) true (tateDelta τ)).change_continuousOn
          k l).comp (tateMap_continuous τ).continuousOn
            (fun p (hp : p ∈ (tateChart τ k).source ∩ (tateChart τ l).source) =>
            ⟨(mem_tateChart_source τ k).mp hp.1, (mem_tateChart_source τ l).mp hp.2⟩)
        exact h)
    (by
      rintro (a | k) p hp
      · exact (tateFiberSpin τ).self a p hp
      · change charExp _ _ (_ - _) = 1
        rw [sub_self, charExp_zero'])
    (by
      rintro (a | k) (b | l) (c | m) p ⟨⟨hi, hj⟩, hk⟩
      · exact (tateFiberSpin τ).comp a b c p ⟨⟨hi, hj⟩, hk⟩
      · exact tateFrame_comp τ a b m ⟨hi, hj⟩
      · change (tateFrame τ c l p)⁻¹ * tateFrame τ a l p = (tateFiberSpin τ).change a c p
        rw [← tateFrame_comp τ a c l ⟨hi, hk⟩]
        have := tateFrame_ne_zero τ c l hk
        field_simp
      · exact (tateFrame_change τ a l m p).symm
      · change (tateFiberSpin τ).change b c p * (tateFrame τ b k p)⁻¹ = (tateFrame τ c k p)⁻¹
        rw [← tateFrame_comp τ b c k ⟨hj, hk⟩]
        have := tateFrame_ne_zero τ c k hk
        have := (tateFiberSpin τ).change_ne_zero b c p ⟨hj, hk⟩
        field_simp
      · change tateFrame τ b m p * (tateFrame τ b k p)⁻¹ = _
        rw [tateFrame_change τ b k m p]
        have := tateFrame_ne_zero τ b k hj
        field_simp
        rfl
      · change (tateFrame τ c l p)⁻¹ * _ = (tateFrame τ c k p)⁻¹
        rw [tateFrame_change τ c k l p]
        have := tateFrame_ne_zero τ c k hk
        have : charExp true (tateDelta τ) (lift l (tateMap τ p) - lift k (tateMap τ p)) ≠ 0 :=
          Complex.exp_ne_zero _
        field_simp
        rfl
      · change charExp _ _ _ * charExp _ _ _ = charExp _ _ _
        rw [charExp_mul]
        congr 1
        abel)
    (by
      rintro (a | k) (b | l) p hp
      · exact (tateFiberSpin τ).square a b p hp
      · exact tateFrame_sq τ a l hp
      · exact tateFrame_inv_sq τ b k ⟨hp.2, hp.1⟩
      · change _ = deriv (transition (tateChart τ) l k) (tateChart τ l p)
        rw [tateChart_transition_coe τ l k]
        exact (torusSpin (tateA τ) (tateB τ) (tateB_pos τ) true (tateDelta τ)).square k l
          (tateMap τ p) ⟨(mem_tateChart_source τ k).mp hp.1, (mem_tateChart_source τ l).mp hp.2⟩)

theorem tateSpinCommon_change_inl (τ : Parameter) (a b : tateP1Atlas.ι ⊕ Unit) :
    (tateSpinCommon τ).change (.inl a) (.inl b) = (tateFiberSpin τ).change a b := rfl

theorem tateSpinCommon_change_inr (τ : Parameter) (k l : Bool × Bool) (p : Fiber tateBase τ) :
    (tateSpinCommon τ).change (.inr k) (.inr l) p =
      (torusSpin (tateA τ) (tateB τ) (tateB_pos τ) true (tateDelta τ)).change k l (tateMap τ p) := rfl

theorem tateSpinCommon_change_mixed (τ : Parameter) (a : tateP1Atlas.ι ⊕ Unit) (k : Bool × Bool) :
    (tateSpinCommon τ).change (.inl a) (.inr k) = tateFrame τ a k := rfl

/-! ### Line-cocycle level -/

/-- The common holomorphic line (`LineAtlas`) on the combined atlas. -/
def tateCommonLine (τ : Parameter) : LineAtlas (Fiber tateBase τ) := spinLineAtlas (tateSpinCommon τ)

theorem tateCommonLine_cover_inl (τ : Parameter) (p : Fiber tateBase τ) :
    ∃ a, p ∈ (complexFibreLineFrameChart (tateCommonLine τ) (Sum.inl a)).source :=
  (plumbingDifferentialAtlas tateBase τ tateP1Atlas tateP1_hcharts tateBase_first_mem
    tateBase_second_mem).cover p

theorem tateCommonLine_cover_inr (τ : Parameter) (p : Fiber tateBase τ) :
    ∃ k, p ∈ (complexFibreLineFrameChart (tateCommonLine τ) (Sum.inr k)).source :=
  (tatePulledAtlas τ).cover p

/-- **Restriction to Codex's charts is Codex's spin line**, on the nose. -/
theorem tateCommonLine_restrict_inl (τ : Parameter) :
    restrictAtlas (tateCommonLine τ) Sum.inl (tateCommonLine_cover_inl τ) = tateFiberSpinLine τ :=
  rfl

/-- Restriction to the torus charts: the charts are `Φ ≫ torusChart k`. -/
theorem tateCommonLine_restrict_inr_chart (τ : Parameter) (k : Bool × Bool) :
    (restrictAtlas (tateCommonLine τ) Sum.inr (tateCommonLine_cover_inr τ)).chart k =
      (tateHomeomorph τ).toOpenPartialHomeomorph.trans
        ((torusAtlas (tateA τ) (tateB τ) (tateB_pos τ)).chart k) := rfl

theorem tateChart_symm_tateMap (τ : Parameter) (k : Bool × Bool) (z : ℂ) :
    tateMap τ ((tateChart τ k).symm z) =
      (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).symm z := by
  show (tateHomeomorph τ) ((tateHomeomorph τ).symm
    ((torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).symm z)) = _
  rw [Homeomorph.apply_symm_apply]

theorem mem_tateChart_transition_source (τ : Parameter) (k l : Bool × Bool) (z : ℂ) :
    z ∈ (transition (tateChart τ) k l).source ↔
      z ∈ (transition (torusChart (tateA τ) (tateB τ) (tateB_pos τ)) k l).source := by
  change z ∈ (tateChart τ k).target ∧ (tateChart τ k).symm z ∈ (tateChart τ l).source ↔
    z ∈ (torusChart _ _ _ k).target ∧ (torusChart _ _ _ k).symm z ∈ (torusChart _ _ _ l).source
  rw [mem_tateChart_source, tateChart_symm_tateMap]
  simp [tateChart]

/-- **Restriction to the torus charts: the coefficients of `torusSpin true (tateDelta τ)`.** -/
theorem tateCommonLine_restrict_inr_coeff (τ : Parameter) (k l : Bool × Bool) (z : ℂ) :
    (restrictAtlas (tateCommonLine τ) Sum.inr (tateCommonLine_cover_inr τ)).coeff k l z =
      (spinLineAtlas (torusSpin (tateA τ) (tateB τ) (tateB_pos τ) true (tateDelta τ))).coeff k l z := by
  show spinLineCoeff (tateSpinCommon τ) (.inr k) (.inr l) z =
    spinLineCoeff (torusSpin (tateA τ) (tateB τ) (tateB_pos τ) true (tateDelta τ)) k l z
  by_cases hz : z ∈ (transition (torusChart (tateA τ) (tateB τ) (tateB_pos τ)) k l).source
  · have hz' : z ∈ (transition (tateSpinCombinedAtlas τ).chart (.inr k) (.inr l)).source :=
      (mem_tateChart_transition_source τ k l z).mpr hz
    rw [spinLineCoeff_of_mem (tateSpinCommon τ) (.inr k) (.inr l) hz',
      spinLineCoeff_of_mem (torusSpin (tateA τ) (tateB τ) (tateB_pos τ) true (tateDelta τ)) k l hz]
    rw [tateSpinCommon_change_inr]
    exact congrArg _ (tateChart_symm_tateMap τ k z)
  · have hz' : z ∉ (transition (tateSpinCombinedAtlas τ).chart (.inr k) (.inr l)).source :=
      fun h => hz ((mem_tateChart_transition_source τ k l z).mp h)
    have hz'' : z ∉ (transition (torusAtlas (tateA τ) (tateB τ) (tateB_pos τ)).chart k l).source := hz
    simp only [spinLineCoeff, if_neg hz'', if_neg hz']

/-! ### Kind and characteristic -/

/-- The `theorem_8_2` kind of Codex's plumbed spin structure. -/
def tateSpinKind (τ : Parameter) : SpinDoubleCoverKind :=
  match tateDelta τ with
  | true => .diagonal
  | false => .x

theorem tateSpinKind_epsilon (τ : Parameter) : spinCoverEpsilon (tateSpinKind τ) = true := by
  unfold tateSpinKind
  cases tateDelta τ <;> rfl

theorem tateSpinKind_delta (τ : Parameter) : spinCoverDelta (tateSpinKind τ) = tateDelta τ := by
  unfold tateSpinKind
  cases tateDelta τ <;> rfl

/-- The A-periodic (Ramond along A) kind never occurs. -/
theorem tateSpinKind_ne_y (τ : Parameter) : tateSpinKind τ ≠ .y := by
  unfold tateSpinKind
  cases tateDelta τ <;> simp

theorem tateSpinKind_eq (τ : Parameter) :
    (tateDelta τ = false → tateSpinKind τ = .x) ∧ (tateDelta τ = true → tateSpinKind τ = .diagonal) := by
  unfold tateSpinKind
  constructor <;> intro h <;> rw [h]

/-- Characteristic `[0,½]` (kind x, `δ = false`) or `[0,0]` (diagonal, `δ = true`). -/
theorem tateSpinKind_characteristic (τ : Parameter) :
    PaperJ.genusOneSpinCharacteristic (tateSpinKind τ) = (0, if tateDelta τ then 0 else 1 / 2) := by
  unfold tateSpinKind
  cases tateDelta τ <;> rfl

theorem torusSpin_tateSpinKind (τ : Parameter) :
    torusSpin (tateA τ) (tateB τ) (tateB_pos τ) (spinCoverEpsilon (tateSpinKind τ))
        (spinCoverDelta (tateSpinKind τ)) =
      torusSpin (tateA τ) (tateB τ) (tateB_pos τ) true (tateDelta τ) := by
  rw [tateSpinKind_epsilon, tateSpinKind_delta]

/-- Theorem 8.2 for the Tate kind: `a(1) = 0`. -/
theorem tate_theorem_8_2 (τ : Parameter) :
    jorgensonGenusOneA (tateA τ) (tateB τ) (tateB_pos τ) (tateSpinKind τ) = 0 :=
  theorem_8_2 _ _ _ _

/-- The flat-torus paper J of the Tate period and kind vanishes, given the two flat spectral
identifications (`flatTorusPaperJ_eq`). -/
theorem flatTorusPaperJ_tate (τ : Parameter)
    (hO : TorusScalarSpectrumIdentification (tateA τ) (tateB τ) (tateB_pos τ))
    (hS : TorusSpinSpectrumIdentification (tateA τ) (tateB τ) (tateB_pos τ) true (tateDelta τ)) :
    flatTorusPaperJ (tateA τ) (tateB τ) (tateB_pos τ) (tateSpinKind τ) = 0 := by
  have hS' : TorusSpinSpectrumIdentification (tateA τ) (tateB τ) (tateB_pos τ)
      (spinCoverEpsilon (tateSpinKind τ)) (spinCoverDelta (tateSpinKind τ)) := by
    rw [tateSpinKind_epsilon, tateSpinKind_delta]
    exact hS
  exact (flatTorusPaperJ_eq _ _ _ _ hO hS').2.1

/-! ### Metrics -/

/-- The flat spin metric (weight 1 in torus charts) reads `‖tateFrame‖²` in Codex's charts:
`‖tateFrame‖⁴ · |dζ_k/dz_a|² = 1`. -/
theorem tateFrame_flat_metric (τ : Parameter) (a : tateP1Atlas.ι ⊕ Unit) (k : Bool × Bool)
    {p : Fiber tateBase τ} (hp : p ∈ (tateD τ a).source ∩ (tateChart τ k).source) :
    ‖tateFrame τ a k p‖ ^ 4 *
      Complex.normSq (deriv (transition (tateCombChart τ) (.inl a) (.inr k)) (tateD τ a p)) = 1 := by
  rw [← tateFrame_inv_sq τ a k hp, Complex.normSq_eq_norm_sq, norm_pow, norm_inv]
  have := norm_pos_iff.mpr (tateFrame_ne_zero τ a k hp.1)
  field_simp

/-- In the neck chart, `‖tateFrame‖² = 2π|z₁| = (flatPullbackWeight z₁)^{-1/2}`. -/
theorem tateNeckFrame_norm_sq (τ : Parameter) (k : Bool × Bool) (z : τ.neck)
    (hk : neckInclusion tateBase τ z ∈ (tateChart τ k).source) :
    ‖tateFrame τ (.inr ()) k (neckInclusion tateBase τ z)‖ ^ 2 = 2 * π * ‖(z : ℂ)‖ := by
  have h := tateNeckFrame_sq τ k ⟨(mem_tateD_inr_source τ).mpr ⟨z, rfl⟩, hk⟩
  rw [tateZn_neck] at h
  change ‖tateNeckFrame τ k _‖ ^ 2 = _
  rw [← norm_pow, h, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num

/-- **Codex's grafted spin metric in the neck chart is `e^{−φ}` × the flat spin metric**, with
`e^{2φ} = tateConformalFactor` (grafted area = `e^{2φ}` · flat area). -/
theorem tateSpin_neck_metric (τ : Parameter) (A : AtlasMetric (baseMetricChart (X := ProjLine)))
    (k : Bool × Bool) (z : τ.neck) (hk : neckInclusion tateBase τ z ∈ (tateChart τ k).source) :
    (plumbingSpinAnalyticMetric tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁ tateP1_he₂
        tateP1_hcharts A).weight (.inr ()) z =
      ‖tateFrame τ (.inr ()) k (neckInclusion tateBase τ z)‖ ^ 2 /
        Real.sqrt (tateConformalFactor τ (A.weight ⟨tateBase.first, tateBase_first_mem⟩)
          (A.weight ⟨tateBase.second, tateBase_second_mem⟩) z) := by
  rw [plumbingSpinAnalyticMetric_original_weight, tateNeckFrame_norm_sq τ k z hk]
  change 1 / Real.sqrt ((plumbingSpinAtlasMetric tateBase τ tateP1Atlas tateP1_hcharts
    tateBase_first_mem tateBase_second_mem A).weight (.inr ()) z) = _
  rw [plumbingSpinAtlasMetric_neck_weight tateBase τ tateP1Atlas tateP1_hcharts tateBase_first_mem
    tateBase_second_mem A z.2, neckDensity_eq_factor_mul_flat τ _ _ (neck_ne_zero τ z)]
  have hz : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr (neck_ne_zero τ z)
  have hw : flatPullbackWeight (z : ℂ) = (2 * π * ‖(z : ℂ)‖)⁻¹ ^ 2 := by
    rw [flatPullbackWeight]
    field_simp
    ring
  rw [Real.sqrt_mul' _ (by rw [hw]; positivity), hw, Real.sqrt_sq (by positivity)]
  generalize Real.sqrt _ = t
  have h2 : (2 * π * ‖(z : ℂ)‖) ≠ 0 := by positivity
  rw [one_div, mul_inv, div_eq_mul_inv, _root_.inv_inv]
  ring

/-! ### Summary -/

/-- **Identification of Codex's spin line on the Tate curve.** There is one holomorphic spin
atlas on Codex's charts ⊕ the Φ-pulled-back torus charts. It restricts to Codex's
`plumbingSpinAtlas` (base P¹ with S = O(−1)) and to `torusSpin true (tateDelta τ)` along Φ.
Its kind is `.x` or `.diagonal`, according to the B-sign `tateDelta τ`, and is never `.y`. -/
theorem tate_spin_identification (τ : Parameter) :
    ∃ Q : SpinAtlas (tateSpinCombinedAtlas τ),
      (∀ a b, Q.change (.inl a) (.inl b) = (tateFiberSpin τ).change a b) ∧
      (∀ k l p, Q.change (.inr k) (.inr l) p =
        (torusSpin (tateA τ) (tateB τ) (tateB_pos τ) true (tateDelta τ)).change k l (tateMap τ p)) ∧
      spinCoverEpsilon (tateSpinKind τ) = true ∧ spinCoverDelta (tateSpinKind τ) = tateDelta τ ∧
      tateSpinKind τ ≠ .y ∧
      jorgensonGenusOneA (tateA τ) (tateB τ) (tateB_pos τ) (tateSpinKind τ) = 0 :=
  ⟨tateSpinCommon τ, tateSpinCommon_change_inl τ, tateSpinCommon_change_inr τ,
    tateSpinKind_epsilon τ, tateSpinKind_delta τ, tateSpinKind_ne_y τ, tate_theorem_8_2 τ⟩

end ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
