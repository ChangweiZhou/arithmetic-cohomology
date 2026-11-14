module

public import RequestProject.Jorgenson.Degeneration.GeometricPairOneNode
public import RequestProject.Jorgenson.Degeneration.ThetaCharDegeneration
public import RequestProject.Jorgenson.ForwardJorgensonThetaBridge

/-!
# `GeometricOneNodePair` with arbitrary base characteristic and free node B-sign

`GeometricPairOneNode.lean` produces `GenusLawCurves.OneNodePair` from geometric data
(`toOneNodePair`) under `CharacteristicMatching` *and* `ZeroBaseCharacteristic`, the latter only
because Codex's Thm 2.4 (`actual_theta_norm_limit`) is the θ[0,0] theorem. With the characteristic
Thm 2.4 `NormalizedSeedCollection.actual_thetaChar_norm_limit` (`ThetaCharDegeneration.lean`;
node A-part `0`, node B-part arbitrary) this file removes `ZeroBaseCharacteristic`:

* `CharacteristicMatchingNS`: fibreα = `Sum.elim baseα 0`, fibreβ = `Sum.elim baseβ b` for some
  `b : Unit → ℝ` (the node B-sign is free; "NS" = Neveu–Schwarz along the vanishing cycle).
* `thm24Char₁`, `thm24Char₀`: Thm 2.4 on the fibres, for any real base characteristic.
* `limitChar`, `toOneNodePairChar`: the producer; base θ-positivity is now
  `0 < thetaCharNormSq P.oldPeriodMatrix baseα baseβ`.
* The `rfl` audit lemmas `toOneNodePairChar_*` (J of fibres = `plumbingPaperJ …`, J of bases =
  `surfacePaperJ …`, periods = actual integrals).
* Sanity check: `toOneNodePair_eq_toOneNodePairChar` — the original `toOneNodePair` *is* (`rfl`)
  `toOneNodePairChar` at `b = 0` with zero base characteristic.
* Theta-package version `ThetaBridge.GeometricOneNodePair.toThetaOneNodePairChar`: the base
  characteristic is `ε/2` for the spin characteristic `ε` of `Qᵢ` w.r.t. the marking (any `ε`, not
  only `0`); base θ-positivity from `SpinThetaVanishing` + `BaseSpinNoHarmonic`. Sanity check
  `toThetaOneNodePair_eq_toThetaOneNodePairChar` at `ε = 0`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Theta

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.GeometricPair

namespace GeometricOneNodePair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)

/-- **Characteristic matching, node B-sign free.** The fibre A-characteristic is the base one
extended by `0` along the vanishing cycle; the fibre B-characteristic is the base one extended by
an arbitrary node value `b`. -/
def CharacteristicMatchingNS : Prop :=
  p.fibreα₁ = Sum.elim p.baseα₁ 0 ∧ (∃ b : Unit → ℝ, p.fibreβ₁ = Sum.elim p.baseβ₁ b) ∧
    p.fibreα₀ = Sum.elim p.baseα₀ 0 ∧ (∃ b : Unit → ℝ, p.fibreβ₀ = Sum.elim p.baseβ₀ b)

/-- The old matching is the case `b = 0`. -/
theorem characteristicMatchingNS_of_characteristicMatching (h : p.CharacteristicMatching) :
    p.CharacteristicMatchingNS :=
  ⟨h.1, ⟨0, h.2.1⟩, h.2.2.1, ⟨0, h.2.2.2⟩⟩

open ArithCoh.Jorgenson.Degeneration.Fay

section Surfaces

variable {r₁ : ℝ} {hr₁ : 1 / 4 < r₁} {hr1₁ : r₁ < 1}
  {r₀ : ℝ} {hr₀ : 1 / 4 < r₀} {hr1₀ : r₀ < 1}
  (N₁ : NormalizedSeedCollection (ι := ι₁) p.B₁ p.S₁ p.e₁₁ p.e₂₁)
  (P₁ : FixedBPeriodData N₁ r₁ hr₁ hr1₁) (k₁ : ℕ)
  (N₀ : NormalizedSeedCollection (ι := ι₀) p.B₀ p.S₀ p.e₁₀ p.e₂₀)
  (P₀ : FixedBPeriodData N₀ r₀ hr₀ hr1₀) (k₀ : ℕ)

/-- **Thm 2.4 with characteristic on the genus-g₁ fibres**, from `actual_thetaChar_norm_limit`. -/
theorem thm24Char₁ (hτ₁ : ∀ n, N₁.parameter (n + k₁) = p.τ n)
    (hchar : p.CharacteristicMatchingNS)
    (hpos₁ : ∀ x : ι₁ → ℝ, x ≠ 0 → 0 < quad (imMat P₁.oldPeriodMatrix) x)
    (htheta₁ : 0 < thetaCharNormSq P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁) :
    Tendsto (fun n => -Real.log (thetaCharNormSq (p.period₁ N₁ P₁ k₁ n) p.fibreα₁ p.fibreβ₁) -
      (Real.log (2 * Real.pi / -Real.log (‖(p.τ n).value‖ ^ 2)) / 2 + Real.log 2 / 2 +
        -Real.log (thetaCharNormSq P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁))) atTop (𝓝 0) := by
  obtain ⟨hα, ⟨b, hβ⟩, -, -⟩ := hchar
  have hrα : (fun i => p.fibreα₁ (.inl i)) = p.baseα₁ := by rw [hα]; rfl
  have hrβ : (fun i => p.fibreβ₁ (.inl i)) = p.baseβ₁ := by rw [hβ]; rfl
  have hnode : p.fibreα₁ (.inr ()) = 0 := by rw [hα]; rfl
  have h := (N₁.actual_thetaChar_norm_limit P₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ hpos₁
    p.fibreα₁ p.fibreβ₁ hnode (by rw [hrα, hrβ]; exact htheta₁)).comp (tendsto_add_atTop_nat k₁)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [hτ₁ n, hrα, hrβ]
  unfold period₁
  ring

/-- **Thm 2.4 with characteristic on the genus-g₀ fibres**. -/
theorem thm24Char₀ (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
    (hchar : p.CharacteristicMatchingNS)
    (hpos₀ : ∀ x : ι₀ → ℝ, x ≠ 0 → 0 < quad (imMat P₀.oldPeriodMatrix) x)
    (htheta₀ : 0 < thetaCharNormSq P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀) :
    Tendsto (fun n => -Real.log (thetaCharNormSq (p.period₀ N₀ P₀ k₀ n) p.fibreα₀ p.fibreβ₀) -
      (Real.log (2 * Real.pi / -Real.log (‖(p.τ n).value‖ ^ 2)) / 2 + Real.log 2 / 2 +
        -Real.log (thetaCharNormSq P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀))) atTop (𝓝 0) := by
  obtain ⟨-, -, hα, ⟨b, hβ⟩⟩ := hchar
  have hrα : (fun i => p.fibreα₀ (.inl i)) = p.baseα₀ := by rw [hα]; rfl
  have hrβ : (fun i => p.fibreβ₀ (.inl i)) = p.baseβ₀ := by rw [hβ]; rfl
  have hnode : p.fibreα₀ (.inr ()) = 0 := by rw [hα]; rfl
  have h := (N₀.actual_thetaChar_norm_limit P₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ hpos₀
    p.fibreα₀ p.fibreβ₀ hnode (by rw [hrα, hrβ]; exact htheta₀)).comp (tendsto_add_atTop_nat k₀)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [hτ₀ n, hrα, hrβ]
  unfold period₀
  ring

end Surfaces

/-! #### The producer -/

section Producer

variable {r₁ : ℝ} {hr₁ : 1 / 4 < r₁} {hr1₁ : r₁ < 1}
  {r₀ : ℝ} {hr₀ : 1 / 4 < r₀} {hr1₀ : r₀ < 1}
  (N₁ : NormalizedSeedCollection (ι := ι₁) p.B₁ p.S₁ p.e₁₁ p.e₂₁)
  (P₁ : FixedBPeriodData N₁ r₁ hr₁ hr1₁) (k₁ : ℕ)
  (N₀ : NormalizedSeedCollection (ι := ι₀) p.B₀ p.S₀ p.e₁₀ p.e₂₀)
  (P₀ : FixedBPeriodData N₀ r₀ hr₀ hr1₀) (k₀ : ℕ)

/-- **The limit relation of the pair, arbitrary base characteristic, free node B-sign.** -/
theorem limitChar (hτ₁ : ∀ n, N₁.parameter (n + k₁) = p.τ n)
    (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
    (hpos₁ : ∀ x : ι₁ → ℝ, x ≠ 0 → 0 < quad (imMat P₁.oldPeriodMatrix) x)
    (htheta₁ : 0 < thetaCharNormSq P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁)
    (hpos₀ : ∀ x : ι₀ → ℝ, x ≠ 0 → 0 < quad (imMat P₀.oldPeriodMatrix) x)
    (htheta₀ : 0 < thetaCharNormSq P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀)
    (hchar : p.CharacteristicMatchingNS)
    (hC3 : p.C3) (hC4 : p.C4) (hζO : p.ScalarZetaZeroShift) (hζS : p.SpinZetaZeroShift) :
    Tendsto (fun n => (p.fibre₁ N₁ P₁ k₁ n).J - (p.fibre₀ N₀ P₀ k₀ n).J) atTop
      (𝓝 ((p.base₁ N₁ P₁).J - (p.base₀ N₀ P₀).J)) :=
  GenusLawCurves.limit_of_analytic
    (fun n => (p.fibre₁ N₁ P₁ k₁ n).J) (fun n => (p.fibre₀ N₀ P₀ k₀ n).J)
    (p.base₁ N₁ P₁).J (p.base₀ N₀ P₀).J
    (fun n => graftedCoreLength p.B₁ (p.τ n) p.hfirst₁ p.hsecond₁ p.A₁)
    (fun n => plumbingSpinPaperLogDet p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
      p.hcharts₁ p.A₁)
    (fun n => plumbingSpinPaperLogDet p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
      p.hcharts₀ p.A₀)
    (fun n => surfaceStructureConst
      (plumbingDifferentialAtlas p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁)
      (plumbingSpinAtlasMetric p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁))
    (fun n => surfaceStructureConst
      (plumbingDifferentialAtlas p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀)
      (plumbingSpinAtlasMetric p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀))
    (fun n => -Real.log (thetaCharNormSq (p.period₁ N₁ P₁ k₁ n) p.fibreα₁ p.fibreβ₁))
    (fun n => -Real.log (thetaCharNormSq (p.period₀ N₀ P₀ k₀ n) p.fibreα₀ p.fibreβ₀))
    (fun n => 2 * Real.pi / -Real.log (‖(p.τ n).value‖ ^ 2))
    (fun n => 2 * Real.pi / -Real.log (‖(p.τ n).value‖ ^ 2))
    (surfaceSpinPaperLogDet p.S₁ p.Q₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁))
    (surfaceSpinPaperLogDet p.S₀ p.Q₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀))
    (surfaceStructureConst p.S₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁))
    (surfaceStructureConst p.S₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀))
    (-Real.log (thetaCharNormSq P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁))
    (-Real.log (thetaCharNormSq P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀))
    (Eventually.of_forall fun _ => congrArg (fun x => 4 * x) (sub_eq_add_neg _ _))
    (Eventually.of_forall fun _ => congrArg (fun x => 4 * x) (sub_eq_add_neg _ _))
    (congrArg (fun x => 4 * x) (sub_eq_add_neg _ _))
    (congrArg (fun x => 4 * x) (sub_eq_add_neg _ _))
    (p.thm312 hC4 hζS) (p.thm311 hC3 hζO)
    (p.thm24Char₁ N₁ P₁ k₁ hτ₁ hchar hpos₁ htheta₁)
    (p.thm24Char₀ N₀ P₀ k₀ hτ₀ hchar hpos₀ htheta₀)
    (Eventually.of_forall fun _ => graftedCoreLength_pos _ _ _ _ _)
    p.lemma36₁ p.lemma36₀

/-- **`toOneNodePairChar`.** `toOneNodePair` without `ZeroBaseCharacteristic`, with
`CharacteristicMatchingNS` (node B-sign free) and base θ-positivity at the base characteristic. -/
def toOneNodePairChar (genus : GeometricSurface → ℕ) (g₁ g₀ : ℕ)
    (hgenus : p.GenusData N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀)
    (hτ₁ : ∀ n, N₁.parameter (n + k₁) = p.τ n)
    (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
    (hpos₁ : ∀ x : ι₁ → ℝ, x ≠ 0 → 0 < quad (imMat P₁.oldPeriodMatrix) x)
    (htheta₁ : 0 < thetaCharNormSq P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁)
    (hpos₀ : ∀ x : ι₀ → ℝ, x ≠ 0 → 0 < quad (imMat P₀.oldPeriodMatrix) x)
    (htheta₀ : 0 < thetaCharNormSq P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀)
    (hchar : p.CharacteristicMatchingNS)
    (hC3 : p.C3) (hC4 : p.C4) (hζO : p.ScalarZetaZeroShift) (hζS : p.SpinZetaZeroShift) :
    GenusLawCurves.OneNodePair genus GeometricSurface.J g₁ g₀ where
  α := ℕ
  L := atTop
  neBot := inferInstance
  F₁ := p.fibre₁ N₁ P₁ k₁
  F₀ := p.fibre₀ N₀ P₀ k₀
  B₁ := p.base₁ N₁ P₁
  B₀ := p.base₀ N₀ P₀
  genus_F₁ := hgenus.1
  genus_F₀ := hgenus.2.1
  genus_B₁ := hgenus.2.2.1
  genus_B₀ := hgenus.2.2.2
  limit := p.limitChar N₁ P₁ k₁ N₀ P₀ k₀ hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀ hchar hC3 hC4
    hζO hζS

/-! #### Audit (`rfl`) -/

section Audit

variable (genus : GeometricSurface → ℕ) (g₁ g₀ : ℕ)
  (hgenus : p.GenusData N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀)
  (hτ₁ : ∀ n, N₁.parameter (n + k₁) = p.τ n)
  (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
  (hpos₁ : ∀ x : ι₁ → ℝ, x ≠ 0 → 0 < quad (imMat P₁.oldPeriodMatrix) x)
  (htheta₁ : 0 < thetaCharNormSq P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁)
  (hpos₀ : ∀ x : ι₀ → ℝ, x ≠ 0 → 0 < quad (imMat P₀.oldPeriodMatrix) x)
  (htheta₀ : 0 < thetaCharNormSq P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀)
  (hchar : p.CharacteristicMatchingNS)
  (hC3 : p.C3) (hC4 : p.C4) (hζO : p.ScalarZetaZeroShift) (hζS : p.SpinZetaZeroShift)

theorem toOneNodePairChar_L :
    (p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).L = (atTop : Filter ℕ) := rfl

theorem toOneNodePairChar_F₁ (n : ℕ) :
    (p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).F₁ n =
      fibreSurface p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁ p.A₁
        (N₁.bPeriodMatrix P₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ (n + k₁)) p.fibreα₁ p.fibreβ₁ := rfl

theorem toOneNodePairChar_F₀ (n : ℕ) :
    (p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).F₀ n =
      fibreSurface p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.hcharts₀ p.A₀
        (N₀.bPeriodMatrix P₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ (n + k₀)) p.fibreα₀ p.fibreβ₀ := rfl

theorem toOneNodePairChar_F₁_carrier (n : ℕ) :
    ((p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).F₁ n).carrier = Fiber p.B₁ (p.τ n) := rfl

theorem toOneNodePairChar_F₀_carrier (n : ℕ) :
    ((p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).F₀ n).carrier = Fiber p.B₀ (p.τ n) := rfl

theorem toOneNodePairChar_B₁_carrier :
    (p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).B₁.carrier = X₁ := rfl

theorem toOneNodePairChar_B₀_carrier :
    (p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).B₀.carrier = X₀ := rfl

/-- **J on `F₁ n` is `plumbingPaperJ`** of the fibre, at the fibre characteristic. -/
theorem toOneNodePairChar_F₁_J (n : ℕ) :
    ((p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).F₁ n).J =
      plumbingPaperJ p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁ p.A₁
        (N₁.bPeriodMatrix P₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ (n + k₁)) p.fibreα₁ p.fibreβ₁ := rfl

theorem toOneNodePairChar_F₀_J (n : ℕ) :
    ((p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).F₀ n).J =
      plumbingPaperJ p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.hcharts₀ p.A₀
        (N₀.bPeriodMatrix P₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ (n + k₀)) p.fibreα₀ p.fibreβ₀ := rfl

theorem toOneNodePairChar_F₁_J_expand (n : ℕ) :
    ((p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).F₁ n).J =
      4 * (plumbingSpinPaperLogDet p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁
          p.A₁ +
        surfaceStructureConst
            (plumbingDifferentialAtlas p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁)
            (plumbingSpinAtlasMetric p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁) / 2 -
        Real.log (thetaCharNormSq
          (N₁.bPeriodMatrix P₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ (n + k₁)) p.fibreα₁ p.fibreβ₁)) :=
  rfl

theorem toOneNodePairChar_F₀_J_expand (n : ℕ) :
    ((p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).F₀ n).J =
      4 * (plumbingSpinPaperLogDet p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.hcharts₀
          p.A₀ +
        surfaceStructureConst
            (plumbingDifferentialAtlas p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀)
            (plumbingSpinAtlasMetric p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀) / 2 -
        Real.log (thetaCharNormSq
          (N₀.bPeriodMatrix P₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ (n + k₀)) p.fibreα₀ p.fibreβ₀)) :=
  rfl

theorem toOneNodePairChar_B₁_J :
    (p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).B₁.J =
      surfacePaperJ p.S₁ p.Q₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁)
        P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁ := rfl

theorem toOneNodePairChar_B₀_J :
    (p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).B₀.J =
      surfacePaperJ p.S₀ p.Q₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀)
        P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀ := rfl

theorem toOneNodePairChar_B₁_J_expand :
    (p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).B₁.J =
      4 * (surfaceSpinPaperLogDet p.S₁ p.Q₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁) +
        surfaceStructureConst p.S₁ (CitedInputs.baseAtlasMetric p.S₁ p.hcharts₁ p.A₁) / 2 -
        Real.log (thetaCharNormSq P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁)) := rfl

theorem toOneNodePairChar_B₀_J_expand :
    (p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).B₀.J =
      4 * (surfaceSpinPaperLogDet p.S₀ p.Q₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀) +
        surfaceStructureConst p.S₀ (CitedInputs.baseAtlasMetric p.S₀ p.hcharts₀ p.A₀) / 2 -
        Real.log (thetaCharNormSq P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀)) := rfl

theorem toOneNodePairChar_F₁_period (n : ℕ) (i j : ι₁ ⊕ Unit) :
    ((p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).F₁ n).period i j =
      (N₁.bCycles P₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ (n + k₁) i).integral
        (N₁.form p.hcharts₁ p.hfirst₁ p.hsecond₁ (n + k₁) j) := rfl

theorem toOneNodePairChar_F₀_period (n : ℕ) (i j : ι₀ ⊕ Unit) :
    ((p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).F₀ n).period i j =
      (N₀.bCycles P₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ (n + k₀) i).integral
        (N₀.form p.hcharts₀ p.hfirst₀ p.hsecond₀ (n + k₀) j) := rfl

theorem toOneNodePairChar_B₁_period (i j : ι₁) :
    (p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).B₁.period i j =
      (P₁.oldB i).integral (N₁.data (Sum.inl j)).seed := rfl

theorem toOneNodePairChar_B₀_period (i j : ι₀) :
    (p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).B₀.period i j =
      (P₀.oldB i).integral (N₀.data (Sum.inl j)).seed := rfl

theorem toOneNodePairChar_limit :
    (p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀
      htheta₀ hchar hC3 hC4 hζO hζS).limit =
      p.limitChar N₁ P₁ k₁ N₀ P₀ k₀ hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀ hchar hC3 hC4 hζO hζS :=
  rfl

end Audit

/-! #### Sanity check: the original producer is the case `b = 0`, base characteristic `0` -/

theorem thetaCharNormSq_base₁_of_zero (hzero : p.ZeroBaseCharacteristic) :
    thetaCharNormSq P₁.oldPeriodMatrix p.baseα₁ p.baseβ₁ = thetaNormSq P₁.oldPeriodMatrix := by
  rw [hzero.1, hzero.2.1, thetaCharNormSq_zero]

theorem thetaCharNormSq_base₀_of_zero (hzero : p.ZeroBaseCharacteristic) :
    thetaCharNormSq P₀.oldPeriodMatrix p.baseα₀ p.baseβ₀ = thetaNormSq P₀.oldPeriodMatrix := by
  rw [hzero.2.2.1, hzero.2.2.2, thetaCharNormSq_zero]

/-- The original `limit` re-derived from `limitChar`. -/
theorem limit_of_limitChar (hτ₁ : ∀ n, N₁.parameter (n + k₁) = p.τ n)
    (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
    (hpos₁ : ∀ x : ι₁ → ℝ, x ≠ 0 → 0 < quad (imMat P₁.oldPeriodMatrix) x)
    (htheta₁ : 0 < thetaNormSq P₁.oldPeriodMatrix)
    (hpos₀ : ∀ x : ι₀ → ℝ, x ≠ 0 → 0 < quad (imMat P₀.oldPeriodMatrix) x)
    (htheta₀ : 0 < thetaNormSq P₀.oldPeriodMatrix)
    (hchar : p.CharacteristicMatching) (hzero : p.ZeroBaseCharacteristic)
    (hC3 : p.C3) (hC4 : p.C4) (hζO : p.ScalarZetaZeroShift) (hζS : p.SpinZetaZeroShift) :
    Tendsto (fun n => (p.fibre₁ N₁ P₁ k₁ n).J - (p.fibre₀ N₀ P₀ k₀ n).J) atTop
      (𝓝 ((p.base₁ N₁ P₁).J - (p.base₀ N₀ P₀).J)) :=
  p.limitChar N₁ P₁ k₁ N₀ P₀ k₀ hτ₁ hτ₀ hpos₁
    ((p.thetaCharNormSq_base₁_of_zero N₁ P₁ hzero).symm ▸ htheta₁) hpos₀
    ((p.thetaCharNormSq_base₀_of_zero N₀ P₀ hzero).symm ▸ htheta₀)
    (p.characteristicMatchingNS_of_characteristicMatching hchar) hC3 hC4 hζO hζS

/-- **Sanity check.** `toOneNodePair` is literally `toOneNodePairChar` at node B-sign `b = 0`
and zero base characteristic. -/
theorem toOneNodePair_eq_toOneNodePairChar (genus : GeometricSurface → ℕ) (g₁ g₀ : ℕ)
    (hgenus : p.GenusData N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀)
    (hτ₁ : ∀ n, N₁.parameter (n + k₁) = p.τ n)
    (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
    (hpos₁ : ∀ x : ι₁ → ℝ, x ≠ 0 → 0 < quad (imMat P₁.oldPeriodMatrix) x)
    (htheta₁ : 0 < thetaNormSq P₁.oldPeriodMatrix)
    (hpos₀ : ∀ x : ι₀ → ℝ, x ≠ 0 → 0 < quad (imMat P₀.oldPeriodMatrix) x)
    (htheta₀ : 0 < thetaNormSq P₀.oldPeriodMatrix)
    (hchar : p.CharacteristicMatching) (hzero : p.ZeroBaseCharacteristic)
    (hC3 : p.C3) (hC4 : p.C4) (hζO : p.ScalarZetaZeroShift) (hζS : p.SpinZetaZeroShift) :
    p.toOneNodePair N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁ htheta₁ hpos₀ htheta₀
        hchar hzero hC3 hC4 hζO hζS =
      p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ genus g₁ g₀ hgenus hτ₁ hτ₀ hpos₁
        ((p.thetaCharNormSq_base₁_of_zero N₁ P₁ hzero).symm ▸ htheta₁) hpos₀
        ((p.thetaCharNormSq_base₀_of_zero N₀ P₀ hzero).symm ▸ htheta₀)
        (p.characteristicMatchingNS_of_characteristicMatching hchar) hC3 hC4 hζO hζS :=
  rfl

end Producer

end GeometricOneNodePair

end ArithCoh.Jorgenson.Degeneration.GeometricPair

/-! ### The theta-package version (`genus := thetaGenus`, spin characteristic `ε`) -/

namespace ArithCoh.Jorgenson.ThetaBridge

open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.Degeneration.Fay

section CharTheta

variable {M : Type} [TopologicalSpace M] (S : FiniteHolAtlas M)
  {κ : Type} [Fintype κ] [DecidableEq κ] (m : ArithCoh.Theta.SymplecticMarking S κ)

/-- **`htheta` at an arbitrary spin characteristic** from `SpinThetaVanishing`: if `ε` is the
spin characteristic of `c` w.r.t. `m` and `h⁰(c) = 0`, then `‖θ[ε/2]‖²(0, Ω) > 0`. -/
theorem thetaCharNormSq_pos_of_spinThetaVanishing (hRB : ArithCoh.Theta.RiemannBilinear S m)
    (c : ArithCoh.Theta.LineCocycle S) (hc : ArithCoh.Theta.SpinData S c)
    (hV : ArithCoh.Theta.SpinThetaVanishing S m c hc) (ε : ArithCoh.Theta.HalfChar κ)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m c hc ε) (h0 : c.h0 = 0)
    {Ω : Matrix κ κ ℂ} (hΩ : Ω = ArithCoh.Theta.periodMatrix S m) :
    0 < thetaCharNormSq Ω (fun i => ((ε.1 i).val : ℝ) / 2) (fun i => ((ε.2 i).val : ℝ) / 2) := by
  have hθ := (hV ε hε).mp h0
  rw [halfChar_theta_eq_riemannThetaChar] at hθ
  subst hΩ
  have hdet : 0 < (imMat (ArithCoh.Theta.periodMatrix S m)).det := hRB.isSiegel.2.det_pos
  unfold thetaCharNormSq
  exact mul_pos (Real.sqrt_pos.mpr hdet) (pow_pos (norm_pos_iff.mpr hθ) 2)

end CharTheta

namespace GeometricOneNodePair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)
  {r₁ : ℝ} {hr₁ : 1 / 4 < r₁} {hr1₁ : r₁ < 1}
  {r₀ : ℝ} {hr₀ : 1 / 4 < r₀} {hr1₀ : r₀ < 1}
  (N₁ : NormalizedSeedCollection (ι := ι₁) p.B₁ p.S₁ p.e₁₁ p.e₂₁)
  (P₁ : FixedBPeriodData N₁ r₁ hr₁ hr1₁) (k₁ : ℕ)
  (N₀ : NormalizedSeedCollection (ι := ι₀) p.B₀ p.S₀ p.e₁₀ p.e₂₀)
  (P₀ : FixedBPeriodData N₀ r₀ hr₀ hr1₀) (k₀ : ℕ)

/-- **`htheta` for a base, at its spin characteristic `ε`**, from `SpinThetaVanishing` and
`BaseSpinNoHarmonic`. -/
theorem htheta_char_of_baseSpinNoHarmonic
    {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold complexModel ∞ X] [CompactSpace X]
    (S : FiniteHolAtlas X) (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (Q : SpinAtlas S)
    {κ : Type} [Fintype κ] [DecidableEq κ] (m : ArithCoh.Theta.SymplecticMarking S κ)
    (hcard : ArithCoh.Theta.GenusEqMarkingCard S m)
    (hV : ArithCoh.Theta.SpinThetaVanishing S m (spinCocycle Q) (spinData_spinCocycle Q))
    (ε : ArithCoh.Theta.HalfChar κ)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) ε)
    (hS : CitedInputs.BaseSpinNoHarmonic S hcharts A Q)
    {Ω : Matrix κ κ ℂ} (hΩ : Ω = ArithCoh.Theta.periodMatrix S m)
    {α β : κ → ℝ} (hα : α = fun i => ((ε.1 i).val : ℝ) / 2)
    (hβ : β = fun i => ((ε.2 i).val : ℝ) / 2) :
    0 < thetaCharNormSq Ω α β := by
  subst hα hβ
  exact thetaCharNormSq_pos_of_spinThetaVanishing S m
    (ArithCoh.Theta.riemannBilinear_of_card m hcard) (spinCocycle Q) (spinData_spinCocycle Q)
    hV ε hε ((baseSpinNoHarmonic_iff_h0_eq_zero S hcharts A Q).mp hS) hΩ

/-- **`toThetaOneNodePairChar`.** `toThetaOneNodePair` with arbitrary spin characteristics
`ε₁, ε₀` of the bases (base characteristic `= εᵢ/2`, `hb₁, hb₀`) and the node B-sign of the
fibre characteristic free (`CharacteristicMatchingNS`). -/
def toThetaOneNodePairChar
    (m₁ : ArithCoh.Theta.SymplecticMarking p.S₁ ι₁) (hm₁ : ArithCoh.Theta.GenusEqMarkingCard p.S₁ m₁)
    (m₀ : ArithCoh.Theta.SymplecticMarking p.S₀ ι₀) (hm₀ : ArithCoh.Theta.GenusEqMarkingCard p.S₀ m₀)
    (hF₁ : ∀ᶠ n in atTop, ∃ mF : ArithCoh.Theta.SymplecticMarking (p.fibre₁ N₁ P₁ k₁ n).atlas
      (ι₁ ⊕ Unit), ArithCoh.Theta.GenusEqMarkingCard _ mF)
    (hF₀ : ∀ᶠ n in atTop, ∃ mF : ArithCoh.Theta.SymplecticMarking (p.fibre₀ N₀ P₀ k₀ n).atlas
      (ι₀ ⊕ Unit), ArithCoh.Theta.GenusEqMarkingCard _ mF)
    (hΩ₁ : P₁.oldPeriodMatrix = ArithCoh.Theta.periodMatrix p.S₁ m₁)
    (hΩ₀ : P₀.oldPeriodMatrix = ArithCoh.Theta.periodMatrix p.S₀ m₀)
    (hV₁ : ArithCoh.Theta.SpinThetaVanishing p.S₁ m₁ (spinCocycle p.Q₁) (spinData_spinCocycle p.Q₁))
    (hV₀ : ArithCoh.Theta.SpinThetaVanishing p.S₀ m₀ (spinCocycle p.Q₀) (spinData_spinCocycle p.Q₀))
    (ε₁ : ArithCoh.Theta.HalfChar ι₁) (ε₀ : ArithCoh.Theta.HalfChar ι₀)
    (hε₁ : ArithCoh.Theta.IsSpinCharacteristic p.S₁ m₁ (spinCocycle p.Q₁)
      (spinData_spinCocycle p.Q₁) ε₁)
    (hε₀ : ArithCoh.Theta.IsSpinCharacteristic p.S₀ m₀ (spinCocycle p.Q₀)
      (spinData_spinCocycle p.Q₀) ε₀)
    (hb₁ : p.baseα₁ = (fun i => ((ε₁.1 i).val : ℝ) / 2) ∧
      p.baseβ₁ = (fun i => ((ε₁.2 i).val : ℝ) / 2))
    (hb₀ : p.baseα₀ = (fun i => ((ε₀.1 i).val : ℝ) / 2) ∧
      p.baseβ₀ = (fun i => ((ε₀.2 i).val : ℝ) / 2))
    (hS₁ : CitedInputs.BaseSpinNoHarmonic p.S₁ p.hcharts₁ p.A₁ p.Q₁)
    (hS₀ : CitedInputs.BaseSpinNoHarmonic p.S₀ p.hcharts₀ p.A₀ p.Q₀)
    (hτ₁ : ∀ n, N₁.parameter (n + k₁) = p.τ n)
    (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
    (hchar : p.CharacteristicMatchingNS)
    (hC3 : p.C3) (hC4 : p.C4) (hζO : p.ScalarZetaZeroShift) (hζS : p.SpinZetaZeroShift) :
    GenusLawCurves.OneNodePair thetaGenus GeometricSurface.J
      (Fintype.card ι₁ + 1) (Fintype.card ι₀ + 1) :=
  p.toOneNodePairChar N₁ P₁ k₁ N₀ P₀ k₀ thetaGenus _ _
    (genusData_of_genusEqMarkingCard p N₁ P₁ k₁ N₀ P₀ k₀ m₁ hm₁ m₀ hm₀ hF₁ hF₀) hτ₁ hτ₀
    (hpos_of_genusEqMarkingCard p.S₁ m₁ hm₁ hΩ₁)
    (htheta_char_of_baseSpinNoHarmonic p.S₁ p.hcharts₁ p.A₁ p.Q₁ m₁ hm₁ hV₁ ε₁ hε₁ hS₁ hΩ₁
      hb₁.1 hb₁.2)
    (hpos_of_genusEqMarkingCard p.S₀ m₀ hm₀ hΩ₀)
    (htheta_char_of_baseSpinNoHarmonic p.S₀ p.hcharts₀ p.A₀ p.Q₀ m₀ hm₀ hV₀ ε₀ hε₀ hS₀ hΩ₀
      hb₀.1 hb₀.2)
    hchar hC3 hC4 hζO hζS

theorem toThetaOneNodePairChar_F₁
    (m₁ : ArithCoh.Theta.SymplecticMarking p.S₁ ι₁) (hm₁ : ArithCoh.Theta.GenusEqMarkingCard p.S₁ m₁)
    (m₀ : ArithCoh.Theta.SymplecticMarking p.S₀ ι₀) (hm₀ : ArithCoh.Theta.GenusEqMarkingCard p.S₀ m₀)
    (hF₁ hF₀ hΩ₁ hΩ₀ hV₁ hV₀) (ε₁ ε₀) (hε₁ hε₀ hb₁ hb₀ hS₁ hS₀ hτ₁ hτ₀ hchar hC3 hC4 hζO hζS) :
    (toThetaOneNodePairChar p N₁ P₁ k₁ N₀ P₀ k₀ m₁ hm₁ m₀ hm₀ hF₁ hF₀ hΩ₁ hΩ₀ hV₁ hV₀ ε₁ ε₀
      hε₁ hε₀ hb₁ hb₀ hS₁ hS₀ hτ₁ hτ₀ hchar hC3 hC4 hζO hζS).F₁ = p.fibre₁ N₁ P₁ k₁ := rfl

theorem toThetaOneNodePairChar_F₀
    (m₁ : ArithCoh.Theta.SymplecticMarking p.S₁ ι₁) (hm₁ : ArithCoh.Theta.GenusEqMarkingCard p.S₁ m₁)
    (m₀ : ArithCoh.Theta.SymplecticMarking p.S₀ ι₀) (hm₀ : ArithCoh.Theta.GenusEqMarkingCard p.S₀ m₀)
    (hF₁ hF₀ hΩ₁ hΩ₀ hV₁ hV₀) (ε₁ ε₀) (hε₁ hε₀ hb₁ hb₀ hS₁ hS₀ hτ₁ hτ₀ hchar hC3 hC4 hζO hζS) :
    (toThetaOneNodePairChar p N₁ P₁ k₁ N₀ P₀ k₀ m₁ hm₁ m₀ hm₀ hF₁ hF₀ hΩ₁ hΩ₀ hV₁ hV₀ ε₁ ε₀
      hε₁ hε₀ hb₁ hb₀ hS₁ hS₀ hτ₁ hτ₀ hchar hC3 hC4 hζO hζS).F₀ = p.fibre₀ N₀ P₀ k₀ := rfl

theorem toThetaOneNodePairChar_B₁
    (m₁ : ArithCoh.Theta.SymplecticMarking p.S₁ ι₁) (hm₁ : ArithCoh.Theta.GenusEqMarkingCard p.S₁ m₁)
    (m₀ : ArithCoh.Theta.SymplecticMarking p.S₀ ι₀) (hm₀ : ArithCoh.Theta.GenusEqMarkingCard p.S₀ m₀)
    (hF₁ hF₀ hΩ₁ hΩ₀ hV₁ hV₀) (ε₁ ε₀) (hε₁ hε₀ hb₁ hb₀ hS₁ hS₀ hτ₁ hτ₀ hchar hC3 hC4 hζO hζS) :
    (toThetaOneNodePairChar p N₁ P₁ k₁ N₀ P₀ k₀ m₁ hm₁ m₀ hm₀ hF₁ hF₀ hΩ₁ hΩ₀ hV₁ hV₀ ε₁ ε₀
      hε₁ hε₀ hb₁ hb₀ hS₁ hS₀ hτ₁ hτ₀ hchar hC3 hC4 hζO hζS).B₁ = p.base₁ N₁ P₁ := rfl

theorem toThetaOneNodePairChar_B₀
    (m₁ : ArithCoh.Theta.SymplecticMarking p.S₁ ι₁) (hm₁ : ArithCoh.Theta.GenusEqMarkingCard p.S₁ m₁)
    (m₀ : ArithCoh.Theta.SymplecticMarking p.S₀ ι₀) (hm₀ : ArithCoh.Theta.GenusEqMarkingCard p.S₀ m₀)
    (hF₁ hF₀ hΩ₁ hΩ₀ hV₁ hV₀) (ε₁ ε₀) (hε₁ hε₀ hb₁ hb₀ hS₁ hS₀ hτ₁ hτ₀ hchar hC3 hC4 hζO hζS) :
    (toThetaOneNodePairChar p N₁ P₁ k₁ N₀ P₀ k₀ m₁ hm₁ m₀ hm₀ hF₁ hF₀ hΩ₁ hΩ₀ hV₁ hV₀ ε₁ ε₀
      hε₁ hε₀ hb₁ hb₀ hS₁ hS₀ hτ₁ hτ₀ hchar hC3 hC4 hζO hζS).B₀ = p.base₀ N₀ P₀ := rfl

/-- The base characteristic `0` is `ε = 0`. -/
theorem baseChar_zero_halfChar {κ : Type} {α β : κ → ℝ} (hα : α = 0) (hβ : β = 0) :
    α = (fun i => (((0 : ArithCoh.Theta.HalfChar κ).1 i).val : ℝ) / 2) ∧
      β = (fun i => (((0 : ArithCoh.Theta.HalfChar κ).2 i).val : ℝ) / 2) := by
  subst hα hβ
  constructor <;> funext i <;> simp

/-- **Sanity check.** `toThetaOneNodePair` is literally `toThetaOneNodePairChar` at `ε = 0`,
node B-sign `0`. -/
theorem toThetaOneNodePair_eq_toThetaOneNodePairChar
    (m₁ : ArithCoh.Theta.SymplecticMarking p.S₁ ι₁) (hm₁ : ArithCoh.Theta.GenusEqMarkingCard p.S₁ m₁)
    (m₀ : ArithCoh.Theta.SymplecticMarking p.S₀ ι₀) (hm₀ : ArithCoh.Theta.GenusEqMarkingCard p.S₀ m₀)
    (hF₁ : ∀ᶠ n in atTop, ∃ mF : ArithCoh.Theta.SymplecticMarking (p.fibre₁ N₁ P₁ k₁ n).atlas
      (ι₁ ⊕ Unit), ArithCoh.Theta.GenusEqMarkingCard _ mF)
    (hF₀ : ∀ᶠ n in atTop, ∃ mF : ArithCoh.Theta.SymplecticMarking (p.fibre₀ N₀ P₀ k₀ n).atlas
      (ι₀ ⊕ Unit), ArithCoh.Theta.GenusEqMarkingCard _ mF)
    (hΩ₁ : P₁.oldPeriodMatrix = ArithCoh.Theta.periodMatrix p.S₁ m₁)
    (hΩ₀ : P₀.oldPeriodMatrix = ArithCoh.Theta.periodMatrix p.S₀ m₀)
    (hV₁ : ArithCoh.Theta.SpinThetaVanishing p.S₁ m₁ (spinCocycle p.Q₁) (spinData_spinCocycle p.Q₁))
    (hV₀ : ArithCoh.Theta.SpinThetaVanishing p.S₀ m₀ (spinCocycle p.Q₀) (spinData_spinCocycle p.Q₀))
    (hε₁ : ArithCoh.Theta.IsSpinCharacteristic p.S₁ m₁ (spinCocycle p.Q₁)
      (spinData_spinCocycle p.Q₁) 0)
    (hε₀ : ArithCoh.Theta.IsSpinCharacteristic p.S₀ m₀ (spinCocycle p.Q₀)
      (spinData_spinCocycle p.Q₀) 0)
    (hS₁ : CitedInputs.BaseSpinNoHarmonic p.S₁ p.hcharts₁ p.A₁ p.Q₁)
    (hS₀ : CitedInputs.BaseSpinNoHarmonic p.S₀ p.hcharts₀ p.A₀ p.Q₀)
    (hτ₁ : ∀ n, N₁.parameter (n + k₁) = p.τ n)
    (hτ₀ : ∀ n, N₀.parameter (n + k₀) = p.τ n)
    (hchar : p.CharacteristicMatching) (hzero : p.ZeroBaseCharacteristic)
    (hC3 : p.C3) (hC4 : p.C4) (hζO : p.ScalarZetaZeroShift) (hζS : p.SpinZetaZeroShift) :
    toThetaOneNodePair p N₁ P₁ k₁ N₀ P₀ k₀ m₁ hm₁ m₀ hm₀ hF₁ hF₀ hΩ₁ hΩ₀ hV₁ hV₀ hε₁ hε₀
        hS₁ hS₀ hτ₁ hτ₀ hchar hzero hC3 hC4 hζO hζS =
      toThetaOneNodePairChar p N₁ P₁ k₁ N₀ P₀ k₀ m₁ hm₁ m₀ hm₀ hF₁ hF₀ hΩ₁ hΩ₀ hV₁ hV₀ 0 0
        hε₁ hε₀ (baseChar_zero_halfChar hzero.1 hzero.2.1)
        (baseChar_zero_halfChar hzero.2.2.1 hzero.2.2.2) hS₁ hS₀ hτ₁ hτ₀
        (p.characteristicMatchingNS_of_characteristicMatching hchar) hC3 hC4 hζO hζS :=
  rfl

end GeometricOneNodePair

end ArithCoh.Jorgenson.ThetaBridge
