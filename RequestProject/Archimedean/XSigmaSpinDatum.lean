module

public import RequestProject.Archimedean.XSigmaLineHolAtlas
public import RequestProject.Theta.Core.Statements

/-!
# Spin structures on `X_σ`: the spin datum, its characteristic and its metric

A **spin datum** on a line `L : C.X.Modules` is an isomorphism `L ⊗ L ≅ K_{X_σ}` on the complex
fibre, written in every frame chart of `L`: a nowhere-vanishing holomorphic `hᵢ` with
`hᵢ gᵢⱼ² = T'ᵢⱼ · (hⱼ ∘ Tᵢⱼ)` (`gᵢⱼ` the frame transition of `L`, `Tᵢⱼ` the chart transition, whose
derivative is the cocycle of `K`). In the frame `eᵢ` it says `eᵢ ⊗ eᵢ ↦ hᵢ dzᵢ`.

* `XSigmaSpinDatum.spinData`: the theta package's `SpinData` of `xSigmaLineCocycle L P`;
* `xSigmaSpinCharacteristic S P m`: the spin characteristic of `S` with respect to a symplectic
  marking `m` of the frame atlas, `ε = (q(aᵢ), q(bᵢ))` (`spinQuadratic`); it is *the* `ε` with
  `IsSpinCharacteristic` (`xSigmaSpinCharacteristic_spec`, `_unique`). It is not a free field.
* `xSigmaSpinMetric S A`: the metric on `L` determined by an area density `A` (weights on the frame
  charts of `L`) through the spin isomorphism: the square root of the metric `|dz|² = 1/A` that `A`
  induces on `K`, i.e. `‖eᵢ‖² = (|hᵢ|² / Aᵢ)^{1/2}`. In a spin frame (`hᵢ = 1`) this is `A^{-1/2}`,
  Jorgenson's `spinAnalyticMetric` (`ρ^{1/2}`).

The isomorphism `h` is unique up to a constant `λ ∈ ℂ^×` on compact connected `X_σ`
(`h'/h` is a global nowhere-vanishing holomorphic function). Rescaling `h` by `λ` multiplies the
metric by the constant `|λ|`, which does not change `∂̄*∂̄` (hence not its spectrum), and does not
change the spin quadratic form (rescale the lift `u` by `λ^{-1/2}`). So no free choice survives.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance xSigmaSpinDatumTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- **A spin structure on `L` over `X_σ`**: the isomorphism `L ⊗ L ≅ K` in every frame chart. -/
structure XSigmaSpinDatum where
  /-- `eᵢ ⊗ eᵢ ↦ hᵢ dzᵢ`. -/
  h : ComplexFibreLineFrameChartIndex C σ L → ℂ → ℂ
  holo : ∀ i, DifferentiableOn ℂ (h i) (complexFibreLineFrameChart C σ hSmooth L i).target
  ne_zero : ∀ i z, z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target → h i z ≠ 0
  spin : ∀ i j z, z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source →
    h i z * complexFibreLineFrameCoefficient C σ hSmooth L i j z ^ 2 =
      deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z *
        h j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z)

variable {C σ hSmooth L}

namespace XSigmaSpinDatum

/-- The spin datum is a spin structure (`SpinData`) of the line cocycle of `L`. -/
theorem spinData (S : XSigmaSpinDatum C σ hSmooth L)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    ArithCoh.Theta.SpinData (xSigmaLineHolAtlas C σ hSmooth L P) (xSigmaLineCocycle C σ hSmooth L P) :=
  ⟨fun k => S.h k.val, fun k => ⟨S.holo k.val, S.ne_zero k.val⟩, fun k l z hz => by
    rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz]
    exact S.spin k.val l.val z hz⟩

end XSigmaSpinDatum

/-! ### The spin characteristic -/

section Characteristic

variable (S : XSigmaSpinDatum C σ hSmooth L) (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  {κ : Type} [Fintype κ]

/-- **The spin characteristic of `S` with respect to `m`**: `ε = (q(aᵢ))ᵢ`, `ε' = (q(bᵢ))ᵢ`. -/
def xSigmaSpinCharacteristic
    (m : ArithCoh.Theta.SymplecticMarking (xSigmaLineHolAtlas C σ hSmooth L P) κ) :
    ArithCoh.Theta.HalfChar κ :=
  (fun i => ArithCoh.Theta.spinQuadratic _ (xSigmaLineCocycle C σ hSmooth L P) (S.spinData P)
      (m.a i).toImmersedLoop,
    fun i => ArithCoh.Theta.spinQuadratic _ (xSigmaLineCocycle C σ hSmooth L P) (S.spinData P)
      (m.b i).toImmersedLoop)

theorem xSigmaSpinCharacteristic_spec
    (m : ArithCoh.Theta.SymplecticMarking (xSigmaLineHolAtlas C σ hSmooth L P) κ) :
    ArithCoh.Theta.IsSpinCharacteristic _ m (xSigmaLineCocycle C σ hSmooth L P) (S.spinData P)
      (xSigmaSpinCharacteristic S P m) := rfl

theorem xSigmaSpinCharacteristic_unique
    (m : ArithCoh.Theta.SymplecticMarking (xSigmaLineHolAtlas C σ hSmooth L P) κ)
    (ε : ArithCoh.Theta.HalfChar κ)
    (hε : ArithCoh.Theta.IsSpinCharacteristic _ m (xSigmaLineCocycle C σ hSmooth L P)
      (S.spinData P) ε) : ε = xSigmaSpinCharacteristic S P m := hε

end Characteristic

/-! ### The spin metric determined by the area density -/

section Metric

variable (S : XSigmaSpinDatum C σ hSmooth L) (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)

/-- `‖eᵢ‖² = (|hᵢ|² / Aᵢ)^{1/2}`: the square root of the metric `1/A` on `K`, via `S`. -/
def xSigmaSpinMetricWeight (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℝ :=
  Real.sqrt (‖S.h i z‖ ^ 2 / A.weight i z)

theorem xSigmaSpinMetricWeight_smooth (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContDiffOn ℝ ∞ (xSigmaSpinMetricWeight S A i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  have ho := (complexFibreLineFrameChart C σ hSmooth L i).open_target
  have hh : ContDiffOn ℝ ∞ (S.h i) (complexFibreLineFrameChart C σ hSmooth L i).target :=
    ((S.holo i).contDiffOn ho).restrict_scalars ℝ
  refine ((hh.norm_sq ℝ).div (A.smooth i) fun z hz => (A.positive i z hz).ne').sqrt ?_
  intro z hz
  exact (div_pos (pow_pos (norm_pos_iff.mpr (S.ne_zero i z hz)) 2) (A.positive i z hz)).ne'

theorem xSigmaSpinMetricWeight_positive (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    0 < xSigmaSpinMetricWeight S A i z :=
  Real.sqrt_pos.mpr (div_pos (pow_pos (norm_pos_iff.mpr (S.ne_zero i z hz)) 2) (A.positive i z hz))

theorem xSigmaSpinMetricWeight_transition (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    xSigmaSpinMetricWeight S A i z =
      Complex.normSq (complexFibreLineFrameCoefficient C σ hSmooth L j i
        (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z)) *
      xSigmaSpinMetricWeight S A j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  unfold xSigmaSpinMetricWeight
  have hTz : ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) z ∈
      (complexFibreLineFrameChart C σ hSmooth L j).target :=
    (complexFibreLineFrameChart C σ hSmooth L j).map_source hz.2
  have hrev := complexFibreLineFrameCoefficient_mul_reverse_transport C σ hSmooth L i j z hz
  have hspin := congrArg (fun w : ℂ => ‖w‖ ^ 2) (S.spin i j z hz)
  have hA := A.transition i j z hz
  have hAi := A.positive i z hz.1
  revert hTz hrev hspin hA hAi
  generalize hT : ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j)) = T
  intro hTz hrev hspin hA hAi
  simp only [norm_mul, norm_pow] at hspin
  rw [Complex.normSq_eq_norm_sq] at hA ⊢
  set g := ‖complexFibreLineFrameCoefficient C σ hSmooth L i j z‖
  set g' := ‖complexFibreLineFrameCoefficient C σ hSmooth L j i (T z)‖
  have hgg : g * g' = 1 := by
    have := congrArg norm hrev
    rwa [norm_mul, norm_one] at this
  have hAj := A.positive j (T z) hTz
  have hd : 0 < ‖deriv T z‖ ^ 2 := by
    rcases (sq_nonneg ‖deriv T z‖).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hA; exact absurd hA hAi.ne'
  have hg0 : 0 ≤ g' := norm_nonneg _
  have key : ‖S.h i z‖ ^ 2 / A.weight i z = (g' ^ 2) ^ 2 * (‖S.h j (T z)‖ ^ 2 / A.weight j (T z)) := by
    have e1 : ‖S.h i z‖ ^ 2 = (g' ^ 2) ^ 2 * (‖deriv T z‖ ^ 2 * ‖S.h j (T z)‖ ^ 2) := by
      calc ‖S.h i z‖ ^ 2 = ‖S.h i z‖ ^ 2 * (g * g') ^ 4 := by rw [hgg]; ring
        _ = (g' ^ 2) ^ 2 * (‖S.h i z‖ * g ^ 2) ^ 2 := by ring
        _ = _ := by rw [hspin]; ring
    have hd' : ‖deriv T z‖ ≠ 0 := fun h0 => by rw [h0] at hd; simp at hd
    rw [hA, e1]
    field_simp
  rw [key, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- **The metric on `L` determined by `A` through the spin isomorphism `S`.** -/
def xSigmaSpinMetric : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L where
  weight := xSigmaSpinMetricWeight S A
  smooth := xSigmaSpinMetricWeight_smooth S A
  positive := xSigmaSpinMetricWeight_positive S A
  transition := xSigmaSpinMetricWeight_transition S A

end Metric

end ArithCoh.Archimedean
