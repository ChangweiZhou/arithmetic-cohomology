module

public import RequestProject.Archimedean.ChartForms
public import RequestProject.Archimedean.ComplexFibreAnalyticSerrePerfectPairing
public import RequestProject.Archimedean.ComplexFibreComplementaryInverseMetric
public import RequestProject.Archimedean.ComplexFibreIntegratedDeterminantLineSpectralScaling
public import RequestProject.Jorgenson.ForwardDeligneQuillenMetric

/-!
# Deligne §1.2–1.3: the normalization constants on X_σ

Deligne normalizes the pre-Hilbert structure on `Γ(X, Ω^{0,q}(V))` by the density
`(−1/2πi) ⟨v₁,v₂⟩_h α ∧ ᾱ` (`α` a unit (1,0)-form) and recalls
`(−1/2πi) dz ∧ dz̄ = (1/π) dx dy`. The branch's actual X_σ metrics are

* degree 0: `∫ H |v|² A dx dy` (`complexFibreIntegratedH0_inner`), and
* degree 1: `∫ H |φ|² dx dy` for `φ dz̄` (`complexFibreSupportedFormPairingDensity`),

summed over the frame partition. With `A dx dy` the area form of `g`, Deligne's two
pre-Hilbert structures are *both* `1/π` times the branch's. Hence Deligne's structure
for `(g, h)` is exactly the branch's structure for `(A, H/π)`, i.e. for the constant
line-metric rescaling `complexFibreSmoothLineCoefficientMetricScale H (1/π)`.

Proved here:

* `deligne_density_dz_wedge_dzbar`: `(−1/2πi)·[dz∧dz̄] = 1/π` in the oriented frame
  `(1, i)` of `ChartForms` (where `[dz∧dz̄] = −2i`).
* `deligne_serre_trace_factor`: Deligne's trace `(1/2πi)∫` times the branch's oriented
  wedge factor `2i` (`complexFibreSupportedMetricConjugateSerreDensity_eq_pairingDensity`)
  is `1/π`.
* `deligneTorsionNorm_lineMetricScale`: for any constant `d > 0`, the canonical identity
  of cohomology `det H•(X,V)_H ≅ det H•(X,V)_{dH}` multiplies `deligneTorsionNorm` by
  `√d^{h⁰}/√d^{h¹}`; `det'` is unchanged (constant-rescaling law, proved on the branch
  from the actual heat traces). With `d = 1/π` this is the conversion between Deligne's
  normalization and the branch's (`deligneTorsionNorm_deligneNormalization`):
  `‖·‖_{a.t.,Deligne} = π^{-χ/2} ‖·‖_{a.t.,branch}`, `χ = h⁰ − h¹`.
* `complementaryL2Pairing`: the actual L² pairing on complementary holomorphic sections
  `t ∈ H⁰(X, V')`, `V' = K ⊗ V^∨` realized by `ComplexFibreComplementaryHolomorphicSections`
  (coefficients with transition `g_ij⁻¹ · (chart derivative)`), with fibre metric `H⁻¹`:
  `Σ_i ∫ w_i conj(t_i) t'_i / H_i dx dy`. It equals the H¹(V) inner product of the Serre
  partners (`inner_complementaryEquiv_symm`), so the conjugate-linear Serre identification
  `H⁰(V') ≅ conj H¹(V)` is an isometry for the branch metrics, hence also for Deligne's
  (both sides scale by `1/π`).
* `deligne_serrePairing_eq_inner`: Deligne's Serre pairing `(1/2πi)∫ α∧β` on H¹(V) × H⁰(V')
  equals `(1/π)⟪eC⁻¹ t, u⟫_branch`, which is the Deligne-normalized H¹ inner product
  `⟪eC⁻¹ t, u⟫_Deligne`. So in Deligne's normalization Serre duality is literally
  "pair with the Riesz partner", with no stray constant: this is why Deligne inserted π.

What is *not* available on the branch: `V' = Hom(V, Ω¹)` as a `C.X.Modules` object with its
own Dolbeault complex, `H¹(X, V')` and `det H•(X, V')`. The determinant-level Lemma 1.3 is
therefore proved in the abstract finite Hermitian model `ForwardDeligneSerreDeterminant`,
whose hypotheses are exactly the two identities proved here for `q = 1`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.FiniteHermitian ArithCoh.Archimedean
open scoped InnerProductSpace ComplexConjugate

namespace ArithCoh.Jorgenson.DeligneSerre

/-! ### Pure constants -/

/-- `(−1/2πi) dz ∧ dz̄ = (1/π) dx ∧ dy`, with the branch's oriented coefficient. -/
theorem deligne_density_dz_wedge_dzbar :
    (-1 / (2 * (Real.pi : ℂ) * Complex.I)) * orientedCoefficient (wedgeOne dz dbarz) =
      1 / (Real.pi : ℂ) := by
  rw [dz_wedge_dbarz_orientation]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Deligne's trace `(1/2πi)∫` composed with the branch's wedge factor `2i` is `1/π`. -/
theorem deligne_serre_trace_factor :
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (2 * Complex.I) = 1 / (Real.pi : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- On (0,1)-forms `φ dz̄ ⊗ v`, Deligne's density `(−1/2πi)|φ|²h · dz̄∧dz` (read with the
positive orientation, i.e. `(1/2πi)|φ|²h · dz∧dz̄` up to the orientation sign Deligne
suppresses) is `(1/π)|φ|²h dx dy`: the oriented coefficient of `dz̄ ∧ dz` is `2i`. -/
theorem deligne_density_dzbar_wedge_dz :
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) * orientedCoefficient (wedgeOne dbarz dz) =
      1 / (Real.pi : ℂ) := by
  rw [dbarz_wedge_dz_orientation, deligne_serre_trace_factor]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance deligneSerreNormalizationPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-! ### Constant rescaling of `deligneTorsionNorm` -/

section Rescaling

variable (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "n0" => Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H)
local notation "n1" => Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A H)
local notation "e" => complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv
  C σ hSmooth L P A H d hd

/-- Constant-rescaling law for Deligne's analytic-torsion norm: the L² part scales by
`√d^{h⁰}/√d^{h¹}`, the regularized determinant `det'` is unchanged. -/
theorem deligneTorsionNorm_lineMetricScale
    (t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H) :
    DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A Hd (e t) =
      ((Real.sqrt d) ^ n0 / (Real.sqrt d) ^ n1) *
        DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A H t := by
  unfold DeligneQuillen.deligneTorsionNorm
  rw [complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv_norm,
    complexFibreLineMetricScale_actual_fullOneZetaDeterminant]
  ring

/-- The squared form: `‖·‖²` acquires `d^{h⁰ - h¹}` (written without subtraction). -/
theorem deligneTorsionNorm_lineMetricScale_sq
    (t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H) :
    DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A Hd (e t) ^ 2 * d ^ n1 =
      d ^ n0 * DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A H t ^ 2 := by
  rw [deligneTorsionNorm_lineMetricScale]
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have hs0 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  rw [mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm n0 2, mul_comm n1 2,
    pow_mul, pow_mul, hs]
  have : d ^ n1 ≠ 0 := pow_ne_zero _ hd.ne'
  field_simp

/-- Logarithmic form: `log ‖e t‖_{a.t.} = log ‖t‖_{a.t.} + (h⁰ − h¹)/2 · log d`. -/
theorem log_deligneTorsionNorm_lineMetricScale
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0) :
    Real.log (DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A Hd (e t)) =
      Real.log (DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A H t) +
        ((n0 : ℝ) - n1) / 2 * Real.log d := by
  rw [deligneTorsionNorm_lineMetricScale]
  have hpos := DeligneQuillen.deligneTorsionNorm_pos C σ hSmooth L P A H ht
  have hs := Real.sqrt_pos.2 hd
  rw [Real.log_mul (div_pos (pow_pos hs _) (pow_pos hs _)).ne' hpos.ne',
    Real.log_div (pow_pos hs _).ne' (pow_pos hs _).ne', Real.log_pow, Real.log_pow,
    Real.log_sqrt hd.le]
  ring

end Rescaling

/-- Deligne's line-metric normalization: `h ↦ h/π` on both degrees. -/
abbrev deligneNormalizedMetric : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L :=
  complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H (1 / Real.pi)
    (one_div_pos.mpr Real.pi_pos)

/-- **Task (2).** Deligne's normalization `(−1/2πi) dz∧dz̄ = (1/π) dx dy` versus the branch's
`dx dy`: `‖·‖_{a.t.,Deligne} = (√(1/π))^{h⁰}/(√(1/π))^{h¹} · ‖·‖_{a.t.,branch}` along the
canonical identification of cohomology. -/
theorem deligneTorsionNorm_deligneNormalization
    (t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H) :
    DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A (deligneNormalizedMetric C σ hSmooth L H)
        (complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv
          C σ hSmooth L P A H (1 / Real.pi) (one_div_pos.mpr Real.pi_pos) t) =
      ((Real.sqrt (1 / Real.pi)) ^ Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H) /
          (Real.sqrt (1 / Real.pi)) ^ Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A H)) *
        DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A H t :=
  deligneTorsionNorm_lineMetricScale C σ hSmooth L P A H _ _ t

/-- Logarithmic form of task (2): `log‖·‖_Deligne = log‖·‖_branch − (χ/2) log π`. -/
theorem log_deligneTorsionNorm_deligneNormalization
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0) :
    Real.log (DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A
        (deligneNormalizedMetric C σ hSmooth L H)
        (complexFibreIntegratedCohomologyDeterminantLineMetricScaleEquiv
          C σ hSmooth L P A H (1 / Real.pi) (one_div_pos.mpr Real.pi_pos) t)) =
      Real.log (DeligneQuillen.deligneTorsionNorm C σ hSmooth L P A H t) -
        ((Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H) : ℝ) -
          Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A H)) / 2 *
          Real.log Real.pi := by
  rw [log_deligneTorsionNorm_lineMetricScale C σ hSmooth L P A H _ _ ht, one_div,
    Real.log_inv]
  ring

/-! ### The Serre pairing and the L² metric on H⁰(V') -/

local notation "H1" => ComplexFibreIntegratedH1 C σ hSmooth L P A H
local notation "Comp" => ComplexFibreComplementaryHolomorphicSections C σ hSmooth L
local notation "eC" => complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth L H P A
local notation "Graph" => complexFibreIntegratedAdjointGraph C σ hSmooth L P A H
local notation "Dstar" => complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H

local instance deligneSerreGraphModule : Module ℂ Graph := Submodule.module Graph
local instance deligneSerreHarmonicModule : Module ℂ (LinearMap.ker (Dstar).toLinearMap) :=
  Submodule.module (LinearMap.ker (Dstar).toLinearMap)
local instance deligneSerreGraphInnerProductSpace : InnerProductSpace ℂ Graph :=
  Submodule.innerProductSpace Graph
local instance deligneSerreHarmonicInnerProductSpace :
    InnerProductSpace ℂ (LinearMap.ker (Dstar).toLinearMap) :=
  Submodule.innerProductSpace (LinearMap.ker (Dstar).toLinearMap)

/-- The actual L² pairing on `H⁰(X, V')`, `V' = K ⊗ V^∨` with fibre metric `H⁻¹`, in the
branch's `dx dy` normalization (conjugate-linear in the first slot). -/
def complementaryL2Pairing (t t' : Comp) : ℂ :=
  ∑ i : P.frames, ∫ z, (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
    (conj (t.val i.val z) * t'.val i.val z / (H.weight i.val z : ℂ))

omit [NumberField K] in
private theorem density_inverse_metric (h : ℝ) (a b : ℂ) :
    (h : ℂ) * conj (conj a / (h : ℂ)) * (conj b / (h : ℂ)) = conj b * a / (h : ℂ) := by
  by_cases h0 : (h : ℂ) = 0
  · simp [h0]
  · rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    field_simp

/-- **Serre isometry in degree one (actual).** The Serre partner map `eC⁻¹ : H⁰(V') → H¹(V)`
(conjugate-linear) carries the actual L² pairing of `H⁰(V')` (fibre metric `H⁻¹`) to the
actual H¹(V) inner product. -/
theorem inner_complementaryEquiv_symm (t t' : Comp) :
    ⟪(eC).symm t', (eC).symm t⟫_ℂ = complementaryL2Pairing C σ hSmooth L P H t t' := by
  have he := complexFibreIntegratedH1_inner C σ hSmooth L P A H ((eC).symm t') ((eC).symm t)
  rw [he]
  change ⟪complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H ((eC).symm t'),
    complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H ((eC).symm t)⟫_ℂ = _
  rw [complexFibreIntegratedH1EquivComplementaryHolomorphic_symm_harmonic,
    complexFibreIntegratedH1EquivComplementaryHolomorphic_symm_harmonic,
    ← complexFibreIntegratedHarmonicOne_input_inner,
    complexFibreComplementaryHolomorphicToHarmonicOne_input,
    complexFibreComplementaryHolomorphicToHarmonicOne_input,
    complexFibreSmoothFormToL2_inner]
  unfold complexFibreIntegratedFormPairing complementaryL2Pairing
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Filter.Eventually.of_forall
    fun z => ?_)
  simp only [complexFibreSupportedFormPairingDensity,
    complexFibreComplementaryInverseMetricForm_coefficient]
  rw [density_inverse_metric]

/-- **Deligne's Serre pairing (actual).** With Deligne's trace `(1/2πi)∫`, the analytic Serre
pairing of `u ∈ H¹(V)` and `t ∈ H⁰(V')` is `(1/π)⟪eC⁻¹ t, u⟫` in branch metrics, i.e. the
H¹ inner product in Deligne's (`1/π`-normalized) metric. -/
theorem deligne_serrePairing_eq_inner (u : H1) (t : Comp) :
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H u t =
      (1 / (Real.pi : ℂ)) * ⟪(eC).symm t, u⟫_ℂ := by
  rw [complexFibreIntegratedAnalyticSerrePairing_apply, ← mul_assoc,
    deligne_serre_trace_factor]

/-- The same statement, as the oriented integral on smooth harmonic representatives. -/
theorem deligne_serrePairing_orientedIntegral (u : H1) (t : Comp) :
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        complexFibreHarmonicSerrePairing C σ hSmooth L P A H
          (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H
            (complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H u))
          (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t) =
      (1 / (Real.pi : ℂ)) * ⟪(eC).symm t, u⟫_ℂ := by
  rw [← complexFibreIntegratedAnalyticSerrePairing_eq_orientedIntegral,
    deligne_serrePairing_eq_inner]

/-- In Deligne's normalization both the H¹(V) and H⁰(V') metrics are `1/π` times the branch
ones, so the Serre partner map is isometric there as well. -/
theorem deligne_complementary_isometry (t t' : Comp) :
    (1 / (Real.pi : ℂ)) * ⟪(eC).symm t', (eC).symm t⟫_ℂ =
      (1 / (Real.pi : ℂ)) * complementaryL2Pairing C σ hSmooth L P H t t' := by
  rw [inner_complementaryEquiv_symm]

end ArithCoh.Jorgenson.DeligneSerre
