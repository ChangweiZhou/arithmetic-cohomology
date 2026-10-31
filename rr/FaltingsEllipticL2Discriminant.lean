import RequestProject.Faltings.Elliptic.FibreTorusMeasure
import RequestProject.Faltings.Elliptic.ModularDelta
import RequestProject.Archimedean.ComplexFibreIntrinsicHolomorphicFormPairing

/-! # E09, archimedean half: `‖(2π)¹² Δ dz^{⊗12}‖ = (2π)¹² ‖Δ‖(τ)` for the L² metric (M20d)

Faltings p. 419, proof of Theorem 7(b): "the L² norm of ω gives the volumes". On an elliptic
complex fibre `X_σ ≅ C/⟨1, τ⟩`, `b = Im τ`, the L² metric on `Γ(X_σ, Ω¹)` is the built intrinsic
pairing `⟨ω, ψ⟩ = (i/2) ∫ ψ ∧ ω̄` (`complexFibreHolomorphicOneFormPairing`, a literal finite
partition sum of chart integrals, with its normed space
`ComplexFibreHolomorphicOneFormEnergySection`). This file proves, for the uniformization data
`U : FaltingsEllipticFibreUniformization` (Jorgenson session, pending existence) and any form `ω`
whose pullback along `coord` is `dz` (`FaltingsEllipticFibreUniformization.IsDz`):

* `FaltingsEllipticFibreUniformization.pairing_self_of_isDz`: `⟨dz, dz⟩ = b` (the chart-wise
  holomorphic change of variables `U.chart_lintegral` on a fundamental parallelogram and `Σ P_k = 1`);
* `faltingsEllipticL2Norm_of_isDz`: `‖dz‖_{L²} = √b`, so `dz/√b` is orthonormal
  (`faltingsEllipticL2Norm_dz_div_sqrt`);
* `faltingsElliptic_discriminantSection_L2Norm`: if a section of `Γ(Ω¹)^{⊗12}` is `a · e^{⊗12}`
  and `e = c · dz` with `a c¹² = (2π)¹² Δ(τ)`, i.e. the section is `(2π)¹² Δ(τ) dz^{⊗12}`, its norm
  for the induced metric `‖a e^{⊗12}‖ = |a| ‖e‖¹²` is `(2π)¹² ‖Δ‖(τ)`;
* `faltingsElliptic_archimedeanDelta_eq`: hence `δ_σ := -log ‖s‖ = -log((2π)¹² ‖Δ‖(τ))`.

No hypothesis beyond `U` (data, pending in M20d) and the defining property `IsDz` of `ω`.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology ENNReal ComplexConjugate InnerProductSpace Real

namespace ArithCoh.Faltings.Elliptic

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local instance faltingsEllipticL2Topology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable {A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)}

/-- `ω` is the differential `dz` of the uniformization: in every frame chart `φ_i`,
`ω_i(φ_i(coord u)) · (φ_i ∘ coord)'(u) = 1`, i.e. `(φ_i ∘ coord)^* ω = dz`. -/
def FaltingsEllipticFibreUniformization.IsDz (U : FaltingsEllipticFibreUniformization C σ hSmooth A)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) : Prop :=
  ∀ (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (u : ℂ),
    U.coord u ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) i).source →
    ω.val i (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
        (U.coord u)) *
      deriv (fun v => complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) i (U.coord v)) u = 1

/-- The L² norm on `Γ(X_σ, Ω¹)`: the norm of the built intrinsic pairing. -/
def faltingsEllipticL2Norm
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) : ℝ :=
  ‖complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth P ω‖

theorem faltingsEllipticL2Norm_sq
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    faltingsEllipticL2Norm P ω ^ 2 =
      (complexFibreHolomorphicOneFormPairing C σ hSmooth P ω ω).re := by
  rw [faltingsEllipticL2Norm, @norm_sq_eq_re_inner ℂ,
    complexFibreHolomorphicOneFormEnergySection_inner]
  rfl

theorem faltingsEllipticL2Norm_smul
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (c : ℂ) (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    faltingsEllipticL2Norm P (c • ω) = ‖c‖ * faltingsEllipticL2Norm P ω := by
  rw [faltingsEllipticL2Norm, faltingsEllipticL2Norm, LinearEquiv.map_smul, norm_smul]

theorem faltingsEllipticL2Norm_nonneg
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    0 ≤ faltingsEllipticL2Norm P ω := norm_nonneg _

namespace FaltingsEllipticFibreUniformization

variable (U : FaltingsEllipticFibreUniformization C σ hSmooth A)
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The pairing density of `ω` with itself is real: `w_k · |ω_k|²`. -/
theorem pairingDensity_self (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (k : P.frames) (z : ℂ) :
    complexFibreSupportedHolomorphicOneFormPairingDensity C σ hSmooth P ω ω k z =
      ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P k z *
        ‖ω.val k.val z‖ ^ 2 : ℝ) : ℂ) := by
  unfold complexFibreSupportedHolomorphicOneFormPairingDensity
  rw [mul_assoc, Complex.conj_mul']
  push_cast
  ring

/-- Chart-wise: `∫ w_k |dz_k|² = ∫_{D_0} P_k ∘ coord`. -/
theorem lintegral_pairingDensity_of_isDz
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) (hω : U.IsDz ω)
    (k : P.frames) :
    ∫⁻ x, ENNReal.ofReal (complexFibrePartitionChartWeight C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) P k x * ‖ω.val k.val x‖ ^ 2) =
      ∫⁻ u in faltingsEllipticFundDomain U.τ 0, ENNReal.ofReal (P.weight k (U.coord u)) := by
  classical
  set φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k.val
  have hD := faltingsEllipticFundDomain_measurableSet U.τ 0
  rw [U.chart_lintegral 0 k.val _ (fun x hx => by
    simp [complexFibrePartitionChartWeight, hx])]
  have hS : MeasurableSet (faltingsEllipticFundDomain U.τ 0 ∩ U.coord ⁻¹' φ.source) :=
    hD.inter (φ.open_source.preimage U.coord_continuous).measurableSet
  have hind : ∫⁻ u in faltingsEllipticFundDomain U.τ 0 ∩ U.coord ⁻¹' φ.source,
        ENNReal.ofReal (P.weight k (U.coord u)) =
      ∫⁻ u in faltingsEllipticFundDomain U.τ 0, ENNReal.ofReal (P.weight k (U.coord u)) := by
    rw [← lintegral_indicator hS, ← lintegral_indicator hD]
    congr 1
    funext u
    by_cases hu : u ∈ faltingsEllipticFundDomain U.τ 0
    · by_cases hs : U.coord u ∈ φ.source
      · simp [indicator, hu, hs]
      · have hw : P.weight k (U.coord u) = 0 := by
          by_contra hw
          exact hs (P.support k (subset_tsupport _ (Function.mem_support.mpr hw)))
        simp [indicator, hu, hs, hw]
    · simp [indicator, hu]
  rw [← hind]
  refine setLIntegral_congr_fun hS fun u hu => ?_
  have hsrc : U.coord u ∈ φ.source := hu.2
  have htg : φ (U.coord u) ∈ φ.target := φ.map_source hsrc
  rw [complexFibrePartitionChartWeight_apply C σ hSmooth _ P k htg, φ.left_inv hsrc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 := hω k.val u hsrc
  have h2 : ‖ω.val k.val (φ (U.coord u))‖ ^ 2 *
      ‖deriv (fun v => φ (U.coord v)) u‖ ^ 2 = 1 := by
    rw [← mul_pow, ← norm_mul, h1, norm_one, one_pow]
  calc ‖deriv (fun v => φ (U.coord v)) u‖ ^ 2 *
        (P.weight k (U.coord u) * ‖ω.val k.val (φ (U.coord u))‖ ^ 2)
      = P.weight k (U.coord u) * (‖ω.val k.val (φ (U.coord u))‖ ^ 2 *
          ‖deriv (fun v => φ (U.coord v)) u‖ ^ 2) := by ring
    _ = P.weight k (U.coord u) := by rw [h2, mul_one]

/-- **`⟨dz, dz⟩_{L²} = b`** (`b = Im τ`): the L² metric of the uniformization differential. -/
theorem pairing_self_of_isDz
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) (hω : U.IsDz ω) :
    complexFibreHolomorphicOneFormPairing C σ hSmooth P ω ω = (U.τ.im : ℂ) := by
  classical
  set f : P.frames → ℂ → ℝ := fun k x => complexFibrePartitionChartWeight C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) P k x * ‖ω.val k.val x‖ ^ 2 with hf
  have hfnn : ∀ k x, 0 ≤ f k x := fun k x => by
    have : 0 ≤ complexFibrePartitionChartWeight C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) P k x := by
      unfold complexFibrePartitionChartWeight
      split_ifs
      · exact P.nonneg k _
      · exact le_rfl
    exact mul_nonneg this (by positivity)
  have hint : ∀ k, Integrable (f k) := fun k =>
    (complexFibreSupportedHolomorphicOneFormPairingDensity_integrable C σ hSmooth P ω ω k).re.congr
      (Eventually.of_forall fun x => by
        simp only [pairingDensity_self, hf]
        exact RCLike.ofReal_re _)
  have hk : ∀ k, ∫ z, complexFibreSupportedHolomorphicOneFormPairingDensity C σ hSmooth P ω ω k z =
      (((∫⁻ u in faltingsEllipticFundDomain U.τ 0,
        ENNReal.ofReal (P.weight k (U.coord u))).toReal : ℝ) : ℂ) := by
    intro k
    simp_rw [pairingDensity_self]
    rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (hfnn k)) (hint k).aestronglyMeasurable,
      lintegral_pairingDensity_of_isDz U P ω hω k]
  have hmeas : ∀ k : P.frames, AEMeasurable (fun u => ENNReal.ofReal (P.weight k (U.coord u)))
      (volume.restrict (faltingsEllipticFundDomain U.τ 0)) := fun k =>
    ((complexFibrePartitionWeight_continuous C σ hSmooth _ P k).comp
      U.coord_continuous).measurable.ennreal_ofReal.aemeasurable
  have hsum : ∑ k : P.frames, ∫⁻ u in faltingsEllipticFundDomain U.τ 0,
      ENNReal.ofReal (P.weight k (U.coord u)) = volume (faltingsEllipticFundDomain U.τ 0) := by
    rw [← lintegral_finset_sum' _ fun k _ => hmeas k]
    have h1 : ∀ u, ∑ k : P.frames, ENNReal.ofReal (P.weight k (U.coord u)) = 1 := by
      intro u
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => P.nonneg k _, P.sum_one, ENNReal.ofReal_one]
    simp_rw [h1]
    rw [setLIntegral_const, one_mul]
  have hvol := faltingsEllipticFundDomain_volume U.im_pos 0
  have hne : volume (faltingsEllipticFundDomain U.τ 0) ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hvol
    exact U.im_pos.ne hvol
  have hfin : ∀ k ∈ (Finset.univ : Finset P.frames), ∫⁻ u in faltingsEllipticFundDomain U.τ 0,
      ENNReal.ofReal (P.weight k (U.coord u)) ≠ ⊤ := by
    intro k _ hk'
    apply hne
    rw [← hsum]
    exact (ENNReal.sum_eq_top).2 ⟨k, Finset.mem_univ _, hk'⟩
  unfold complexFibreHolomorphicOneFormPairing
  simp_rw [hk]
  rw [← Complex.ofReal_sum, ← ENNReal.toReal_sum hfin, hsum, hvol]

theorem pairing_self_re_of_isDz
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) (hω : U.IsDz ω) :
    (complexFibreHolomorphicOneFormPairing C σ hSmooth P ω ω).re = U.τ.im := by
  rw [U.pairing_self_of_isDz P ω hω, Complex.ofReal_re]

end FaltingsEllipticFibreUniformization

variable (U : FaltingsEllipticFibreUniformization C σ hSmooth A)
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- **`‖dz‖_{L²} = √b`** (`‖dz‖²_{L²} = b`, p. 419). -/
theorem faltingsEllipticL2Norm_of_isDz
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) (hω : U.IsDz ω) :
    faltingsEllipticL2Norm P ω = Real.sqrt U.τ.im := by
  rw [← Real.sqrt_sq (faltingsEllipticL2Norm_nonneg P ω), faltingsEllipticL2Norm_sq,
    U.pairing_self_re_of_isDz P ω hω]

/-- `dz/√b` is a unit vector of `Γ(X_σ, Ω¹)` for the L² metric. -/
theorem faltingsEllipticL2Norm_dz_div_sqrt
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) (hω : U.IsDz ω) :
    faltingsEllipticL2Norm P ((((Real.sqrt U.τ.im)⁻¹ : ℝ) : ℂ) • ω) = 1 := by
  have hb : 0 < Real.sqrt U.τ.im := Real.sqrt_pos.2 U.im_pos
  rw [faltingsEllipticL2Norm_smul, faltingsEllipticL2Norm_of_isDz U P ω hω,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hb), inv_mul_cancel₀ hb.ne']

/-- **E09 step (3)**: the section `a · e^{⊗12}` of `Γ(X_σ, Ω¹)^{⊗12}`, with `e = c · dz` and
`a c¹² = (2π)¹² Δ(τ)` (i.e. the section `(2π)¹² Δ(τ) dz^{⊗12}`), has L² norm
`|a| · ‖e‖¹² = (2π)¹² ‖Δ‖(τ)`. -/
theorem faltingsElliptic_discriminantSection_L2Norm
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) (hω : U.IsDz ω)
    (e : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) (a c : ℂ) (he : e = c • ω)
    (ha : a * c ^ 12 = (2 * π : ℂ) ^ 12 * faltingsEllipticDelta U.τ) :
    ‖a‖ * faltingsEllipticL2Norm P e ^ 12 = (2 * π) ^ 12 * faltingsEllipticDeltaNorm U.τ := by
  rw [he, faltingsEllipticL2Norm_smul, faltingsEllipticL2Norm_of_isDz U P ω hω,
    faltingsEllipticDeltaNorm_eq U.im_pos]
  have hb : Real.sqrt U.τ.im ^ 12 = U.τ.im ^ 6 := by
    rw [show (12 : ℕ) = 2 * 6 from rfl, pow_mul, Real.sq_sqrt U.im_pos.le]
  have hn := congrArg (‖·‖) ha
  simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos] at hn
  rw [mul_pow, hb]
  calc ‖a‖ * (‖c‖ ^ 12 * U.τ.im ^ 6) = (‖a‖ * ‖c‖ ^ 12) * U.τ.im ^ 6 := by ring
    _ = _ := by rw [hn]; ring

/-- The `dz` form of E09 step (3): `|(2π)¹² Δ(τ)| · ‖dz‖¹² = (2π)¹² ‖Δ‖(τ)`. -/
theorem faltingsElliptic_discriminantSection_L2Norm_dz
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) (hω : U.IsDz ω) :
    ‖(2 * π : ℂ) ^ 12 * faltingsEllipticDelta U.τ‖ * faltingsEllipticL2Norm P ω ^ 12 =
      (2 * π) ^ 12 * faltingsEllipticDeltaNorm U.τ := by
  have := faltingsElliptic_discriminantSection_L2Norm U P ω hω ω
    ((2 * π : ℂ) ^ 12 * faltingsEllipticDelta U.τ) 1 (one_smul ℂ ω).symm (by ring)
  exact this

theorem faltingsElliptic_discriminantNorm_pos :
    0 < (2 * π) ^ 12 * faltingsEllipticDeltaNorm U.τ := by
  rw [faltingsEllipticDeltaNorm_eq U.im_pos]
  have := faltingsEllipticDelta_ne_zero U.im_pos
  have := U.im_pos
  positivity

/-- **The archimedean `δ` of Theorem 7(b)** at `σ`: `-log ‖(2π)¹² Δ dz^{⊗12}‖_{L²} =
-log((2π)¹² ‖Δ‖(τ))`. -/
theorem faltingsElliptic_archimedeanDelta_eq
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) (hω : U.IsDz ω)
    (e : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) (a c : ℂ) (he : e = c • ω)
    (ha : a * c ^ 12 = (2 * π : ℂ) ^ 12 * faltingsEllipticDelta U.τ) :
    -(Real.log ‖a‖ + 12 * Real.log (faltingsEllipticL2Norm P e)) =
      -Real.log ((2 * π) ^ 12 * faltingsEllipticDeltaNorm U.τ) := by
  rw [← faltingsElliptic_discriminantSection_L2Norm U P ω hω e a c he ha]
  have h2π : (2 * π : ℂ) ^ 12 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num), mul_zero] at ha
    exact faltingsEllipticDelta_ne_zero U.im_pos
      ((mul_eq_zero.1 ha.symm).resolve_left h2π)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at ha
    exact faltingsEllipticDelta_ne_zero U.im_pos
      ((mul_eq_zero.1 ha.symm).resolve_left h2π)
  have hb : 0 < faltingsEllipticL2Norm P e := by
    rw [he, faltingsEllipticL2Norm_smul, faltingsEllipticL2Norm_of_isDz U P ω hω]
    exact mul_pos (norm_pos_iff.2 hc) (Real.sqrt_pos.2 U.im_pos)
  rw [Real.log_mul (norm_ne_zero_iff.2 ha0) (pow_ne_zero _ hb.ne'), Real.log_pow]
  push_cast
  ring

end ArithCoh.Faltings.Elliptic
