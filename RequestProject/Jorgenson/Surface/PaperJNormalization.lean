module

public import RequestProject.Jorgenson.Surface.PaperJTransfer
public import RequestProject.Jorgenson.ForwardJorgensonGenusZero
public import RequestProject.Jorgenson.ForwardJorgensonGenusOne
public import RequestProject.Jorgenson.ForwardSpinEllipticZetaDirichlet
public import RequestProject.Jorgenson.ForwardOriginalEllipticScalarZetaMellinCore
public import RequestProject.Jorgenson.ForwardOriginalSpinMellinRemainderAnalyticCore
public import RequestProject.Jorgenson.ForwardSpinCoverThreeTwistedEta
public import RequestProject.Jorgenson.ForwardOriginalRawScalarDeterminantEtaCore

/-!
# Normalization tests for `paperJ` (review M8; roadmap joint decision 4)

For **any** AtlasPort O-data and S-data whose positive spectra, multiplied by the paper factor 4,
are the explicit spectra the branch already evaluates, `paperJ` is the paper's value:

* **P¹** (`paperJ_P1_of_spectrum`): spectra n(n+1) (n ≥ 1, mult. 2n+1) and (k+1)² (k ≥ 0,
  mult. 2(k+1)) of the round metric µ_ah = 4|dz|²/(1+|z|²)² (`sphereZetaContinued`,
  `sphereSpinorZeta`, `ForwardJorgensonGenusZero`) give
  `paperJ = deligneA0Jorgenson 0 = jorgensonA0 ζ'(−1) = −24ζ'(−1) + 1 − 2log2 − 2log2π`
  (Definition 1.3 = Theorem 6.3), while `naiveJ = jorgensonA0 + 4 log 2`.
* **flat torus** (`paperJ_torus_of_spectrum`): τ = a + ib, flat metric |dz|² of area b, the three
  even spin structures `c` with Ω = (τ) and their characteristics, spectra of
  `originalEllipticScalarZeta` / `originalSpinZeta` give `paperJ = jorgensonGenusOneA a b hb c`,
  hence `paperJ = 0` (Theorem 8.2), while `naiveJ = 4 log 2`.

The volumes are **not** assumed: they follow from AtlasPort's Weyl pole (`transfer_vol`) and the
explicit residues `Res_{s=1} sphereZetaContinued = 1`, `Res_{s=1} originalEllipticScalarZeta =
b/(4π)`: vol = 4π resp. b. Neither is the genus-1 theta term: `thetaCharNormSq_genusOne`
identifies (Im τ)^{1/2}|θ[α,β](0,τ)|² with the branch's `jorgensonThetaNormSq (β + ατ) τ`.

The only hypotheses are the eigenspace identifications (`PositiveSpectrumMatch`).
-/

@[expose] public noncomputable section

open Complex Filter Topology Set
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ

open ArithCoh.Jorgenson.ForwardSphere ArithCoh.Jorgenson.Theta

theorem ofReal_cpow_neg_eq_exp {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-s) = cexp (-s * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]
  ring_nf

/-- If `exp w` is real then `log (exp w).re = Re w`, and `(exp w).re ≠ 0`. -/
theorem log_re_exp_of_im_eq_zero {w : ℂ} (h : (cexp w).im = 0) :
    Real.log (cexp w).re = w.re ∧ (cexp w).re ≠ 0 := by
  have hz : cexp w = ((cexp w).re : ℂ) := Complex.ext (by simp) (by simp [h])
  have hn : ‖cexp w‖ = |(cexp w).re| := by
    conv_lhs => rw [hz]
    exact Complex.norm_real _
  rw [Complex.norm_exp] at hn
  refine ⟨?_, ?_⟩
  · rw [← Real.log_abs, ← hn, Real.log_exp]
  · intro h0
    rw [h0, abs_zero] at hn
    exact (Real.exp_pos _).ne' hn

/-! ### P¹: the explicit spectra of the paper's operators -/

/-- Index set of the positive round-sphere scalar spectrum: mode l = n + 1, multiplicity 2l + 1. -/
abbrev SphereScalarIndex : Type := Σ n : ℕ, Fin (2 * n + 3)

/-- Δ_O for µ_ah: eigenvalue l(l+1) = (n+1)(n+2). -/
def sphereScalarEigenvalue (p : SphereScalarIndex) : ℝ := ((p.1 : ℝ) + 1) * ((p.1 : ℝ) + 2)

/-- Index set of the spectrum of Δ_S = 2∂̄*∂̄ on S = O(−1): eigenvalue (k+1)², mult. 2(k+1). -/
abbrev SphereSpinorIndex : Type := Σ k : ℕ, Fin (2 * (k + 1))

def sphereSpinorEigenvalue (p : SphereSpinorIndex) : ℝ := ((p.1 : ℝ) + 1) ^ 2

theorem sphereScalar_tsum {s : ℂ} (hs : 1 < s.re)
    (hsum : Summable fun p : SphereScalarIndex => (sphereScalarEigenvalue p : ℂ) ^ (-s)) :
    ∑' p : SphereScalarIndex, (sphereScalarEigenvalue p : ℂ) ^ (-s) = sphereZetaContinued s := by
  have h := hsum.hasSum.sigma (fun n => hasSum_fintype _)
  refine h.unique ?_
  convert sphere_hasSum_modes_continued s hs using 1
  funext n
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sphereScalarEigenvalue]
  rw [ofReal_cpow_neg_eq_exp (by positivity), Real.log_mul (by positivity) (by positivity),
    sphereModeTerm, sphereLogLower, sphereLogUpper]
  push_cast
  ring_nf

theorem sphereSpinor_tsum {s : ℂ} (hs : 1 < s.re)
    (hsum : Summable fun p : SphereSpinorIndex => (sphereSpinorEigenvalue p : ℂ) ^ (-s)) :
    ∑' p : SphereSpinorIndex, (sphereSpinorEigenvalue p : ℂ) ^ (-s) = sphereSpinorZeta s := by
  have h := hsum.hasSum.sigma (fun n => hasSum_fintype _)
  refine h.unique ?_
  convert sphereSpinor_hasSum s hs using 1
  funext k
  rw [sphereSpinorModeTerm_multiplicity]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sphereSpinorEigenvalue, sphereDiracSqEigenvalue]
  rw [ofReal_cpow_neg_eq_exp (by positivity)]
  push_cast
  ring

theorem sphereZetaContinued_differentiableOn_punctured :
    DifferentiableOn ℂ sphereZetaContinued (puncturedHalfPlane (1 / 2)) :=
  sphereZetaContinued_differentiableOn.mono fun s hs =>
    ⟨by have := hs.1; simp only [mem_setOf_eq] at this; linarith,
      fun h => hs.2 (mem_singleton_iff.mpr h)⟩

theorem sphereSpinorZeta_differentiableOn_punctured :
    DifferentiableOn ℂ sphereSpinorZeta (puncturedHalfPlane 1) := by
  have h := (sphereDiracZetaContinued_differentiableOn.mono fun s (hs : s ∈ puncturedHalfPlane 1) =>
    (fun h => hs.2 (mem_singleton_iff.mpr h) : s ≠ 1)).div_const 2
  exact h

/-- `Res_{s=1} ζ_{S²} = 1` (Weyl: area 4π, `vol/(4π) = 1`). -/
theorem sphereZetaContinued_residue_one :
    Tendsto (fun s => (s - 1) * sphereZetaContinued s) (𝓝[≠] 1) (𝓝 1) := by
  set G : ℂ → ℂ := fun s => -1 / 2 - sphereClearedPole s + s ^ 2 / 4 + sphereRemainder s with hGdef
  have hR : ContinuousAt sphereRemainder 1 :=
    (sphereRemainder_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (-1 / 2 : ℝ) < (1 : ℂ).re by norm_num))).continuousAt
  have hG : ContinuousAt G 1 :=
    (((continuousAt_const.sub (sphereClearedPole_differentiable 1).continuousAt).add
      ((continuousAt_id.pow 2).div_const 4)).add hR)
  have hmap : Tendsto (fun s : ℂ => 2 * s - 1) (𝓝[≠] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h : Tendsto (fun s : ℂ => 2 * s - 1) (𝓝 1) (𝓝 (2 * 1 - 1)) :=
        ((continuous_const.mul continuous_id).sub continuous_const).tendsto 1
      norm_num at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro h
      apply hs
      have h' : 2 * s - 1 = 1 := h
      rw [mem_singleton_iff]
      linear_combination h' / 2
  have h1 := riemannZeta_residue_one.comp hmap
  have h2 : Tendsto (fun s : ℂ => (s - 1) * G s) (𝓝[≠] 1) (𝓝 0) := by
    have hs1 : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 0) := by
      have := ((continuous_id.sub (continuous_const (y := (1 : ℂ)))).tendsto (1 : ℂ))
      simpa using this
    have h := hs1.mul hG.tendsto
    rw [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun s => ?_
  simp only [Function.comp_apply, hGdef, sphereZetaContinued]
  ring

/-! ### P¹: the transferred quantities -/

section P1

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem p1_scalar_of_spectrum (h : PositiveSpectrumMatch 𝔛 P A H sphereScalarEigenvalue 4) :
    paperLogDet 𝔛 P A H = logDetO 0 ∧ Lemma62Surface.vol 𝔛 P A = volP1 0 ∧
      Lemma62Surface.zetaZero 𝔛 P A H = -2 / 3 := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hm : ∀ s : ℂ, 1 < s.re → scaledSpectralZeta 𝔛 P A H 4 s = sphereZetaContinued s :=
    fun s hs => (scaledSpectralZeta_eq_of_match 𝔛 P A H h4 h hs).trans
      (sphereScalar_tsum hs (summable_of_match 𝔛 P A H h4 h hs))
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have hd := sphereZetaContinued_differentiableOn_punctured
  refine ⟨?_, ?_, ?_⟩
  · have hl := transfer_logDet 𝔛 P A H h4 hε hd hm
    rw [paperLogDet, show paperFactor = 4 from rfl, hl,
      sphereZetaContinued_hasDerivAt_zero.deriv, logDetO_eq, zetaPrimeNegOne]
    simp [Complex.sub_re, Complex.mul_re]
  · have hv := transfer_vol 𝔛 P A H h4 hε hd hm sphereZetaContinued_residue_one
    rw [volP1, Real.exp_zero, mul_one]
    have hv' : (Lemma62Surface.vol 𝔛 P A : ℂ) = ((4 * π : ℝ) : ℂ) := by
      rw [hv]; push_cast; ring
    exact_mod_cast hv'
  · have hz := transfer_zetaZero 𝔛 P A H h4 hε hd hm
    rw [sphereZetaContinued_zero] at hz
    exact_mod_cast hz

theorem p1_spin_of_spectrum (h : PositiveSpectrumMatch 𝔛 P A H sphereSpinorEigenvalue 4) :
    paperLogDet 𝔛 P A H = logDetS 0 ∧ Lemma62Surface.zetaZero 𝔛 P A H = -1 / 6 := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hm : ∀ s : ℂ, 1 < s.re → scaledSpectralZeta 𝔛 P A H 4 s = sphereSpinorZeta s :=
    fun s hs => (scaledSpectralZeta_eq_of_match 𝔛 P A H h4 h hs).trans
      (sphereSpinor_tsum hs (summable_of_match 𝔛 P A H h4 h hs))
  have hε : (0 : ℝ) < 1 := by norm_num
  have hd := sphereSpinorZeta_differentiableOn_punctured
  refine ⟨?_, ?_⟩
  · have hl := transfer_logDet 𝔛 P A H h4 hε hd hm
    rw [paperLogDet, show paperFactor = 4 from rfl, hl,
      sphereSpinorZeta_hasDerivAt_zero.deriv, logDetS_eq, zetaPrimeNegOne]
    simp [Complex.mul_re]
  · have hz := transfer_zetaZero 𝔛 P A H h4 hε hd hm
    rw [sphereSpinorZeta_zero] at hz
    exact_mod_cast hz

end P1

section P1J

variable {𝔐O 𝔐S : Type} [TopologicalSpace 𝔐O] [CompactSpace 𝔐O] [T2Space 𝔐O]
  [TopologicalSpace 𝔐S] [CompactSpace 𝔐S] [T2Space 𝔐S]
  (𝔛O : LineAtlas 𝔐O) (PO : ComplexFibreFiniteFramePartition 𝔛O)
  (AO : ComplexFibreSmoothAreaDensity 𝔛O) (HO : ComplexFibreSmoothLineCoefficientMetric 𝔛O)
  (𝔛S : LineAtlas 𝔐S) (PS : ComplexFibreFiniteFramePartition 𝔛S)
  (AS : ComplexFibreSmoothAreaDensity 𝔛S) (HS : ComplexFibreSmoothLineCoefficientMetric 𝔛S)

open ArithCoh.Archimedean.Wentworth in
/-- **Normalization test (a), abstract form.** If the paper operators `4•Δ` on the O-data and the
S-data have the round-P¹ spectra, then `paperJ` is Definition 1.3 / Theorem 6.3 exactly, and the
naive AtlasPort expression is off by `4 log 2`. -/
theorem paperJ_P1_of_spectrum
    (hO : PositiveSpectrumMatch 𝔛O PO AO HO sphereScalarEigenvalue 4)
    (hS : PositiveSpectrumMatch 𝔛S PS AS HS sphereSpinorEigenvalue 4)
    (Ω : Matrix (Fin 0) (Fin 0) ℂ) (α β : Fin 0 → ℝ) :
    paperJ 𝔛O PO AO HO 𝔛S PS AS HS Ω α β = deligneA0Jorgenson 0 ∧
    paperJ 𝔛O PO AO HO 𝔛S PS AS HS Ω α β = jorgensonA0 zetaPrimeNegOne ∧
    naiveJ 𝔛O PO AO HO 𝔛S PS AS HS Ω α β = jorgensonA0 zetaPrimeNegOne + 4 * Real.log 2 := by
  obtain ⟨hOd, hOv, hOz⟩ := p1_scalar_of_spectrum 𝔛O PO AO HO hO
  obtain ⟨hSd, hSz⟩ := p1_spin_of_spectrum 𝔛S PS AS HS hS
  have hJ : paperJ 𝔛O PO AO HO 𝔛S PS AS HS Ω α β = deligneA0Jorgenson 0 := by
    rw [paperJ, paperStructureConst, hOd, hSd, hOv, thetaCharNormSq_genus_zero, Real.log_one,
      sub_zero, deligneA0Jorgenson, structureConstP1]
  have hA := ((theorem_6_3 0).2.2)
  refine ⟨hJ, hJ.trans hA, ?_⟩
  have hn := paperJ_eq_naiveJ_sub_four_log_two 𝔛O PO AO HO 𝔛S PS AS HS Ω α β 0
    (by rw [hSz]; norm_num) (by rw [hOz]; norm_num)
  rw [← hA, ← hJ, hn]
  ring

end P1J

/-! ### Flat torus: the explicit heat zetas -/

/-- Shape of the branch's flat-torus heat zetas: `(s (R(s) + K/(s−1)) − m)/Γ(s+1)`. -/
def heatZetaShape (R : ℂ → ℂ) (K m : ℂ) (s : ℂ) : ℂ :=
  (s * (R s + K / (s - 1)) - m) / Complex.Gamma (s + 1)

theorem gamma_add_one_ne_zero {s : ℂ} (hs : -1 < s.re) : Complex.Gamma (s + 1) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)

theorem gamma_add_one_differentiableAt {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s + 1)) s := by
  have h : DifferentiableAt ℂ Complex.Gamma (s + 1) :=
    Complex.differentiableAt_Gamma _ fun m hm => by
      have h' := congrArg Complex.re hm
      simp at h'
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  exact h.comp s (differentiableAt_id.add_const 1)

theorem heatZetaShape_differentiableOn {R : ℂ → ℂ}
    (hR : ∀ s : ℂ, -1 < s.re → DifferentiableAt ℂ R s) (K m : ℂ) :
    DifferentiableOn ℂ (heatZetaShape R K m) (puncturedHalfPlane 1) := by
  intro s hs
  have h1 : -1 < s.re := by simpa using hs.1
  have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h => hs.2 (mem_singleton_iff.mpr h)
  apply DifferentiableAt.differentiableWithinAt
  exact ((differentiableAt_id.mul ((hR s h1).add ((differentiableAt_const K).div
    (differentiableAt_id.sub_const 1) h2))).sub_const m).div
    (gamma_add_one_differentiableAt h1) (gamma_add_one_ne_zero h1)

/-- `Res_{s=1} heatZetaShape R K m = K`. -/
theorem heatZetaShape_residue_one {R : ℂ → ℂ} (hR : ContinuousAt R 1) (K m : ℂ) :
    Tendsto (fun s => (s - 1) * heatZetaShape R K m s) (𝓝[≠] 1) (𝓝 K) := by
  set F : ℂ → ℂ := fun s =>
    (s * (s - 1) * R s + s * K - (s - 1) * m) / Complex.Gamma (s + 1) with hFdef
  have hΓ1 : Complex.Gamma ((1 : ℂ) + 1) = 1 := by
    simpa using Complex.Gamma_nat_eq_factorial 1
  have h1 : (-1 : ℝ) < (1 : ℂ).re := by norm_num
  have hF : ContinuousAt F 1 := by
    refine ContinuousAt.div ?_ (gamma_add_one_differentiableAt h1).continuousAt
      (gamma_add_one_ne_zero h1)
    exact (((continuousAt_id.mul (continuousAt_id.sub continuousAt_const)).mul hR).add
      (continuousAt_id.mul continuousAt_const)).sub
      ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)
  have hF1 : F 1 = K := by simp [hFdef, hΓ1]
  have h : Tendsto F (𝓝[≠] 1) (𝓝 (F 1)) := hF.tendsto.mono_left nhdsWithin_le_nhds
  rw [hF1] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  simp only [hFdef, heatZetaShape]
  field_simp

open ArithCoh.Jorgenson.ForwardFlatTorus ArithCoh.Jorgenson.ForwardElliptic

theorem originalEllipticScalarZeta_eq_shape (a b : ℝ) (hb : 0 < b) :
    originalEllipticScalarZeta a b hb =
      heatZetaShape (originalSpinMellinRemainder a b hb false false)
        (((b / (4 * Real.pi) : ℝ)) : ℂ) 1 := rfl

theorem originalSpinZeta_eq_shape (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
    (ht : ε = true ∨ δ = true) :
    originalSpinZeta a b hb ε δ ht =
      heatZetaShape (originalSpinMellinRemainder a b hb ε δ)
        (((b / (4 * Real.pi) : ℝ)) : ℂ) 0 := by
  funext s
  simp [heatZetaShape, originalSpinZeta]

theorem originalSpinMellinRemainder_differentiableAt' (a b : ℝ) (hb : 0 < b) (ε δ : Bool) :
    ∀ s : ℂ, -1 < s.re → DifferentiableAt ℂ (originalSpinMellinRemainder a b hb ε δ) s :=
  fun _ hs => originalSpinMellinRemainder_differentiableAt a b hb ε δ hs

/-- The flat-torus scalar zeta has `Res_{s=1} = b/(4π)` (Weyl: area b). -/
theorem originalEllipticScalarZeta_residue_one (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun s => (s - 1) * originalEllipticScalarZeta a b hb s) (𝓝[≠] 1)
      (𝓝 (((b / (4 * Real.pi) : ℝ)) : ℂ)) := by
  rw [originalEllipticScalarZeta_eq_shape]
  exact heatZetaShape_residue_one
    (originalSpinMellinRemainder_differentiableAt a b hb false false
      (by norm_num)).continuousAt _ _

/-- The flat-torus spectra of the paper's operators (`flatTorusEigenvalue`: the Laplacian
`−(∂ₓ² + ∂ᵧ²)` of ℂ/(ℤ+τℤ), τ = a + ib) on the line with character `(ε, δ)`; positive part. -/
def torusEigenvalue (a b : ℝ) (ε δ : Bool)
    (k : ArithCoh.Jorgenson.ForwardHeatZeta.PositiveIndex (spinHalfIndexEigenvalue a b ε δ)) : ℝ :=
  spinHalfIndexEigenvalue a b ε δ k.val

/-- The characteristic `[α, β]` of the even spin structure `c` (θ[α,β](0,τ) = θ(β + ατ) up to
the exponential factor): diagonal ↦ [0,0], x ↦ [0,½], y ↦ [½,0]. -/
def genusOneSpinCharacteristic : SpinDoubleCoverKind → ℝ × ℝ
  | .x => (0, 1 / 2)
  | .y => (1 / 2, 0)
  | .diagonal => (0, 0)

theorem genusOneSpinPoint_eq_characteristic (τ : ℂ) (c : SpinDoubleCoverKind) :
    genusOneSpinPoint τ c =
      ((genusOneSpinCharacteristic c).2 : ℂ) + ((genusOneSpinCharacteristic c).1 : ℂ) * τ := by
  cases c
  · simp [genusOneSpinPoint, genusOneSpinCharacteristic]
  · simp [genusOneSpinPoint, genusOneSpinCharacteristic]
    ring
  · simp [genusOneSpinPoint, genusOneSpinCharacteristic]

/-- Genus one: `(Im τ)^{1/2} |θ[α,β](0,τ)|² = jorgensonThetaNormSq (β + ατ) τ`. -/
theorem thetaCharNormSq_genusOne (τ : ℂ) (hτ : 0 < τ.im) (α β : ℝ) :
    thetaCharNormSq !![τ] (fun _ => α) (fun _ => β) =
      jorgensonThetaNormSq ((β : ℂ) + (α : ℂ) * τ) τ := by
  have hθ : riemannThetaChar !![τ] (fun _ => α) (fun _ => β) =
      cexp (π * I * α ^ 2 * τ + 2 * π * I * α * β) * jacobiTheta₂ ((β : ℂ) + (α : ℂ) * τ) τ := by
    rw [riemannThetaChar, jacobiTheta₂, ← tsum_mul_left,
      ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
    congr 1
    funext n
    simp only [thetaCharTerm, jacobiTheta₂_term, Fin.sum_univ_one, Equiv.funUnique_symm_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      uniqueElim_const, ← Complex.exp_add]
    congr 1
    ring
  have hdet : (imMat !![τ]).det = τ.im := by
    rw [Matrix.det_fin_one]
    simp [imMat]
  have hn : ‖cexp (π * I * α ^ 2 * τ + 2 * π * I * α * β)‖ ^ 2 =
      Real.exp (-2 * π * (((β : ℂ) + (α : ℂ) * τ).im) ^ 2 / τ.im) := by
    have e : (π * I * α ^ 2 * τ + 2 * π * I * α * β : ℂ) =
        I * (((π * α ^ 2 : ℝ) : ℂ) * τ + ((2 * π * α * β : ℝ) : ℂ)) := by
      push_cast; ring
    have hre : (π * I * α ^ 2 * τ + 2 * π * I * α * β : ℂ).re = -(π * α ^ 2 * τ.im) := by
      rw [e, Complex.I_mul_re]
      simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    have him : ((β : ℂ) + (α : ℂ) * τ).im = α * τ.im := by simp [Complex.mul_im]
    rw [Complex.norm_exp, ← Real.exp_nat_mul, hre, him]
    congr 1
    field_simp
    push_cast
    ring
  rw [thetaCharNormSq, hθ, hdet, jorgensonThetaNormSq, fayThetaNormSq, norm_mul, mul_pow, hn]

/-- The scalar torus determinant is real: `log (det).re = −Re ζ'(0)`. -/
theorem log_originalEllipticScalarDeterminant_re (a b : ℝ) (hb : 0 < b) :
    Real.log (originalEllipticScalarDeterminant a b hb).re =
      -(deriv (originalEllipticScalarZeta a b hb) 0).re ∧
    (originalEllipticScalarDeterminant a b hb).re ≠ 0 := by
  have him : (cexp (-deriv (originalEllipticScalarZeta a b hb) 0)).im = 0 := by
    have h := originalEllipticScalarDeterminant_eq_eta a b hb
    rw [originalEllipticScalarDeterminant] at h
    rw [h, Complex.ofReal_im]
  have h := log_re_exp_of_im_eq_zero him
  rw [Complex.neg_re] at h
  exact h

theorem genusOneSpinDeterminant_im (a b : ℝ) (hb : 0 < b) (c : SpinDoubleCoverKind) :
    (genusOneSpinDeterminant a b hb c).im = 0 := by
  obtain ⟨hx, hy, hd⟩ := originalThreeSpinFourierDeterminants_eq_eta a b hb
  cases c with
  | x => unfold genusOneSpinDeterminant; rw [hx, Complex.ofReal_im]
  | y => unfold genusOneSpinDeterminant; rw [hy, Complex.ofReal_im]
  | diagonal => unfold genusOneSpinDeterminant; rw [hd, Complex.ofReal_im]

theorem log_genusOneSpinDeterminant_re (a b : ℝ) (hb : 0 < b) (c : SpinDoubleCoverKind) :
    Real.log (genusOneSpinDeterminant a b hb c).re =
      -(deriv (originalSpinZeta a b hb (spinCoverEpsilon c) (spinCoverDelta c)
        (spinCoverCharacter_nontrivial c)) 0).re := by
  have him := genusOneSpinDeterminant_im a b hb c
  unfold genusOneSpinDeterminant originalSpinZetaDeterminant at him ⊢
  rw [(log_re_exp_of_im_eq_zero him).1, Complex.neg_re]

/-! ### Flat torus: the transferred quantities and the test -/

section Torus

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem torus_scalar_of_spectrum (a b : ℝ) (hb : 0 < b)
    (h : PositiveSpectrumMatch 𝔛 P A H (torusEigenvalue a b false false) 4) :
    paperStructureConst 𝔛 P A H = structureConstFlat a b hb ∧
      Lemma62Surface.vol 𝔛 P A = b ∧
      (Lemma62Surface.zetaZero 𝔛 P A H : ℂ) = originalEllipticScalarZeta a b hb 0 := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hm : ∀ s : ℂ, 1 < s.re →
      scaledSpectralZeta 𝔛 P A H 4 s = originalEllipticScalarZeta a b hb s :=
    fun s hs => (scaledSpectralZeta_eq_of_match 𝔛 P A H h4 h hs).trans
      (originalEllipticScalarZeta_eq_positiveDirichlet a b hb hs).symm
  have hε : (0 : ℝ) < 1 := by norm_num
  have hd : DifferentiableOn ℂ (originalEllipticScalarZeta a b hb) (puncturedHalfPlane 1) := by
    rw [originalEllipticScalarZeta_eq_shape]
    exact heatZetaShape_differentiableOn (originalSpinMellinRemainder_differentiableAt' a b hb _ _)
      _ _
  have hv : Lemma62Surface.vol 𝔛 P A = b := by
    have hv := transfer_vol 𝔛 P A H h4 hε hd hm (originalEllipticScalarZeta_residue_one a b hb)
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hv' : (Lemma62Surface.vol 𝔛 P A : ℂ) = (b : ℂ) := by
      rw [hv]; push_cast; field_simp
    exact_mod_cast hv'
  refine ⟨?_, hv, transfer_zetaZero 𝔛 P A H h4 hε hd hm⟩
  obtain ⟨hl, hne⟩ := log_originalEllipticScalarDeterminant_re a b hb
  rw [paperStructureConst, paperLogDet, show paperFactor = 4 from rfl,
    transfer_logDet 𝔛 P A H h4 hε hd hm, hv, structureConstFlat,
    Real.log_div hne hb.ne', hl]

theorem torus_spin_of_spectrum (a b : ℝ) (hb : 0 < b) (c : SpinDoubleCoverKind)
    (h : PositiveSpectrumMatch 𝔛 P A H
      (torusEigenvalue a b (spinCoverEpsilon c) (spinCoverDelta c)) 4) :
    paperLogDet 𝔛 P A H = Real.log (genusOneSpinDeterminant a b hb c).re ∧
      (Lemma62Surface.zetaZero 𝔛 P A H : ℂ) =
        originalSpinZeta a b hb (spinCoverEpsilon c) (spinCoverDelta c)
          (spinCoverCharacter_nontrivial c) 0 := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hm : ∀ s : ℂ, 1 < s.re → scaledSpectralZeta 𝔛 P A H 4 s =
      originalSpinZeta a b hb (spinCoverEpsilon c) (spinCoverDelta c)
        (spinCoverCharacter_nontrivial c) s :=
    fun s hs => (scaledSpectralZeta_eq_of_match 𝔛 P A H h4 h hs).trans
      (originalSpinZeta_eq_positiveDirichlet a b hb _ _ _ hs).symm
  have hε : (0 : ℝ) < 1 := by norm_num
  have hd : DifferentiableOn ℂ (originalSpinZeta a b hb (spinCoverEpsilon c) (spinCoverDelta c)
      (spinCoverCharacter_nontrivial c)) (puncturedHalfPlane 1) := by
    rw [originalSpinZeta_eq_shape]
    exact heatZetaShape_differentiableOn (originalSpinMellinRemainder_differentiableAt' a b hb _ _)
      _ _
  refine ⟨?_, transfer_zetaZero 𝔛 P A H h4 hε hd hm⟩
  rw [paperLogDet, show paperFactor = 4 from rfl, transfer_logDet 𝔛 P A H h4 hε hd hm,
    log_genusOneSpinDeterminant_re]

end Torus

section TorusJ

variable {𝔐O 𝔐S : Type} [TopologicalSpace 𝔐O] [CompactSpace 𝔐O] [T2Space 𝔐O]
  [TopologicalSpace 𝔐S] [CompactSpace 𝔐S] [T2Space 𝔐S]
  (𝔛O : LineAtlas 𝔐O) (PO : ComplexFibreFiniteFramePartition 𝔛O)
  (AO : ComplexFibreSmoothAreaDensity 𝔛O) (HO : ComplexFibreSmoothLineCoefficientMetric 𝔛O)
  (𝔛S : LineAtlas 𝔐S) (PS : ComplexFibreFiniteFramePartition 𝔛S)
  (AS : ComplexFibreSmoothAreaDensity 𝔛S) (HS : ComplexFibreSmoothLineCoefficientMetric 𝔛S)

/-- The genus-1 J of an even spin structure `c`, with Ω = (τ) and the characteristic of `c`. -/
def torusPaperJ (a b : ℝ) (c : SpinDoubleCoverKind) : ℝ :=
  paperJ 𝔛O PO AO HO 𝔛S PS AS HS !![originalEllipticTau a b]
    (fun _ => (genusOneSpinCharacteristic c).1) (fun _ => (genusOneSpinCharacteristic c).2)

/-- **Normalization test (b), abstract form.** If `4•Δ` on the O-data and S-data have the flat
spectra of ℂ/(ℤ+τℤ) (trivial character, resp. the even spin character `c`), then `paperJ` is the
branch's `jorgensonGenusOneA` (Theorem 1.2 / 7.2 in genus one) and hence `0` (Theorem 8.2); the
naive AtlasPort expression would be `4 log 2`. -/
theorem paperJ_torus_of_spectrum (a b : ℝ) (hb : 0 < b) (c : SpinDoubleCoverKind)
    (hO : PositiveSpectrumMatch 𝔛O PO AO HO (torusEigenvalue a b false false) 4)
    (hS : PositiveSpectrumMatch 𝔛S PS AS HS
      (torusEigenvalue a b (spinCoverEpsilon c) (spinCoverDelta c)) 4) :
    torusPaperJ 𝔛O PO AO HO 𝔛S PS AS HS a b c = jorgensonGenusOneA a b hb c ∧
    torusPaperJ 𝔛O PO AO HO 𝔛S PS AS HS a b c = 0 ∧
    naiveJ 𝔛O PO AO HO 𝔛S PS AS HS !![originalEllipticTau a b]
      (fun _ => (genusOneSpinCharacteristic c).1) (fun _ => (genusOneSpinCharacteristic c).2) =
        4 * Real.log 2 := by
  obtain ⟨hOc, -, hOz⟩ := torus_scalar_of_spectrum 𝔛O PO AO HO a b hb hO
  obtain ⟨hSd, hSz⟩ := torus_spin_of_spectrum 𝔛S PS AS HS a b hb c hS
  have hτ : 0 < (originalEllipticTau a b).im := by rw [originalEllipticTau_im]; exact hb
  have hJ : torusPaperJ 𝔛O PO AO HO 𝔛S PS AS HS a b c = jorgensonGenusOneA a b hb c := by
    rw [torusPaperJ, paperJ, hOc, hSd, thetaCharNormSq_genusOne _ hτ,
      ← genusOneSpinPoint_eq_characteristic, jorgensonGenusOneA]
  have h0 : torusPaperJ 𝔛O PO AO HO 𝔛S PS AS HS a b c = 0 := hJ.trans (theorem_8_2 a b hb c)
  refine ⟨hJ, h0, ?_⟩
  have hSz' : Lemma62Surface.zetaZero 𝔛S PS AS HS = 0 := by
    have := originalSpinZeta_zero a b hb (spinCoverEpsilon c) (spinCoverDelta c)
      (spinCoverCharacter_nontrivial c)
    rw [this] at hSz
    exact_mod_cast hSz
  have hOz' : Lemma62Surface.zetaZero 𝔛O PO AO HO = -1 := by
    rw [ArithCoh.Jorgenson.ForwardElliptic.originalEllipticScalarZeta_zero a b hb] at hOz
    exact_mod_cast hOz
  have hn := paperJ_eq_naiveJ_sub_four_log_two 𝔛O PO AO HO 𝔛S PS AS HS !![originalEllipticTau a b]
    (fun _ => (genusOneSpinCharacteristic c).1) (fun _ => (genusOneSpinCharacteristic c).2) 1
    (by rw [hSz']; norm_num) (by rw [hOz']; norm_num)
  rw [torusPaperJ] at h0
  linarith

end TorusJ

end ArithCoh.Archimedean.AtlasPort.PaperJ
