module

public import RequestProject.Jorgenson.Surface.PaperJP1
public import RequestProject.Jorgenson.ForwardFlatTorusMetricCoordinates

/-!
# The flat torus as a finite holomorphic atlas; normalization test (b)

`Torus := UnitAddCircle × UnitAddCircle` with the complex coordinate
`z = x + τ y` (`flatPeriodCoordinateEquiv a b`, τ = a + ib, b > 0), so `Torus ≅ ℂ/(ℤ + τℤ)`.

* `circleChart c` lifts ℝ/ℤ \ {c} to `(c, c+1)`; `circle_local_translation`: two lifts differ by a
  locally constant integer.
* `torusAtlas a b hb : FiniteHolAtlas Torus` (index `Bool × Bool`, offsets 0 and ½ in each
  factor); every transition is locally `z ↦ z + (m + nτ)` (`torusTransition_locally`).
* `torusFlatMetric`: the flat metric `|dz|²` (weight 1; area b).
* `torusSpin a b hb ε δ : SpinAtlas`: the flat spin line of the character
  `(m, n) ↦ (−1)^{εm + δn}` of the period lattice (`change = exp(πi(ε Δx + δ Δy))`), the three
  even spin structures being `(ε, δ) = (spinCoverEpsilon c, spinCoverDelta c)`; its metric
  `ρ^{1/2}` is 1.

**Normalization test (b)** (`flatTorusPaperJ_eq`): under the eigenspace identifications
`TorusScalarSpectrumIdentification` / `TorusSpinSpectrumIdentification` (4·∂̄*∂̄ has the flat
spectra `flatTorusEigenvalue` with the half-integer shifts of the character), J of the flat torus
with Ω = (τ) and the characteristic of `c` equals `jorgensonGenusOneA a b hb c`, hence 0
(Theorem 8.2); the naive AtlasPort expression is `4 log 2`.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold Real
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Theta
open ArithCoh.Jorgenson.ForwardFlatTorus ArithCoh.Jorgenson.ForwardElliptic

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ.Torus

/-! ### Integer-valued continuous functions are locally constant -/

theorem eventually_eq_of_intValued {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (hint : ∀ᶠ y in 𝓝 x, ∃ m : ℤ, f y = m) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨m0, hm0⟩ := hint.self_of_nhds
  have hball : ∀ᶠ y in 𝓝 x, dist (f y) (f x) < 1 :=
    hf.eventually (Metric.ball_mem_nhds (f x) one_pos)
  filter_upwards [hint, hball] with y ⟨m, hm⟩ hy
  rw [hm, hm0, Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hy
  have h1 : |m - m0| < 1 := by exact_mod_cast hy
  have : m = m0 := by rw [abs_lt] at h1; omega
  rw [hm, hm0, this]

/-! ### Circle charts -/

/-- Lift of `ℝ/ℤ \ {c}` to `(c, c+1)`. -/
def circleChart (c : ℝ) : OpenPartialHomeomorph UnitAddCircle ℝ :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) c).symm

theorem circleChart_source (c : ℝ) : (circleChart c).source = {(c : UnitAddCircle)}ᶜ := rfl

theorem circleChart_symm_apply (c x : ℝ) : (circleChart c).symm x = (x : UnitAddCircle) := rfl

theorem coe_circleChart {c : ℝ} {p : UnitAddCircle} (hp : p ∈ (circleChart c).source) :
    ((circleChart c p : ℝ) : UnitAddCircle) = p :=
  (circleChart c).left_inv hp

/-- Two lifts of the same point differ by an integer. -/
theorem exists_int_of_coe_eq {u v : ℝ} (h : (u : UnitAddCircle) = (v : UnitAddCircle)) :
    ∃ m : ℤ, v - u = m := by
  have h' := QuotientAddGroup.eq.mp h
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h'
  exact ⟨m, by rw [zsmul_eq_mul, mul_one] at hm; linarith⟩

theorem circleChart_sub_int {c c' : ℝ} {p : UnitAddCircle} (hp : p ∈ (circleChart c).source)
    (hp' : p ∈ (circleChart c').source) : ∃ m : ℤ, circleChart c' p - circleChart c p = m :=
  exists_int_of_coe_eq ((coe_circleChart hp).trans (coe_circleChart hp').symm)

/-- The circle transition `x ↦ lift_{c}(x mod 1)` is locally `x ↦ x + m`, m ∈ ℤ. -/
theorem circle_local_translation (c : ℝ) {x : ℝ} (hx : (x : UnitAddCircle) ≠ (c : UnitAddCircle)) :
    ∃ m : ℤ, ∀ᶠ y : ℝ in 𝓝 x, circleChart c ((y : ℝ) : UnitAddCircle) = y + (m : ℝ) := by
  have hopen : IsOpen {y : ℝ | (y : UnitAddCircle) ≠ (c : UnitAddCircle)} :=
    isOpen_ne_fun (AddCircle.continuous_mk' (1 : ℝ)) continuous_const
  have hcont : ContinuousAt (fun y : ℝ => circleChart c ((y : ℝ) : UnitAddCircle) - y) x :=
    ((circleChart c).continuousAt (by rw [circleChart_source]; exact hx)).comp
      (AddCircle.continuous_mk' (1 : ℝ)).continuousAt |>.sub continuousAt_id
  have hint : ∀ᶠ y : ℝ in 𝓝 x, ∃ m : ℤ, circleChart c ((y : ℝ) : UnitAddCircle) - y = m := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    obtain ⟨m, hm⟩ := exists_int_of_coe_eq
      (coe_circleChart (c := c) (p := (y : UnitAddCircle)) (by rw [circleChart_source]; exact hy)).symm
    exact ⟨m, hm⟩
  obtain ⟨m, hm⟩ := hint.self_of_nhds
  refine ⟨m, ?_⟩
  filter_upwards [eventually_eq_of_intValued hcont hint] with y hy
  rw [hm] at hy
  linarith

theorem coe_zero_ne_coe_half : ((0 : ℝ) : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
  intro h
  obtain ⟨m, hm⟩ := exists_int_of_coe_eq h
  have h2 : (2 : ℝ) * m = 1 := by linarith
  have h3 : (2 : ℤ) * m = 1 := by exact_mod_cast h2
  omega

/-- The two offsets. -/
def offset : Bool → ℝ
  | false => 0
  | true => 1 / 2

theorem exists_offset (p : UnitAddCircle) : ∃ k : Bool, p ∈ (circleChart (offset k)).source := by
  by_cases hp : p = ((0 : ℝ) : UnitAddCircle)
  · refine ⟨true, ?_⟩
    rw [circleChart_source, mem_compl_singleton_iff, hp]
    exact coe_zero_ne_coe_half
  · exact ⟨false, hp⟩

/-! ### The torus charts -/

/-- The flat torus `ℂ/(ℤ + τℤ)` as `(ℝ/ℤ)²` with `z = x + τ y`. -/
abbrev FlatTorus : Type := UnitAddCircle × UnitAddCircle

variable (a b : ℝ) (hb : 0 < b)

/-- `(x, y) ↦ x + τ y` as a homeomorphism `ℝ² ≃ₜ ℂ`. -/
def coordHomeo : ℝ × ℝ ≃ₜ ℂ := (flatPeriodCoordinateEquiv a b hb.ne').toHomeomorph

theorem coordHomeo_apply (p : ℝ × ℝ) :
    coordHomeo a b hb p = (p.1 : ℂ) + ((a : ℂ) + (b : ℂ) * Complex.I) * (p.2 : ℂ) := rfl

theorem coordHomeo_add (p q : ℝ × ℝ) :
    coordHomeo a b hb (p + q) = coordHomeo a b hb p + coordHomeo a b hb q :=
  map_add (flatPeriodCoordinateEquiv a b hb.ne') p q

/-- The chart `k` of the flat torus. -/
def torusChart (k : Bool × Bool) : OpenPartialHomeomorph FlatTorus ℂ :=
  ((circleChart (offset k.1)).prod (circleChart (offset k.2))).trans
    (coordHomeo a b hb).toOpenPartialHomeomorph

theorem torusChart_apply (k : Bool × Bool) (p : FlatTorus) :
    torusChart a b hb k p =
      coordHomeo a b hb (circleChart (offset k.1) p.1, circleChart (offset k.2) p.2) := rfl

theorem torusChart_symm_apply (k : Bool × Bool) (z : ℂ) :
    (torusChart a b hb k).symm z =
      ((((coordHomeo a b hb).symm z).1 : UnitAddCircle),
        (((coordHomeo a b hb).symm z).2 : UnitAddCircle)) := rfl

theorem mem_torusChart_source {k : Bool × Bool} {p : FlatTorus} :
    p ∈ (torusChart a b hb k).source ↔
      p.1 ∈ (circleChart (offset k.1)).source ∧ p.2 ∈ (circleChart (offset k.2)).source := by
  simp [torusChart]

theorem torusTransition_apply (k l : Bool × Bool) (z : ℂ) :
    transition (torusChart a b hb) k l z =
      coordHomeo a b hb
        (circleChart (offset l.1) ((((coordHomeo a b hb).symm z).1 : ℝ) : UnitAddCircle),
          circleChart (offset l.2) ((((coordHomeo a b hb).symm z).2 : ℝ) : UnitAddCircle)) := rfl

/-- Every transition is locally a lattice translation. -/
theorem torusTransition_locally (k l : Bool × Bool) {z : ℂ}
    (hz : z ∈ (transition (torusChart a b hb) k l).source) :
    ∃ m n : ℤ, (transition (torusChart a b hb) k l : ℂ → ℂ) =ᶠ[𝓝 z]
      fun w => w + coordHomeo a b hb ((m : ℝ), (n : ℝ)) := by
  have hs : (torusChart a b hb k).symm z ∈ (torusChart a b hb l).source := hz.2
  rw [mem_torusChart_source, torusChart_symm_apply] at hs
  obtain ⟨m, hm⟩ := circle_local_translation (offset l.1) hs.1
  obtain ⟨n, hn⟩ := circle_local_translation (offset l.2) hs.2
  have hc : ContinuousAt (coordHomeo a b hb).symm z := (coordHomeo a b hb).symm.continuous.continuousAt
  refine ⟨m, n, ?_⟩
  filter_upwards [(continuous_fst.continuousAt.comp hc).eventually hm,
    (continuous_snd.continuousAt.comp hc).eventually hn] with w hw1 hw2
  simp only [Function.comp_apply] at hw1 hw2
  rw [torusTransition_apply, hw1, hw2,
    show ((((coordHomeo a b hb).symm w).1 + m, ((coordHomeo a b hb).symm w).2 + n) : ℝ × ℝ) =
      (coordHomeo a b hb).symm w + ((m : ℝ), (n : ℝ)) from rfl,
    coordHomeo_add, Homeomorph.apply_symm_apply]

theorem torusTransition_contDiffOn (k l : Bool × Bool) :
    ContDiffOn ℂ ∞ (transition (torusChart a b hb) k l)
      (transition (torusChart a b hb) k l).source := by
  intro z hz
  obtain ⟨m, n, h⟩ := torusTransition_locally a b hb k l hz
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq h).contDiffWithinAt

theorem torusTransition_deriv (k l : Bool × Bool) {z : ℂ}
    (hz : z ∈ (transition (torusChart a b hb) k l).source) :
    deriv (transition (torusChart a b hb) k l) z = 1 := by
  obtain ⟨m, n, h⟩ := torusTransition_locally a b hb k l hz
  rw [h.deriv_eq, deriv_add_const, deriv_id'']

theorem torusTransition_mem (k l : Bool × Bool) :
    transition (torusChart a b hb) k l ∈ complexGroupoid :=
  P1.mem_complexGroupoid_of (torusTransition_contDiffOn a b hb k l)
    (torusTransition_contDiffOn a b hb l k)

/-- The flat torus as a finite holomorphic atlas (four charts). -/
def torusAtlas : FiniteHolAtlas FlatTorus where
  ι := Bool × Bool
  fintype := inferInstance
  chart := torusChart a b hb
  cover p := by
    obtain ⟨k1, h1⟩ := exists_offset p.1
    obtain ⟨k2, h2⟩ := exists_offset p.2
    exact ⟨(k1, k2), (mem_torusChart_source a b hb).mpr ⟨h1, h2⟩⟩
  holo := torusTransition_mem a b hb

/-- The flat metric `|dz|²` (area b). -/
def torusFlatMetric : AtlasMetric (torusAtlas a b hb).chart where
  cover := (torusAtlas a b hb).cover
  holomorphic := (torusAtlas a b hb).holo
  weight _ _ := 1
  smooth _ := contDiffOn_const
  positive _ _ _ := one_pos
  transform i j z hz := by
    change (1 : ℝ) = Complex.normSq (deriv (transition (torusChart a b hb) i j) z) * 1
    rw [torusTransition_deriv a b hb i j hz, map_one, one_mul]

/-! ### Flat spin lines -/

/-- `0` or `1`. -/
def bit (ε : Bool) : ℝ := if ε then 1 else 0

/-- The lift of a point in chart `k` to `ℝ²`. -/
def lift (k : Bool × Bool) (p : FlatTorus) : ℝ × ℝ :=
  (circleChart (offset k.1) p.1, circleChart (offset k.2) p.2)

/-- The character `(m, n) ↦ (−1)^{εm + δn}`, written as `exp(πi(εu + δv))`. -/
def charExp (ε δ : Bool) (q : ℝ × ℝ) : ℂ :=
  Complex.exp (π * Complex.I * ((bit ε * q.1 + bit δ * q.2 : ℝ) : ℂ))

theorem charExp_mul (ε δ : Bool) (q r : ℝ × ℝ) :
    charExp ε δ q * charExp ε δ r = charExp ε δ (q + r) := by
  rw [charExp, charExp, charExp, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem charExp_sq_int (ε δ : Bool) (m n : ℤ) : charExp ε δ ((m : ℝ), (n : ℝ)) ^ 2 = 1 := by
  rw [charExp, ← Complex.exp_nat_mul]
  have : ((2 : ℕ) : ℂ) * (π * Complex.I * ((bit ε * m + bit δ * n : ℝ) : ℂ)) =
      ((((if ε then m else 0) + (if δ then n else 0) : ℤ)) : ℂ) * (2 * π * Complex.I) := by
    cases ε <;> cases δ <;> simp [bit] <;> ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem lift_sub_int {k l : Bool × Bool} {p : FlatTorus}
    (hk : p ∈ (torusChart a b hb k).source) (hl : p ∈ (torusChart a b hb l).source) :
    ∃ m n : ℤ, lift l p - lift k p = ((m : ℝ), (n : ℝ)) := by
  rw [mem_torusChart_source] at hk hl
  obtain ⟨m, hm⟩ := circleChart_sub_int hk.1 hl.1
  obtain ⟨n, hn⟩ := circleChart_sub_int hk.2 hl.2
  exact ⟨m, n, Prod.ext hm hn⟩

theorem lift_continuousOn (k : Bool × Bool) :
    ContinuousOn (lift k) (torusChart a b hb k).source := by
  intro p hp
  rw [mem_torusChart_source] at hp
  apply ContinuousAt.continuousWithinAt
  exact (((circleChart _).continuousAt hp.1).comp continuous_fst.continuousAt).prodMk
    (((circleChart _).continuousAt hp.2).comp continuous_snd.continuousAt)

/-- The flat spin line of the character `(ε, δ)` (a holomorphic square root of K ≅ O). -/
def torusSpin (ε δ : Bool) : SpinAtlas (torusAtlas a b hb) :=
  spinAtlasOfContinuousSquare (torusAtlas a b hb)
    (fun i j p => charExp ε δ (lift j p - lift i p))
    (by
      intro i j
      have h : ContinuousOn (fun p => lift j p - lift i p)
          ((torusChart a b hb i).source ∩ (torusChart a b hb j).source) :=
        ((lift_continuousOn a b hb j).mono fun _ hp => hp.2).sub
          ((lift_continuousOn a b hb i).mono fun _ hp => hp.1)
      have h2 : ContinuousOn (fun p => ((bit ε * (lift j p - lift i p).1 +
          bit δ * (lift j p - lift i p).2 : ℝ) : ℂ))
          ((torusChart a b hb i).source ∩ (torusChart a b hb j).source) :=
        Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_const.mul (continuous_fst.comp_continuousOn h)).add
            (continuousOn_const.mul (continuous_snd.comp_continuousOn h)))
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul h2))
    (by
      intro i p _
      simp [charExp])
    (by
      intro i j k p _
      rw [charExp_mul]
      congr 1
      abel)
    (by
      intro i j p hp
      obtain ⟨m, n, h⟩ := lift_sub_int a b hb hp.1 hp.2
      have hz : (torusChart a b hb j) p ∈ (transition (torusChart a b hb) j i).source := by
        refine ⟨(torusChart a b hb j).map_source hp.2, ?_⟩
        change (torusChart a b hb j).symm ((torusChart a b hb j) p) ∈ (torusChart a b hb i).source
        rw [(torusChart a b hb j).left_inv hp.2]
        exact hp.1
      change charExp ε δ (lift j p - lift i p) ^ 2 =
        deriv (transition (torusChart a b hb) j i) ((torusChart a b hb j) p)
      rw [h, charExp_sq_int, torusTransition_deriv a b hb j i hz])

theorem torus_spin_metric_weight (ε δ : Bool) (i : Bool × Bool) (z : ℂ) :
    (spinAnalyticMetric (torusSpin a b hb ε δ) (torusFlatMetric a b hb)).weight i z = 1 := by
  change 1 / Real.sqrt 1 = 1
  simp

/-! ### J of the flat torus and normalization test (b) -/

/-- J of the flat torus with the even spin structure `c`, Ω = (τ) and the characteristic of `c`. -/
def flatTorusPaperJ (c : SpinDoubleCoverKind) : ℝ :=
  surfacePaperJ (torusAtlas a b hb) (torusSpin a b hb (spinCoverEpsilon c) (spinCoverDelta c))
    (torusFlatMetric a b hb) !![originalEllipticTau a b]
    (fun _ => (genusOneSpinCharacteristic c).1) (fun _ => (genusOneSpinCharacteristic c).2)

/-- The same with AtlasPort's operators without the factor 4. -/
def flatTorusNaiveJ (c : SpinDoubleCoverKind) : ℝ :=
  naiveJ (surfaceScalarAtlas (torusAtlas a b hb)) (surfaceScalarPartition (torusAtlas a b hb))
    (surfaceScalarArea (torusAtlas a b hb) (torusFlatMetric a b hb))
    (surfaceScalarMetric (torusAtlas a b hb))
    (spinLineAtlas (torusSpin a b hb (spinCoverEpsilon c) (spinCoverDelta c)))
    (spinAnalyticPartition (torusSpin a b hb (spinCoverEpsilon c) (spinCoverDelta c)))
    (spinAnalyticArea (torusSpin a b hb (spinCoverEpsilon c) (spinCoverDelta c))
      (torusFlatMetric a b hb))
    (spinAnalyticMetric (torusSpin a b hb (spinCoverEpsilon c) (spinCoverDelta c))
      (torusFlatMetric a b hb))
    !![originalEllipticTau a b]
    (fun _ => (genusOneSpinCharacteristic c).1) (fun _ => (genusOneSpinCharacteristic c).2)

/-- **Remaining identification (scalar)**: the positive spectrum of `4 • ∂̄*∂̄` (AtlasPort) on the
trivial line of the flat torus is `flatTorusEigenvalue` on the dual lattice (Fourier modes,
`ForwardFlatTorusFourierBasis`, `ForwardFlatTorusComplexSpectrum`). -/
def TorusScalarSpectrumIdentification : Prop :=
  PositiveSpectrumMatch (surfaceScalarAtlas (torusAtlas a b hb))
    (surfaceScalarPartition (torusAtlas a b hb))
    (surfaceScalarArea (torusAtlas a b hb) (torusFlatMetric a b hb))
    (surfaceScalarMetric (torusAtlas a b hb)) (torusEigenvalue a b false false) 4

/-- **Remaining identification (spin)**: the positive spectrum of `4 • ∂̄*∂̄` on the flat spin line
of character `(ε, δ)` is the half-shifted flat spectrum `spinHalfIndexEigenvalue a b ε δ`
(`ForwardFlatTorusSpinHalfSpectrum`). -/
def TorusSpinSpectrumIdentification (ε δ : Bool) : Prop :=
  PositiveSpectrumMatch (spinLineAtlas (torusSpin a b hb ε δ))
    (spinAnalyticPartition (torusSpin a b hb ε δ))
    (spinAnalyticArea (torusSpin a b hb ε δ) (torusFlatMetric a b hb))
    (spinAnalyticMetric (torusSpin a b hb ε δ) (torusFlatMetric a b hb))
    (torusEigenvalue a b ε δ) 4

/-- **Normalization test (b).** Given the eigenspace identifications, J of the flat torus with an
even spin structure is the branch's `jorgensonGenusOneA` (Theorem 1.2 / 7.2 in genus one) and
vanishes (Theorem 8.2); the naive AtlasPort expression is `4 log 2`. -/
theorem flatTorusPaperJ_eq (c : SpinDoubleCoverKind)
    (hO : TorusScalarSpectrumIdentification a b hb)
    (hS : TorusSpinSpectrumIdentification a b hb (spinCoverEpsilon c) (spinCoverDelta c)) :
    flatTorusPaperJ a b hb c = jorgensonGenusOneA a b hb c ∧
    flatTorusPaperJ a b hb c = 0 ∧
    flatTorusNaiveJ a b hb c = 4 * Real.log 2 :=
  paperJ_torus_of_spectrum _ _ _ _ _ _ _ _ a b hb c hO hS

end ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
