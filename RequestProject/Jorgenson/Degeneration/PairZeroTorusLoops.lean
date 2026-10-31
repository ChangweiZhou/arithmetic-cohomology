module

public import RequestProject.Jorgenson.Degeneration.PairZeroTorusForms

/-!
# The embedded A- and B-loops of the marked flat torus

`twoSegLoop k₀ k₁ W D`: the closed straight loop `W → W + D → W + 2D` (with `2D ∈ Λ`), the first
half in the flat chart `k₀`, the second in `k₁`; it is an `EmbeddedLoop` of `torusBaseAtlas b hb`
as soon as `θ ↦ proj (W + θ D)` is injective on `[0, 2)`.

* `torusALoop b hb`: `W = 1/4 + ib/4`, `D = 1/2` (charts `(0,0)`, `(1,0)`), period of `dW` = `1`;
* `torusBLoop b hb`: `W = 1/4 + ib/4`, `D = ib/2` (charts `(0,0)`, `(0,1)`), period of `dW` = `ib`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.FayBaseTate

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

variable (b : ℝ) (hb : 0 < b)

/-- The straight segment `t ↦ W + t D`. -/
def lineSeg (W D : ℂ) (t : ℝ) : ℂ := W + (t : ℂ) * D

theorem lineSeg_hasDerivAt (W D : ℂ) (t : ℝ) : HasDerivAt (lineSeg W D) D t := by
  have h := (((hasDerivAt_id t).ofReal_comp).mul_const D).const_add W
  unfold lineSeg
  convert h using 1
  simp

theorem lineSeg_deriv (W D : ℂ) (t : ℝ) : deriv (lineSeg W D) t = D :=
  (lineSeg_hasDerivAt W D t).deriv

theorem lineSeg_contDiff (W D : ℂ) : ContDiff ℝ 1 (lineSeg W D) := by
  unfold lineSeg
  exact contDiff_const.add ((Complex.ofRealCLM.contDiff).mul contDiff_const)

theorem flat_inl (k : Bool × Bool) (z : ℂ) : flat b (.inl k) z = z := by
  simp [flat, chartShift, chartScale]

theorem symm_inl (k : Bool × Bool) (z : ℂ) :
    ((torusBaseAtlas b hb).chart (.inl k)).symm z = proj b hb z := by
  change (baseChart b hb (.inl k)).symm z = _
  rw [baseChart_symm, flat_inl]

theorem mem_uIcc01 {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) : 0 ≤ t ∧ t ≤ 1 := by
  rw [uIcc_of_le zero_le_one] at ht; exact ht

/-- The data of a two-segment straight loop in two flat charts. -/
structure TwoSegData where
  k₀ : Bool × Bool
  k₁ : Bool × Bool
  W : ℂ
  D : ℂ
  D_ne : D ≠ 0
  mem₀ : ∀ t ∈ uIcc (0 : ℝ) 1, lineSeg W D t ∈ ((torusBaseAtlas b hb).chart (.inl k₀)).target
  mem₁ : ∀ t ∈ uIcc (0 : ℝ) 1, lineSeg (W + D) D t ∈ ((torusBaseAtlas b hb).chart (.inl k₁)).target
  period : 2 * D ∈ (lat b hb).lattice
  inj : ∀ θ θ' : ℝ, θ ∈ Ico (0 : ℝ) 2 → θ' ∈ Ico (0 : ℝ) 2 →
    ((θ' : ℂ) - θ) * D ∈ (lat b hb).lattice → θ = θ'

namespace TwoSegData

variable {b hb} (T : TwoSegData b hb)

def idx : Fin 2 → (torusBaseAtlas b hb).ι := ![.inl T.k₀, .inl T.k₁]

def crv : Fin 2 → ℝ → ℂ := ![lineSeg T.W T.D, lineSeg (T.W + T.D) T.D]

theorem crv_eq (k : Fin 2) (t : ℝ) : T.crv k t = T.W + (((k : ℕ) : ℝ) + t : ℝ) * T.D := by
  fin_cases k <;> simp [crv, lineSeg] <;> ring

theorem crv_deriv (k : Fin 2) (t : ℝ) : deriv (T.crv k) t = T.D := by
  fin_cases k
  · exact lineSeg_deriv _ _ t
  · exact lineSeg_deriv _ _ t

theorem crv_mem (k : Fin 2) : MapsTo (T.crv k) (uIcc (0 : ℝ) 1)
    ((torusBaseAtlas b hb).chart (T.idx k)).target := by
  fin_cases k
  · exact fun t ht => T.mem₀ t ht
  · exact fun t ht => T.mem₁ t ht

theorem symm_crv (k : Fin 2) (t : ℝ) :
    ((torusBaseAtlas b hb).chart (T.idx k)).symm (T.crv k t) = proj b hb (T.crv k t) := by
  fin_cases k
  · exact symm_inl b hb _ _
  · exact symm_inl b hb _ _

def chain : ChartChain (torusBaseAtlas b hb) 1 where
  index := T.idx
  curve := T.crv
  smooth k := by
    fin_cases k
    · exact lineSeg_contDiff _ _
    · exact lineSeg_contDiff _ _
  mem := T.crv_mem
  join k := by
    fin_cases k
    change ((torusBaseAtlas b hb).chart (T.idx 0)).symm (T.crv 0 1) =
      ((torusBaseAtlas b hb).chart (T.idx 1)).symm (T.crv 1 0)
    rw [T.symm_crv, T.symm_crv, T.crv_eq, T.crv_eq]
    norm_num

theorem chain_closed : T.chain.finish = T.chain.start := by
  change ((torusBaseAtlas b hb).chart (T.idx 1)).symm (T.crv 1 1) =
    ((torusBaseAtlas b hb).chart (T.idx 0)).symm (T.crv 0 0)
  rw [T.symm_crv, T.symm_crv, T.crv_eq, T.crv_eq]
  have h : T.W + ((((1 : Fin 2) : ℕ) : ℝ) + 1 : ℝ) * T.D = T.W + 2 * T.D := by norm_num
  rw [h]
  norm_num
  exact proj_add_lat b hb T.W T.period

theorem transition_deriv_inl (k l : Bool × Bool) {z : ℂ}
    (hz : z ∈ (transition (torusBaseAtlas b hb).chart (.inl k) (.inl l)).source) :
    deriv (transition (torusBaseAtlas b hb).chart (.inl k) (.inl l)) z = 1 := by
  have h : deriv (transition (torusBaseAtlas b hb).chart (.inl k) (.inl l)) z =
      chartScale b (.inl k) / chartScale b (.inl l) := transition_deriv b hb _ _ hz
  rw [h]
  simp [chartScale]

def immersed : ArithCoh.Theta.ImmersedLoop (torusBaseAtlas b hb) where
  len := 1
  chain := T.chain
  closed := T.chain_closed
  regular k t _ := by
    change deriv (T.crv k) t ≠ 0
    rw [T.crv_deriv]
    exact T.D_ne
  velocity_join k := by
    fin_cases k
    change deriv (transition (torusBaseAtlas b hb).chart (T.idx 0) (T.idx 1)) (T.crv 0 1) *
      deriv (T.crv 0) 1 = deriv (T.crv 1) 0
    rw [T.crv_deriv, T.crv_deriv]
    have hz : T.crv 0 1 ∈ (transition (torusBaseAtlas b hb).chart (T.idx 0) (T.idx 1)).source := by
      refine ⟨T.crv_mem 0 (by simp), show ((torusBaseAtlas b hb).chart (T.idx 0)).symm
        (T.crv 0 1) ∈ ((torusBaseAtlas b hb).chart (T.idx 1)).source from ?_⟩
      have h1 := T.chain.join 0
      change ((torusBaseAtlas b hb).chart (T.idx 0)).symm (T.crv 0 1) =
        ((torusBaseAtlas b hb).chart (T.idx 1)).symm (T.crv 1 0) at h1
      rw [h1]
      exact ((torusBaseAtlas b hb).chart (T.idx 1)).map_target (T.crv_mem 1 (by simp))
    rw [show T.idx 0 = .inl T.k₀ from rfl, show T.idx 1 = .inl T.k₁ from rfl] at hz ⊢
    rw [transition_deriv_inl T.k₀ T.k₁ hz, one_mul]
  velocity_seam := by
    change deriv (transition (torusBaseAtlas b hb).chart (T.idx 1) (T.idx 0)) (T.crv 1 1) *
      deriv (T.crv 1) 1 = deriv (T.crv 0) 0
    rw [T.crv_deriv, T.crv_deriv]
    have hz : T.crv 1 1 ∈ (transition (torusBaseAtlas b hb).chart (T.idx 1) (T.idx 0)).source := by
      refine ⟨T.crv_mem 1 (by simp), show ((torusBaseAtlas b hb).chart (T.idx 1)).symm
        (T.crv 1 1) ∈ ((torusBaseAtlas b hb).chart (T.idx 0)).source from ?_⟩
      have h1 := T.chain_closed
      change ((torusBaseAtlas b hb).chart (T.idx 1)).symm (T.crv 1 1) =
        ((torusBaseAtlas b hb).chart (T.idx 0)).symm (T.crv 0 0) at h1
      rw [h1]
      exact ((torusBaseAtlas b hb).chart (T.idx 0)).map_target (T.crv_mem 0 (by simp))
    rw [show T.idx 0 = .inl T.k₀ from rfl, show T.idx 1 = .inl T.k₁ from rfl] at hz ⊢
    rw [transition_deriv_inl T.k₁ T.k₀ hz, one_mul]

/-- **The two-segment loop is embedded.** -/
def loop : ArithCoh.Theta.EmbeddedLoop (torusBaseAtlas b hb) where
  toImmersedLoop := T.immersed
  injective k l s t hs ht h := by
    change ((torusBaseAtlas b hb).chart (T.idx k)).symm (T.crv k s) =
      ((torusBaseAtlas b hb).chart (T.idx l)).symm (T.crv l t) at h
    rw [T.symm_crv, T.symm_crv, T.crv_eq, T.crv_eq] at h
    have hl := (proj_eq_proj_iff b hb).mp h
    have hk : ∀ m : Fin 2, ((m : ℕ) : ℝ) = 0 ∨ ((m : ℕ) : ℝ) = 1 := by
      intro m; fin_cases m <;> simp
    have hθ : ∀ (m : Fin 2) (u : ℝ), u ∈ Ico (0 : ℝ) 1 → ((m : ℕ) : ℝ) + u ∈ Ico (0 : ℝ) 2 := by
      intro m u hu
      rcases hk m with h0 | h0 <;> rw [h0] <;> constructor <;> linarith [hu.1, hu.2]
    have heq := T.inj _ _ (hθ k s hs) (hθ l t ht) (by
      convert hl using 1
      push_cast
      ring)
    have hkl : k = l := by
      rcases hk k with h1 | h1 <;> rcases hk l with h2 | h2
      · exact Fin.ext (by exact_mod_cast h1.trans h2.symm)
      · rw [h1, h2] at heq; linarith [hs.1, ht.2, hs.2, ht.1]
      · rw [h1, h2] at heq; linarith [hs.1, ht.2, hs.2, ht.1]
      · exact Fin.ext (by exact_mod_cast h1.trans h2.symm)
    subst hkl
    exact ⟨rfl, by linarith⟩

/-- The period of `dW` along the loop is `2D`. -/
theorem dW_period : ArithCoh.Theta.chainIntegral _ T.loop.toChartLoop (torusDW b hb) = 2 * T.D := by
  change ArithCoh.Theta.chartChainIntegral _ T.chain (torusDW b hb) = _
  rw [torusDW_chartChainIntegral]
  rw [Fin.sum_univ_two]
  change (flat b (T.idx 0) (T.crv 0 1) - flat b (T.idx 0) (T.crv 0 0)) +
    (flat b (T.idx 1) (T.crv 1 1) - flat b (T.idx 1) (T.crv 1 0)) = _
  simp only [idx, Matrix.cons_val_zero, Matrix.cons_val_one, flat_inl, T.crv_eq]
  push_cast
  ring

end TwoSegData

/-! ### The two loops -/

theorem mem_target_inl {k : Bool × Bool} {z : ℂ}
    (h1 : offset k.1 < z.re) (h2 : z.re < offset k.1 + 1) (h3 : offset k.2 < z.im / b)
    (h4 : z.im / b < offset k.2 + 1) :
    z ∈ ((torusBaseAtlas b hb).chart (.inl k)).target :=
  (mem_torusChart_target b hb).mpr ⟨⟨h1, h2⟩, h3, h4⟩

/-- The A-loop data. -/
def torusAData : TwoSegData b hb where
  k₀ := (false, false)
  k₁ := (true, false)
  W := ((1 / 4 : ℝ) : ℂ) + ((b / 4 : ℝ) : ℂ) * I
  D := ((1 / 2 : ℝ) : ℂ)
  D_ne := by norm_num
  mem₀ t ht := by
    obtain ⟨h0, h1⟩ := mem_uIcc01 ht
    apply mem_target_inl b hb <;> simp [lineSeg, offset] <;> field_simp <;> nlinarith
  mem₁ t ht := by
    obtain ⟨h0, h1⟩ := mem_uIcc01 ht
    apply mem_target_inl b hb <;> simp [lineSeg, offset] <;> field_simp <;> nlinarith
  period := (mem_lat_iff b hb).mpr ⟨1, 0, by push_cast; ring⟩
  inj θ θ' hθ hθ' h := by
    obtain ⟨m, n, hm, -⟩ := lat_re_im b hb h
    simp at hm
    have h1 : (m : ℝ) < 1 := by linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
    have h2 : (-1 : ℝ) < m := by linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
    have : m = 0 := by
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    rw [this] at hm
    simp at hm
    linarith

/-- The B-loop data. -/
def torusBData : TwoSegData b hb where
  k₀ := (false, false)
  k₁ := (false, true)
  W := ((1 / 4 : ℝ) : ℂ) + ((b / 4 : ℝ) : ℂ) * I
  D := ((b / 2 : ℝ) : ℂ) * I
  D_ne := by
    have : (b / 2 : ℝ) ≠ 0 := by positivity
    simpa using this
  mem₀ t ht := by
    obtain ⟨h0, h1⟩ := mem_uIcc01 ht
    apply mem_target_inl b hb <;> simp [lineSeg, offset] <;> field_simp <;> nlinarith
  mem₁ t ht := by
    obtain ⟨h0, h1⟩ := mem_uIcc01 ht
    apply mem_target_inl b hb <;> simp [lineSeg, offset] <;> field_simp <;> nlinarith
  period := (mem_lat_iff b hb).mpr ⟨0, 1, by push_cast; ring⟩
  inj θ θ' hθ hθ' h := by
    obtain ⟨m, n, -, hn⟩ := lat_re_im b hb h
    simp at hn
    have hn' : (θ' - θ) / 2 = n := by
      field_simp
      nlinarith
    have h1 : (n : ℝ) < 1 := by linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
    have h2 : (-1 : ℝ) < n := by linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
    have : n = 0 := by
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    rw [this] at hn'
    simp at hn'
    linarith

/-- **The A-loop** of the marked torus. -/
def torusALoop : ArithCoh.Theta.EmbeddedLoop (torusBaseAtlas b hb) := (torusAData b hb).loop

/-- **The B-loop** of the marked torus. -/
def torusBLoop : ArithCoh.Theta.EmbeddedLoop (torusBaseAtlas b hb) := (torusBData b hb).loop

theorem torusALoop_dW :
    ArithCoh.Theta.chainIntegral _ (torusALoop b hb).toChartLoop (torusDW b hb) = 1 := by
  rw [torusALoop, TwoSegData.dW_period]
  simp [torusAData]

theorem torusBLoop_dW :
    ArithCoh.Theta.chainIntegral _ (torusBLoop b hb).toChartLoop (torusDW b hb) = (b : ℂ) * I := by
  rw [torusBLoop, TwoSegData.dW_period]
  simp [torusBData]
  ring

end ArithCoh.Jorgenson.Degeneration.PairZero
