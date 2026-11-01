module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1Periods

/-!
# The spin quadratic form of Codex's plumbed spin structure on `b1Loop`

The spin structure of member 1 is the flat spin structure `torusMarkedSpin 1 _ true true`
(`QT`); Codex's plumbed spin structure on the fibre is `T1Spin τ`. For the line cocycle
`c = spinCocycle (T1Spin τ)`:

* inside the flat chart `(true, true)`: `c = 1` (joins `C₂`, `K`);
* at the junction `E` (flat chart `→` neck): `c = 4` (`coeff_E`; the spin change of `QT` from
  the flat chart to the first marked chart is `√ε = 1/4`, the two flat lifts agree at `E`);
* at the seam `z₁ = 2s` (neck `→` flat chart): `c = (1/2)/ρ · (1/4) = i/(8√s)` (`coeff_S`,
  `ρ = neckSpinRoot τ = −i√s`).

A square-root lift `u` (`0 < u² γ'`) satisfies: `u₀ · ((1−t) + it)` is real of constant sign on
`g1` (whose velocity is `(3/16)((1−t) + it)²`), `u` is purely imaginary of constant sign on
`hseg` and on the neck (real negative velocities), and `Im u` has constant sign on `g3`
(`Re g3′ < 0`). Following the signs around the loop, the seam relation forces
`sign(Re u₀(0)) = −sign(Re u₀(0))`: **no periodic lift exists** (`b1Loop_not_periodic`), so

**`b1Loop_spinQuadratic : q(b1Loop) = 0`**.
-/

@[expose] public noncomputable section

open Set Filter Topology Complex
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.ThetaBridge

attribute [local instance] pzCS pzMan

/-- The spin structure of member 1. -/
abbrev QT : SpinAtlas (torusBaseAtlas 1 one_pos) := torusMarkedSpin 1 one_pos true true

/-- Codex's plumbed spin structure on the torus fibre. -/
abbrev T1Spin (τ : Parameter) : SpinAtlas (T1Fib τ) :=
  plumbingSpinAtlas B1 τ (torusBaseAtlas 1 one_pos) QT markedFirst markedSecond rfl rfl
    (torusBaseAtlas_mem 1 one_pos)

theorem sqrt_eps_one : Real.sqrt (eps 1) = 1 / 4 := by
  rw [eps_one, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem QT_change_e1 {W : ℂ} (h1 : W ∈ (torusChart 0 1 one_pos (false, true)).target)
    (h2 : W ∈ (torusChart 0 1 one_pos kW).target) :
    QT.change (Sum.inl kW) markedFirst (proj 1 one_pos W) = 1 / 4 := by
  rw [torusMarkedSpin_change]
  simp only [flatIdx]
  rw [TwoSegData.lift_proj h1, TwoSegData.lift_proj h2, sub_self]
  simp [chartRootT, charExp, sqrt_eps_one]

theorem QT_change_e2 (p : FlatTorus) : QT.change (Sum.inl kW) markedSecond p = 1 / 4 := by
  rw [torusMarkedSpin_change]
  simp only [flatIdx, sub_self]
  simp [chartRootT, charExp, sqrt_eps_one]

section Coeff

variable (τ : Parameter)

theorem T1Spin_change_neck (i : (torusBaseAtlas 1 one_pos).ι) (x : B1.exterior)
    (hx : x ∈ (overlap B1 τ).source) :
    (T1Spin τ).change (Sum.inl i) (Sum.inr ()) (exteriorInclusion B1 τ x) =
      spinClutching B1 τ (torusBaseAtlas 1 one_pos) QT markedFirst markedSecond i x :=
  plumbingSpinChange_neck B1 τ (torusBaseAtlas 1 one_pos) QT markedFirst markedSecond rfl rfl i x hx

theorem T1Fib_inl_source (i : (torusBaseAtlas 1 one_pos).ι) {W : ℂ}
    (hW : W ∈ ((T1Fib τ).chart (Sum.inl i)).target) :
    ((T1Fib τ).chart (Sum.inl i)).symm W ∈ ((T1Fib τ).chart (Sum.inl i)).source :=
  ((T1Fib τ).chart (Sum.inl i)).map_target hW

/-- The spin coefficient inside one chart is `1`. -/
theorem coeff_same (i : (T1Fib τ).ι) {z : ℂ} (hz : z ∈ ((T1Fib τ).chart i).target) :
    (spinCocycle (T1Spin τ)).coeff i i z = 1 := by
  have hmem : z ∈ (transition (T1Fib τ).chart i i).source :=
    ⟨hz, ((T1Fib τ).chart i).map_target hz⟩
  change spinLineCoeff (T1Spin τ) i i z = 1
  rw [spinLineCoeff_of_mem _ _ _ hmem]
  exact (T1Spin τ).self _ _ (((T1Fib τ).chart i).map_target hz)

/-- **The junction coefficient at `E`** (flat chart → neck) is `4`. -/
theorem coeff_E : (spinCocycle (T1Spin τ)).coeff iW (Sum.inr ())
    (((17 / 32 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I) = 4 := by
  set E : ℂ := ((17 / 32 : ℝ) : ℂ) + ((3 / 4 : ℝ) : ℂ) * I with hE
  have hEt : E ∈ ((extAtlas 1 one_pos).chart (Sum.inl kW)).target := by
    have := g3_mem (t := 1) (by simp); rwa [g3_one] at this
  set x := ((extAtlas 1 one_pos).chart (Sum.inl kW)).symm E with hxdef
  have hxv : (x : FlatTorus) = proj 1 one_pos E := extAtlas_symm_kW hEt
  have hu : 16 * (E - pt₁ 1) = ((1 / 2 : ℝ) : ℂ) := by rw [hE, pt₁_one]; push_cast; ring
  have hut : ((1 / 2 : ℝ) : ℂ) ∈ B1.first.target :=
    markedChart_target 1 one_pos (ball_first 1 one_pos) (by simp; norm_num)
  have hsym : B1.first.symm ((1 / 2 : ℝ) : ℂ) = (x : FlatTorus) := by rw [hxv, ← hu, first_symm_eq]
  have hsrc : (x : FlatTorus) ∈ B1.first.source := by rw [← hsym]; exact B1.first.map_target hut
  have hBx : B1.first x = ((1 / 2 : ℝ) : ℂ) := by rw [← hsym]; exact B1.first.right_inv hut
  have hfs : x ∈ (firstBranch B1 τ).source :=
    firstBranch_mem_source B1 τ x hsrc (by rw [hBx]; simp; norm_num)
  have hov : x ∈ (overlap B1 τ).source := by rw [overlap_source]; exact Or.inl hfs
  have hp : ((T1Fib τ).chart iW).symm E = exteriorInclusion B1 τ x := rfl
  have hpW : exteriorInclusion B1 τ x ∈ ((T1Fib τ).chart iW).source := by
    rw [← hp]; exact ((T1Fib τ).chart iW).map_target hEt
  have hpn : exteriorInclusion B1 τ x ∈ ((T1Fib τ).chart (Sum.inr ())).source := by
    rw [glue_first B1 τ x hfs]
    have := ((T1Fib τ).chart (Sum.inr ())).map_target
      (x := ((firstBranch B1 τ x : τ.neck) : ℂ)) (by
        change _ ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
        rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
        exact (firstBranch B1 τ x).2)
    rwa [T1Fib_inr_symm τ (firstBranch B1 τ x).2] at this
  have hmem : E ∈ (transition (T1Fib τ).chart iW (Sum.inr ())).source := by
    refine ⟨hEt, ?_⟩
    simp only [Set.mem_preimage, OpenPartialHomeomorph.symm_symm]
    rw [hp]; exact hpn
  change spinLineCoeff (T1Spin τ) iW (Sum.inr ()) E = 4
  rw [spinLineCoeff_of_mem _ _ _ hmem, hp]
  have hcomp := (T1Spin τ).comp (Sum.inr ()) iW (Sum.inr ()) (exteriorInclusion B1 τ x)
    ⟨⟨hpn, hpW⟩, hpn⟩
  rw [(T1Spin τ).self _ _ hpn, T1Spin_change_neck τ (Sum.inl kW) x hov,
    spinClutching_first B1 τ (torusBaseAtlas 1 one_pos) QT markedFirst markedSecond _ x hfs,
    hxv, QT_change_e1] at hcomp
  · have : (1 / 4 : ℂ) ≠ 0 := by norm_num
    field_simp at hcomp
    linear_combination hcomp
  · rw [hE]; apply (mem_torusChart_target' 1 one_pos).mpr; simp [offset]; norm_num
  · rw [hE]; apply mem_target_box <;> simp <;> norm_num

/-- `neckSpinRoot τ = −i√s` for `τ = s > 0`. -/
theorem neckSpinRoot_real {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s) :
    neckSpinRoot τ = -(I * ((Real.sqrt s : ℝ) : ℂ)) := by
  rw [neckSpinRoot, hs, ← Complex.ofReal_log hs0.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs0]
  push_cast
  ring_nf

/-- **The seam coefficient at `z₁ = 2s`** (neck → flat chart) is `i/(8√s)`. -/
theorem coeff_S {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s) :
    (spinCocycle (T1Spin τ)).coeff (Sum.inr ()) iW ((2 * s : ℝ) : ℂ) =
      I * ((1 / (8 * Real.sqrt s) : ℝ) : ℂ) := by
  have hsl : s < 1 / 16 := s_lt_sixteenth τ hs
  set z : ℂ := ((2 * s : ℝ) : ℂ) with hz
  have hzn : ‖z‖ = 2 * s := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hneck : z ∈ τ.neck := by
    change ‖τ.value‖ < ‖z‖ ∧ ‖z‖ < 1
    rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, hzn]
    constructor <;> linarith
  have hut : ((1 / 2 : ℝ) : ℂ) ∈ B1.second.target :=
    markedChart_target 1 one_pos (ball_second 1 one_pos) (by simp; norm_num)
  have hsrc0 : B1.second.symm ((1 / 2 : ℝ) : ℂ) ∈ B1.second.source := B1.second.map_target hut
  have hBx0 : B1.second (B1.second.symm ((1 / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) :=
    B1.second.right_inv hut
  have hext : B1.second.symm ((1 / 2 : ℝ) : ℂ) ∈ B1.exterior :=
    B1.second_outer_mem_exterior hsrc0 (by rw [hBx0]; simp; norm_num)
  set x : B1.exterior := ⟨B1.second.symm ((1 / 2 : ℝ) : ℂ), hext⟩ with hxdef
  have hBx : B1.second x = ((1 / 2 : ℝ) : ℂ) := hBx0
  have hss : x ∈ (secondBranch B1 τ).source :=
    secondBranch_mem_source B1 τ x hsrc0 (by rw [hBx]; simp; norm_num)
  have hov : x ∈ (overlap B1 τ).source := by rw [overlap_source]; exact Or.inr hss
  have hsb : secondBranch B1 τ x = ⟨z, hneck⟩ := by
    apply Subtype.ext
    rw [secondBranch_apply _ _ _ hss]
    change τ.value / B1.second x = z
    rw [hBx, hs, hz]
    push_cast; ring
  have hp : ((T1Fib τ).chart (Sum.inr ())).symm z = exteriorInclusion B1 τ x := by
    rw [T1Fib_inr_symm τ hneck, ← hsb, ← glue_second B1 τ x hss]
  have htgt : z ∈ ((T1Fib τ).chart (Sum.inr ())).target := by
    change z ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hneck
  have hxW : (x : FlatTorus) ∈ (torusChart 0 1 one_pos kW).source := by
    change B1.second.symm ((1 / 2 : ℝ) : ℂ) ∈ _
    rw [second_symm_eq]
    have hW : pt₂ 1 + (1 / 16 : ℂ) * ((1 / 2 : ℝ) : ℂ) ∈ (torusChart 0 1 one_pos kW).target := by
      rw [pt₂_one]; apply mem_target_box <;> simp <;> norm_num
    rw [← torusChart_symm_eq_proj 1 one_pos kW]
    exact (torusChart 0 1 one_pos kW).map_target hW
  have hmem : z ∈ (transition (T1Fib τ).chart (Sum.inr ()) iW).source := by
    refine ⟨htgt, ?_⟩
    simp only [Set.mem_preimage, OpenPartialHomeomorph.symm_symm]
    rw [hp]
    have : exteriorInclusion B1 τ x ∈ ((T1Fib τ).chart iW).source := by
      simp only [plumbingDifferentialAtlas, gluedAtlas, liftedChart, openAtlas, restrictionChart,
        OpenPartialHomeomorph.lift_openEmbedding_source, OpenPartialHomeomorph.subtypeRestr_source]
      exact ⟨x, hxW, rfl⟩
    exact this
  change spinLineCoeff (T1Spin τ) (Sum.inr ()) iW z = _
  rw [spinLineCoeff_of_mem _ _ _ hmem, hp, T1Spin_change_neck τ (Sum.inl kW) x hov,
    spinClutching_second B1 τ (torusBaseAtlas 1 one_pos) QT markedFirst markedSecond _ x hss,
    QT_change_e2, hBx, neckSpinRoot_real τ hs hs0]
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
  have hsqC : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsq.ne'
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

end Coeff

/-! ### Signs of square-root lifts -/

theorem re_im_of_pos' {u : ℂ} {d : ℝ} (hd : d < 0) (h : 0 < 1 * u ^ 2 * (d : ℂ)) :
    u.re = 0 ∧ u.im ≠ 0 := by
  have hre : (1 * u ^ 2 * (d : ℂ)).re = (u.re ^ 2 - u.im ^ 2) * d := by
    simp only [one_mul, sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him' : (1 * u ^ 2 * (d : ℂ)).im = 2 * u.re * u.im * d := by
    simp only [one_mul, sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Complex.lt_def, hre, him', Complex.zero_re, Complex.zero_im] at h
  obtain ⟨h1, h2⟩ := h
  have him : u.im ≠ 0 := by
    intro h0
    rw [h0] at h1
    nlinarith [sq_nonneg u.re]
  refine ⟨?_, him⟩
  have : u.re * (2 * u.im * d) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exfalso
    rcases mul_eq_zero.mp h with h' | h'
    · exact him (by linarith)
    · exact hd.ne h'

theorem pos_mul_of_ne_zero' {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0) : 0 < g 0 * g 1 := by
  by_contra hcon
  push_neg at hcon
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases le_total (g 0) 0 with ha | ha
  · rcases le_total (g 1) 0 with hb | hb
    · have : 0 ≤ g 0 * g 1 := mul_nonneg_of_nonpos_of_nonpos ha hb
      have : g 0 * g 1 = 0 := le_antisymm hcon this
      rcases mul_eq_zero.mp this with h | h
      · exact hne 0 h0 h
      · exact hne 1 h1 h
    · obtain ⟨t, ht, htz⟩ := intermediate_value_Icc zero_le_one hg ⟨ha, hb⟩
      exact hne t ht htz
  · rcases le_total (g 1) 0 with hb | hb
    · obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' zero_le_one hg ⟨hb, ha⟩
      exact hne t ht htz
    · have : 0 ≤ g 0 * g 1 := mul_nonneg ha hb
      have : g 0 * g 1 = 0 := le_antisymm hcon this
      rcases mul_eq_zero.mp this with h | h
      · exact hne 0 h0 h
      · exact hne 1 h1 h

theorem real_of_pos_sq {φ : ℂ} {c : ℝ} (hc : 0 < c) (h : 0 < (c : ℂ) * φ ^ 2) :
    φ.im = 0 ∧ φ.re ≠ 0 := by
  rw [Complex.lt_def] at h
  simp only [Complex.zero_re, Complex.zero_im, sq, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h
  obtain ⟨h1, h2⟩ := h
  have hre : φ.re ≠ 0 := by
    intro h0; rw [h0] at h1; nlinarith [sq_nonneg φ.im]
  refine ⟨?_, hre⟩
  have : c * (φ.re * φ.im + φ.im * φ.re) = 0 := by linarith
  have : φ.re * φ.im = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hre
  · exact h

theorem im_ne_of_re_neg {u w : ℂ} (hw : w.re < 0) (h : 0 < 1 * u ^ 2 * w) : u.im ≠ 0 := by
  rw [one_mul] at h
  set z := u ^ 2 with hzdef
  rw [Complex.lt_def] at h
  simp only [Complex.zero_re, Complex.zero_im] at h
  obtain ⟨h1, h2⟩ := h
  have key : z.re * Complex.normSq w = (z * w).re * w.re + (z * w).im * w.im := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
  rw [← h2, zero_mul, add_zero] at key
  have hn : 0 ≤ Complex.normSq w := Complex.normSq_nonneg w
  have hzr : z.re < 0 := by
    by_contra hc
    push_neg at hc
    have : 0 ≤ z.re * Complex.normSq w := mul_nonneg hc hn
    nlinarith
  have hz : z.re = u.re ^ 2 - u.im ^ 2 := by rw [hzdef]; simp [sq, Complex.mul_re]
  intro h0
  rw [hz, h0] at hzr
  nlinarith [sq_nonneg u.re]

/-! ### No periodic lift -/

section Lift

variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
variable (hb : bet s + bet s ≤ 3)

include hs hs0 hb in
theorem nk1_deriv_neg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ d : ℝ, d < 0 ∧ deriv (nk1 τ s) t = (d : ℂ) := by
  refine ⟨_, ?_, nk1_deriv τ hs hs0 t⟩
  have hL := nL_half_neg τ hs hs0
  have hh := herm'_pos (bet_pos τ hs hs0) (bet_pos τ hs hs0) hb ht
  have : 0 < herm' (bet s) (bet s) t * (1 / 2 * Real.exp (nL s (1 / 2) * herm (bet s) (bet s) t)) :=
    mul_pos hh (by positivity)
  exact mul_neg_of_pos_of_neg this hL

include hs hs0 hb in
/-- **No square-root lift along `b1Loop` is periodic.** -/
theorem b1Loop_not_periodic :
    ¬ ArithCoh.Theta.SpinLiftPeriodic (T1Fib τ) (spinCocycle (T1Spin τ)) (fun _ _ => 1)
      (b1Loop τ hs hs0 hb).toImmersedLoop := by
  rintro ⟨u, hcont, hpos, hjoin, hseam⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the positivity conditions, segment by segment
  have p0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 * u 0 t ^ 2 * deriv g1 t := by
    intro t ht; have := hpos 0 t ht; rwa [show (b1Loop τ hs hs0 hb).chain.curve 0 = g1 from
      b1Chain_curve0 τ hs hs0 hb] at this
  have p1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 * u 1 t ^ 2 * deriv hseg t := by
    intro t ht; have := hpos 1 t ht; rwa [show (b1Loop τ hs hs0 hb).chain.curve 1 = hseg from
      b1Chain_curve1 τ hs hs0 hb] at this
  have p2 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 * u 2 t ^ 2 * deriv g3 t := by
    intro t ht; have := hpos 2 t ht; rwa [show (b1Loop τ hs hs0 hb).chain.curve 2 = g3 from
      b1Chain_curve2 τ hs hs0 hb] at this
  have p3 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 * u 3 t ^ 2 * deriv (nk1 τ s) t := by
    intro t ht; have := hpos 3 t ht; rwa [show (b1Loop τ hs hs0 hb).chain.curve 3 = nk1 τ s from
      b1Chain_curve3 τ hs hs0 hb] at this
  -- the joins
  have j0 : u 0 1 = u 1 0 := by
    have h := hjoin (0 : Fin 3)
    change u 0 1 = (spinCocycle (T1Spin τ)).coeff ((b1Chain τ hs hs0 hb).index 0)
      ((b1Chain τ hs hs0 hb).index 1) ((b1Chain τ hs hs0 hb).curve 0 1) * u 1 0 at h
    rw [b1Chain_index0, b1Chain_index1, b1Chain_curve0,
      coeff_same τ iW (g1_mem_fib τ (by simp)), one_mul] at h
    exact h
  have j1 : u 1 1 = u 2 0 := by
    have h := hjoin (1 : Fin 3)
    change u 1 1 = (spinCocycle (T1Spin τ)).coeff ((b1Chain τ hs hs0 hb).index 1)
      ((b1Chain τ hs hs0 hb).index 2) ((b1Chain τ hs hs0 hb).curve 1 1) * u 2 0 at h
    rw [b1Chain_index1, b1Chain_index2, b1Chain_curve1,
      coeff_same τ iW (mem_fib_of_ext τ (hseg_mem (t := 1) (by simp))), one_mul] at h
    exact h
  have j2 : u 2 1 = 4 * u 3 0 := by
    have h := hjoin (2 : Fin 3)
    change u 2 1 = (spinCocycle (T1Spin τ)).coeff ((b1Chain τ hs hs0 hb).index 2)
      ((b1Chain τ hs hs0 hb).index 3) ((b1Chain τ hs hs0 hb).curve 2 1) * u 3 0 at h
    rw [b1Chain_index2, b1Chain_index3, b1Chain_curve2, g3_one, coeff_E τ] at h
    exact h
  have js : u 3 1 = I * ((1 / (8 * Real.sqrt s) : ℝ) : ℂ) * u 0 0 := by
    change u (Fin.last 3) 1 = (spinCocycle (T1Spin τ)).coeff
      ((b1Chain τ hs hs0 hb).index (Fin.last 3)) ((b1Chain τ hs hs0 hb).index 0)
      ((b1Chain τ hs hs0 hb).curve (Fin.last 3) 1) * u 0 0 at hseam
    rw [b1Chain_index_last, b1Chain_index0, b1Chain_curve_last, nk1_one_val τ hs,
      coeff_S τ hs hs0] at hseam
    exact hseam
  -- segment 0: `u₀ · ((1−t) + it)` is real of constant sign
  set q : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) + (t : ℂ) * I with hq
  have r0 : ∀ t ∈ Icc (0 : ℝ) 1, (u 0 t * q t).im = 0 ∧ (u 0 t * q t).re ≠ 0 := by
    intro t ht
    have h := p0 t ht
    rw [g1_deriv, g1_vel] at h
    have e : 1 * u 0 t ^ 2 * ((3 / 16 : ℂ) * q t ^ 2) = ((3 / 16 : ℝ) : ℂ) * (u 0 t * q t) ^ 2 := by
      push_cast; ring
    rw [e] at h
    exact real_of_pos_sq (by norm_num) h
  have s0 := pos_mul_of_ne_zero' (g := fun t => (u 0 t * q t).re)
    (by
      refine Complex.continuous_re.comp_continuousOn ((hcont 0).mul ?_)
      exact (Continuous.continuousOn (by simp only [hq]; fun_prop)))
    (fun t ht => (r0 t ht).2)
  simp only [hq] at s0
  have hq0 : ((1 - 0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 1 := by simp
  have hq1 : ((1 - 1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I = I := by simp
  rw [hq0, hq1, mul_one] at s0
  have hA0 : (u 0 0).im = 0 := by
    have := (r0 0 h0).1; simp only [hq, hq0, mul_one] at this; exact this
  have s0' : 0 < (u 0 0).re * (-(u 0 1).im) := by
    have e : (u 0 1 * I).re = -(u 0 1).im := by simp
    rw [e] at s0; exact s0
  -- segment 1: purely imaginary
  have s1 := pos_mul_of_ne_zero' (g := fun t => (u 1 t).im)
    (Complex.continuous_im.comp_continuousOn (hcont 1))
    (fun t ht => by
      have h := p1 t ht
      rw [hseg_deriv] at h
      have hneg : x2' t < 0 := by obtain ⟨a, b⟩ := ht; unfold x2'; nlinarith
      exact (re_im_of_pos' hneg h).2)
  -- segment 2: imaginary part of constant sign
  have s2 := pos_mul_of_ne_zero' (g := fun t => (u 2 t).im)
    (Complex.continuous_im.comp_continuousOn (hcont 2))
    (fun t ht => by
      have h := p2 t ht
      rw [g3_deriv] at h
      refine im_ne_of_re_neg ?_ h
      have : x3' t < 0 := by unfold x3'; nlinarith [sq_nonneg (t - 1 / 2)]
      simpa using this)
  -- segment 3 (neck): purely imaginary
  have s3 := pos_mul_of_ne_zero' (g := fun t => (u 3 t).im)
    (Complex.continuous_im.comp_continuousOn (hcont 3))
    (fun t ht => by
      have h := p3 t ht
      obtain ⟨d, hd, hdd⟩ := nk1_deriv_neg τ hs hs0 hb ht
      rw [hdd] at h
      exact (re_im_of_pos' hd h).2)
  simp only at s1 s2 s3
  -- chase the signs
  rw [← j0] at s1
  rw [j1] at s1
  have hj2 : (u 2 1).im = 4 * (u 3 0).im := by rw [j2]; simp
  have hjs : (u 3 1).im = 1 / (8 * Real.sqrt s) * (u 0 0).re := by
    rw [js]; simp [hA0]
  rw [hj2] at s2
  rw [hjs] at s3
  have he : 0 < 1 / (8 * Real.sqrt s) := by have := Real.sqrt_pos.mpr hs0; positivity
  set A := (u 0 0).re
  set a := (u 0 1).im
  set b' := (u 2 0).im
  set d := (u 3 0).im
  set e := 1 / (8 * Real.sqrt s)
  rcases lt_or_gt_of_ne (show A ≠ 0 by intro h; rw [h] at s0'; simp at s0') with hA | hA
  · have ha : 0 < a := by nlinarith
    have hb' : 0 < b' := by nlinarith
    have hd : 0 < d := by nlinarith
    have : 0 < e * A := by nlinarith
    nlinarith
  · have ha : a < 0 := by nlinarith
    have hb' : b' < 0 := by nlinarith
    have hd : d < 0 := by nlinarith
    have : e * A < 0 := by nlinarith
    nlinarith

include hs hs0 hb in
/-- **The spin quadratic form of Codex's plumbed spin structure vanishes on `b1Loop`.** -/
theorem b1Loop_spinQuadratic :
    ArithCoh.Theta.spinQuadratic (T1Fib τ) (spinCocycle (T1Spin τ))
      (spinData_spinCocycle (T1Spin τ)) (b1Loop τ hs hs0 hb).toImmersedLoop = 0 := by
  rw [spinQuadratic_spinCocycle_eq_one]
  classical
  unfold ArithCoh.Theta.spinQuadraticOf
  rw [if_neg (b1Loop_not_periodic τ hs hs0 hb)]

end Lift

end ArithCoh.Jorgenson.Degeneration.PairZero
