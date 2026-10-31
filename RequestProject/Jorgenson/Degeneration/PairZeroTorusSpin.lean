module

public import RequestProject.Jorgenson.Degeneration.PairZeroTorusArea

/-!
# The spin characteristic of `torusMarkedSpin b hb true true` w.r.t. the A/B loops is `0`

* `torusSpin_sq`: the spin cocycle squares to the canonical cocycle;
* `torusSpinData_const`: **any** isomorphism `h : L ⊗ L ≅ K` (in particular the one chosen by
  `spinQuadratic`) is a nonzero constant on every chart target (it defines a holomorphic form
  `h · dW`, which is `c • dW`);
* `real_ratio_pos`: a continuous `u` on `[0,1]` with `A u(t)² > 0` satisfies `u 1 = λ u 0`, `λ > 0`;
* `TwoSegData.not_spinLiftPeriodic`: if the spin cocycle along the join and the seam multiplies
  to `−1`, no square-root lift is periodic (the lift keeps its sign along each segment);
* `torusALoop_spinQuadratic`, `torusBLoop_spinQuadratic` for `(ε, δ) = (true, true)`: `q = 0`;
* the member-1 field `pairZero_hb₁`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Degeneration.FayBaseTate
open ArithCoh.Jorgenson.ThetaBridge
open scoped ComplexOrder

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

variable (b : ℝ) (hb : 0 < b)

theorem torusSpin_sq (ε δ : Bool) (i j : (torusBaseAtlas b hb).ι) {z : ℂ}
    (hz : z ∈ (transition (torusBaseAtlas b hb).chart i j).source) :
    (spinCocycle (torusMarkedSpin b hb ε δ)).coeff i j z ^ 2 =
      (ArithCoh.Theta.canonicalCocycle _).coeff i j z := by
  change spinLineCoeff (torusMarkedSpin b hb ε δ) i j z ^ 2 = _
  rw [spinLineCoeff_of_mem _ i j hz, ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz,
    (torusMarkedSpin b hb ε δ).square j i (((torusBaseAtlas b hb).chart i).symm z)
      ⟨hz.2, ((torusBaseAtlas b hb).chart i).map_target hz.1⟩,
    ((torusBaseAtlas b hb).chart i).right_inv hz.1]

theorem torusSpinData_transition (ε δ : Bool) {h : (torusBaseAtlas b hb).ι → ℂ → ℂ}
    (hh : (∀ i, DifferentiableOn ℂ (h i) ((torusBaseAtlas b hb).chart i).target ∧
      ∀ z ∈ ((torusBaseAtlas b hb).chart i).target, h i z ≠ 0) ∧
      ∀ i j z, z ∈ (transition (torusBaseAtlas b hb).chart i j).source →
        h i z * (spinCocycle (torusMarkedSpin b hb ε δ)).coeff i j z ^ 2 =
          (ArithCoh.Theta.canonicalCocycle _).coeff i j z *
            h j (transition (torusBaseAtlas b hb).chart i j z))
    (i j : (torusBaseAtlas b hb).ι) {z : ℂ}
    (hz : z ∈ (transition (torusBaseAtlas b hb).chart i j).source) :
    h i z = h j (transition (torusBaseAtlas b hb).chart i j z) := by
  have h1 := hh.2 i j z hz
  rw [torusSpin_sq b hb ε δ i j hz] at h1
  have hK : (ArithCoh.Theta.canonicalCocycle (torusBaseAtlas b hb)).coeff i j z ≠ 0 := by
    rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz]
    have hd : deriv (transition (torusBaseAtlas b hb).chart i j) z =
        chartScale b i / chartScale b j := transition_deriv b hb i j hz
    rw [hd]
    exact div_ne_zero (chartScale_ne_zero b hb i) (chartScale_ne_zero b hb j)
  have := mul_right_cancel₀ hK (h1.trans (mul_comm _ _))
  exact this

open scoped Classical in
/-- The holomorphic form `h · dW` of a spin isomorphism `h`. -/
def spinHForm (ε δ : Bool) (h : (torusBaseAtlas b hb).ι → ℂ → ℂ)
    (hh : (∀ i, DifferentiableOn ℂ (h i) ((torusBaseAtlas b hb).chart i).target ∧
      ∀ z ∈ ((torusBaseAtlas b hb).chart i).target, h i z ≠ 0) ∧
      ∀ i j z, z ∈ (transition (torusBaseAtlas b hb).chart i j).source →
        h i z * (spinCocycle (torusMarkedSpin b hb ε δ)).coeff i j z ^ 2 =
          (ArithCoh.Theta.canonicalCocycle _).coeff i j z *
            h j (transition (torusBaseAtlas b hb).chart i j z)) :
    ArithCoh.Theta.holForms (torusBaseAtlas b hb) :=
  ⟨fun i z => if z ∈ ((torusBaseAtlas b hb).chart i).target then h i z * chartScale b i else 0, by
    refine ⟨fun i => ((hh.1 i).1.mul_const (chartScale b i)).congr (fun z hz => if_pos hz),
      fun i z hz => if_neg hz, fun i j z hz => ?_⟩
    have hzj : transition (torusBaseAtlas b hb).chart i j z ∈
        ((torusBaseAtlas b hb).chart j).target :=
      ((torusBaseAtlas b hb).chart j).map_source hz.2
    simp only
    rw [if_pos (show z ∈ ((torusBaseAtlas b hb).chart i).target from hz.1), if_pos hzj,
      ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz,
      torusSpinData_transition b hb ε δ hh i j hz]
    have hd : deriv (transition (torusBaseAtlas b hb).chart i j) z =
        chartScale b i / chartScale b j := transition_deriv b hb i j hz
    rw [hd]
    have := chartScale_ne_zero b hb j
    field_simp⟩

/-- **Every spin isomorphism `h` is a nonzero constant on the chart targets.** -/
theorem torusSpinData_const (ε δ : Bool) {h : (torusBaseAtlas b hb).ι → ℂ → ℂ}
    (hh : (∀ i, DifferentiableOn ℂ (h i) ((torusBaseAtlas b hb).chart i).target ∧
      ∀ z ∈ ((torusBaseAtlas b hb).chart i).target, h i z ≠ 0) ∧
      ∀ i j z, z ∈ (transition (torusBaseAtlas b hb).chart i j).source →
        h i z * (spinCocycle (torusMarkedSpin b hb ε δ)).coeff i j z ^ 2 =
          (ArithCoh.Theta.canonicalCocycle _).coeff i j z *
            h j (transition (torusBaseAtlas b hb).chart i j z)) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ i, ∀ z ∈ ((torusBaseAtlas b hb).chart i).target, h i z = C := by
  classical
  set f := spinHForm b hb ε δ h hh
  set C := torusFormConst b hb f
  have hval : ∀ i, ∀ z ∈ ((torusBaseAtlas b hb).chart i).target, h i z = C := by
    intro i z hz
    have h1 := congrArg (fun w : ArithCoh.Theta.holForms (torusBaseAtlas b hb) => w.1 i z)
      (torus_holForm_eq_smul b hb f)
    simp only at h1
    change (if z ∈ ((torusBaseAtlas b hb).chart i).target then h i z * chartScale b i else 0) =
      C * (torusDW b hb).1 i z at h1
    rw [if_pos hz, torusDW_apply b hb hz] at h1
    exact mul_right_cancel₀ (chartScale_ne_zero b hb i) h1
  refine ⟨C, ?_, hval⟩
  have hz : (0 : ℂ) ∈ ((torusBaseAtlas b hb).chart markedFirst).target :=
    (torusBase b hb).first_disk (Metric.mem_closedBall_self zero_le_one)
  rw [← hval _ _ hz]
  exact (hh.1 _).2 _ hz

/-! ### The sign of a square-root lift along a segment -/

theorem real_of_sq_pos {g : ℂ} (hg : 0 < g ^ 2) : g.im = 0 ∧ g.re ≠ 0 := by
  rw [Complex.lt_def] at hg
  simp only [zero_re, zero_im, sq, mul_re, mul_im] at hg
  have hxy : g.re * g.im = 0 := by linarith [hg.2]
  rcases mul_eq_zero.mp hxy with h | h
  · rw [h] at hg; nlinarith [hg.1, sq_nonneg g.im]
  · exact ⟨h, fun h' => by rw [h, h'] at hg; norm_num at hg⟩

/-- A continuous `u` on `[0,1]` with `0 < A u(t)²` keeps its direction: `u 1 = λ u 0`, `λ > 0`. -/
theorem real_ratio_pos {u : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1)) {A : ℂ}
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < A * u t ^ 2) :
    u 0 ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ u 1 = l * u 0 := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, u t ≠ 0 := by
    intro t ht h
    have := hpos t ht
    rw [h] at this
    simp at this
  have hA : A ≠ 0 := by
    intro h; have := hpos 0 h0m; rw [h] at this; simp at this
  set g : ℝ → ℂ := fun t => u t / u 0
  have hgsq : ∀ t ∈ Icc (0 : ℝ) 1, 0 < g t ^ 2 := by
    intro t ht
    have e : g t ^ 2 = (A * u t ^ 2) / (A * u 0 ^ 2) := by
      simp only [g]
      have := hne 0 h0m
      field_simp
    rw [e]
    have h1 := hpos t ht
    have h2 := hpos 0 h0m
    rw [Complex.lt_def] at h1 h2 ⊢
    simp only [zero_re, zero_im] at h1 h2 ⊢
    set p := A * u t ^ 2
    set q := A * u 0 ^ 2
    have hp : p = (p.re : ℂ) := Complex.ext rfl (by simp [← h1.2])
    have hq : q = (q.re : ℂ) := Complex.ext rfl (by simp [← h2.2])
    rw [hp, hq, ← Complex.ofReal_div]
    simp only [ofReal_re, ofReal_im, and_true]
    exact div_pos h1.1 h2.1
  have hgc : ContinuousOn (fun t => (g t).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn (hu.div_const _)
  have hg0 : (g 0).re = 1 := by simp [g, div_self (hne 0 h0m)]
  have hg1 : 0 < (g 1).re := by
    by_contra hcon
    push_neg at hcon
    have hivt := intermediate_value_Icc' (zero_le_one' ℝ) hgc
    obtain ⟨t, ht, ht0⟩ := hivt ⟨hcon, by rw [hg0]; exact zero_le_one⟩
    exact (real_of_sq_pos (hgsq t ht)).2 ht0
  refine ⟨hne 0 h0m, (g 1).re, hg1, ?_⟩
  have him := (real_of_sq_pos (hgsq 1 h1m)).1
  have : g 1 = ((g 1).re : ℂ) := Complex.ext rfl (by simp [him])
  rw [← this]
  simp only [g]
  field_simp [hne 0 h0m]

namespace TwoSegData

variable {b hb} (T : TwoSegData b hb)

/-- **No periodic square-root lift** when the spin cocycle along join and seam multiplies to
`−1`, for any spin isomorphism that is a nonzero constant on the chart targets. -/
theorem not_spinLiftPeriodic (c : ArithCoh.Theta.LineCocycle (torusBaseAtlas b hb))
    {h : (torusBaseAtlas b hb).ι → ℂ → ℂ} {C : ℂ} (hC : C ≠ 0)
    (hconst : ∀ i, ∀ z ∈ ((torusBaseAtlas b hb).chart i).target, h i z = C)
    (hc : c.coeff (T.idx 0) (T.idx 1) (T.crv 0 1) * c.coeff (T.idx 1) (T.idx 0) (T.crv 1 1) = -1) :
    ¬ ArithCoh.Theta.SpinLiftPeriodic _ c h T.immersed := by
  rintro ⟨u, hcont, hpos, hjoin, hseam⟩
  have hk : ∀ k : Fin 2, u k 0 ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ u k 1 = l * u k 0 := by
    intro k
    refine real_ratio_pos (hcont k) (A := C * T.D) fun t ht => ?_
    have := hpos k t ht
    change 0 < h (T.idx k) (T.crv k t) * u k t ^ 2 * deriv (T.crv k) t at this
    rw [hconst _ _ (T.crv_mem k (by rw [uIcc_of_le zero_le_one]; exact ht)), T.crv_deriv] at this
    convert this using 1
    ring
  obtain ⟨hu0, l₀, hl₀, h0⟩ := hk 0
  obtain ⟨hu1, l₁, hl₁, h1⟩ := hk 1
  have hj := hjoin (0 : Fin 1)
  change u 0 1 = c.coeff (T.idx 0) (T.idx 1) (T.crv 0 1) * u 1 0 at hj
  change u 1 1 = c.coeff (T.idx 1) (T.idx 0) (T.crv 1 1) * u 0 0 at hseam
  rw [h0] at hj
  rw [h1] at hseam
  have key : ((l₀ * l₁ : ℝ) : ℂ) * u 0 0 = -u 0 0 := by
    have e1 : (l₁ : ℂ) * (l₀ * u 0 0) = (l₁ : ℂ) * (c.coeff (T.idx 0) (T.idx 1) (T.crv 0 1) * u 1 0) := by
      rw [hj]
    have e2 : (l₁ : ℂ) * u 1 0 = c.coeff (T.idx 1) (T.idx 0) (T.crv 1 1) * u 0 0 := hseam
    calc ((l₀ * l₁ : ℝ) : ℂ) * u 0 0 = (l₁ : ℂ) * (l₀ * u 0 0) := by push_cast; ring
      _ = c.coeff (T.idx 0) (T.idx 1) (T.crv 0 1) * ((l₁ : ℂ) * u 1 0) := by rw [e1]; ring
      _ = c.coeff (T.idx 0) (T.idx 1) (T.crv 0 1) * c.coeff (T.idx 1) (T.idx 0) (T.crv 1 1) *
            u 0 0 := by rw [e2]; ring
      _ = -u 0 0 := by rw [hc]; ring
  have : (((l₀ * l₁ : ℝ) : ℂ) + 1) * u 0 0 = 0 := by linear_combination key
  rcases mul_eq_zero.mp this with h | h
  · have := congrArg Complex.re h
    simp at this
    nlinarith [mul_pos hl₀ hl₁]
  · exact hu0 h

/-- The flat coordinates of a projected point read in a flat chart. -/
theorem lift_proj {k : Bool × Bool} {W : ℂ} (hW : W ∈ (torusChart 0 b hb k).target) :
    lift k (proj b hb W) = (W.re, W.im / b) := by
  have h1 : torusChart 0 b hb k (proj b hb W) = W := by
    rw [← torusChart_symm_eq_proj b hb k]
    exact (torusChart 0 b hb k).right_inv hW
  have h2 : torusChart 0 b hb k (proj b hb W) = coordHomeo 0 b hb (lift k (proj b hb W)) := rfl
  rw [h2] at h1
  calc lift k (proj b hb W) = (coordHomeo 0 b hb).symm (coordHomeo 0 b hb (lift k (proj b hb W))) :=
        ((coordHomeo 0 b hb).symm_apply_apply _).symm
    _ = (coordHomeo 0 b hb).symm W := by rw [h1]
    _ = _ := coordHomeo_symm_eq b hb W

/-- The spin cocycle of `torusMarkedSpin b hb ε δ` at the join and the seam of the loop. -/
theorem spin_join_seam (ε δ : Bool) :
    (spinCocycle (torusMarkedSpin b hb ε δ)).coeff (T.idx 0) (T.idx 1) (T.crv 0 1) *
      (spinCocycle (torusMarkedSpin b hb ε δ)).coeff (T.idx 1) (T.idx 0) (T.crv 1 1) =
        charExp ε δ ((2 * T.D).re, (2 * T.D).im / b) := by
  have hsj : T.crv 0 1 ∈ (transition (torusBaseAtlas b hb).chart (T.idx 0) (T.idx 1)).source := by
    refine ⟨T.crv_mem 0 (by simp), show ((torusBaseAtlas b hb).chart (T.idx 0)).symm
      (T.crv 0 1) ∈ ((torusBaseAtlas b hb).chart (T.idx 1)).source from ?_⟩
    have h1 := T.chain.join 0
    change ((torusBaseAtlas b hb).chart (T.idx 0)).symm (T.crv 0 1) =
      ((torusBaseAtlas b hb).chart (T.idx 1)).symm (T.crv 1 0) at h1
    rw [h1]
    exact ((torusBaseAtlas b hb).chart (T.idx 1)).map_target (T.crv_mem 1 (by simp))
  have hss : T.crv 1 1 ∈ (transition (torusBaseAtlas b hb).chart (T.idx 1) (T.idx 0)).source := by
    refine ⟨T.crv_mem 1 (by simp), show ((torusBaseAtlas b hb).chart (T.idx 1)).symm
      (T.crv 1 1) ∈ ((torusBaseAtlas b hb).chart (T.idx 0)).source from ?_⟩
    have h1 := T.chain_closed
    change ((torusBaseAtlas b hb).chart (T.idx 1)).symm (T.crv 1 1) =
      ((torusBaseAtlas b hb).chart (T.idx 0)).symm (T.crv 0 0) at h1
    rw [h1]
    exact ((torusBaseAtlas b hb).chart (T.idx 0)).map_target (T.crv_mem 0 (by simp))
  change spinLineCoeff _ _ _ _ * spinLineCoeff _ _ _ _ = _
  rw [spinLineCoeff_of_mem _ _ _ hsj, spinLineCoeff_of_mem _ _ _ hss, torusMarkedSpin_change,
    torusMarkedSpin_change]
  rw [T.symm_crv, T.symm_crv]
  simp only [idx, Matrix.cons_val_zero, Matrix.cons_val_one, flatIdx, chartRootT, div_one,
    one_mul]
  have m01 : T.crv 0 1 ∈ (torusChart 0 b hb T.k₀).target := T.crv_mem 0 (by simp)
  have m10 : T.crv 1 0 ∈ (torusChart 0 b hb T.k₁).target := T.crv_mem 1 (by simp)
  have m11 : T.crv 1 1 ∈ (torusChart 0 b hb T.k₁).target := T.crv_mem 1 (by simp)
  have m00 : T.crv 0 0 ∈ (torusChart 0 b hb T.k₀).target := T.crv_mem 0 (by simp)
  have e10 : T.crv 1 0 = T.crv 0 1 := by rw [T.crv_eq, T.crv_eq]; norm_num
  have p11 : proj b hb (T.crv 1 1) = proj b hb (T.crv 0 0) := by
    rw [T.crv_eq, T.crv_eq]
    have : T.W + ((((1 : Fin 2) : ℕ) : ℝ) + 1 : ℝ) * T.D = T.W + 2 * T.D := by norm_num
    rw [this]
    norm_num
    exact proj_add_lat b hb T.W T.period
  rw [e10] at m10
  rw [lift_proj m01, lift_proj m10]
  conv_lhs => rw [show lift T.k₀ (proj b hb (T.crv 1 1)) = lift T.k₀ (proj b hb (T.crv 0 0)) by
    rw [p11]]
  rw [lift_proj m11, lift_proj m00, sub_self, charExp_mul]
  congr 1
  rw [T.crv_eq, T.crv_eq]
  apply Prod.ext <;> norm_num <;> ring

end TwoSegData

theorem charExp_true_one : charExp true true (1, 0) = -1 := by
  simp [charExp, bit, Complex.exp_pi_mul_I]

theorem charExp_true_two : charExp true true (0, 1) = -1 := by
  simp [charExp, bit, Complex.exp_pi_mul_I]

theorem torusAData_join_seam :
    (spinCocycle (torusMarkedSpin b hb true true)).coeff ((torusAData b hb).idx 0)
        ((torusAData b hb).idx 1) ((torusAData b hb).crv 0 1) *
      (spinCocycle (torusMarkedSpin b hb true true)).coeff ((torusAData b hb).idx 1)
        ((torusAData b hb).idx 0) ((torusAData b hb).crv 1 1) = -1 := by
  rw [TwoSegData.spin_join_seam]
  convert charExp_true_one using 2
  simp [torusAData]

theorem torusBData_join_seam :
    (spinCocycle (torusMarkedSpin b hb true true)).coeff ((torusBData b hb).idx 0)
        ((torusBData b hb).idx 1) ((torusBData b hb).crv 0 1) *
      (spinCocycle (torusMarkedSpin b hb true true)).coeff ((torusBData b hb).idx 1)
        ((torusBData b hb).idx 0) ((torusBData b hb).crv 1 1) = -1 := by
  rw [TwoSegData.spin_join_seam]
  convert charExp_true_two using 2
  simp [torusBData]
  field_simp

theorem spinQuadratic_eq_zero (T : TwoSegData b hb)
    (hT : (spinCocycle (torusMarkedSpin b hb true true)).coeff (T.idx 0) (T.idx 1) (T.crv 0 1) *
      (spinCocycle (torusMarkedSpin b hb true true)).coeff (T.idx 1) (T.idx 0) (T.crv 1 1) = -1) :
    ArithCoh.Theta.spinQuadratic _ (spinCocycle (torusMarkedSpin b hb true true))
      (spinData_spinCocycle (torusMarkedSpin b hb true true)) T.loop.toImmersedLoop = 0 := by
  classical
  unfold ArithCoh.Theta.spinQuadratic ArithCoh.Theta.spinQuadraticOf
  have hspec := (spinData_spinCocycle (torusMarkedSpin b hb true true)).choose_spec
  obtain ⟨C, hC, hconst⟩ := torusSpinData_const b hb true true hspec
  exact if_neg (T.not_spinLiftPeriodic _ hC hconst hT)

/-- **`q(a) = 0`** for the even spin structure `(true, true)`. -/
theorem torusALoop_spinQuadratic :
    ArithCoh.Theta.spinQuadratic _ (spinCocycle (torusMarkedSpin b hb true true))
      (spinData_spinCocycle (torusMarkedSpin b hb true true)) (torusALoop b hb).toImmersedLoop = 0 :=
  spinQuadratic_eq_zero b hb _ (torusAData_join_seam b hb)

/-- **`q(b) = 0`** for the even spin structure `(true, true)`. -/
theorem torusBLoop_spinQuadratic :
    ArithCoh.Theta.spinQuadratic _ (spinCocycle (torusMarkedSpin b hb true true))
      (spinData_spinCocycle (torusMarkedSpin b hb true true)) (torusBLoop b hb).toImmersedLoop = 0 :=
  spinQuadratic_eq_zero b hb _ (torusBData_join_seam b hb)

end ArithCoh.Jorgenson.Degeneration.PairZero
