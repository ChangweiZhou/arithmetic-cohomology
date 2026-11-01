module

public import RequestProject.Jorgenson.Degeneration.PairTowerTorus
public import RequestProject.Jorgenson.Degeneration.FayBaseTateChains

/-!
# Flat differentials and the A-, B- and crossing chains on the extended torus atlas

On the extended torus atlas `torusAtlasR b hb d` (six charts of `torusBaseAtlas` and `2d`
reserved charts, `PairTowerTorus`) we fix one **marked pair** `M : PairSpec b hb d`: two charts
`M.e₁, M.e₂` of `torusAtlasR` which are the marked charts `z = (W - pₖ)/ε` around
`p₁ = 1/2 + ih`, `p₂ = 1 + ih` (`M.h` the common height), packaged as base charts `M.B`.
Both the old marked pair (`h = 3b/4`) and every reserved pair (`h = h_k`) are instances
(`TowerTorusBaseSeeds`).

* `flatDifferentialR`: a `Λ`-periodic function holomorphic on the preimage of an open set `U`
  is a holomorphic differential `f(W) dW` on `openAtlas (torusAtlasR b hb d) U`;
* `mem_extQ_of_far`: a point at flat distance `> ε/4` from `p₁ + Λ` and `p₂ + Λ` lies in the
  exterior of `M.B`;
* `segChainQ`: chains of straight segments in the four flat charts, `segChainQ_integral`;
* `aChainQ` (`Im W = b/8`), `bChainQ` (`Re W = 1/4`, `Im W : b/8 → 9b/8`), closed, with their
  integrals as edge integrals, and the crossing arc `crossingArcQ M r`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex intervalIntegral
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.FayBaseTate
open ArithCoh.Jorgenson.Degeneration.PairTower

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerTorusBase

variable (b : ℝ) (hb : 0 < b) (d : ℕ)

/-! ### Flat differentials on open subsets of the extended atlas -/

theorem openAtlasR_target {U : TopologicalSpace.Opens FlatTorus} (hU : Nonempty U)
    {i : IdxR d} {z : ℂ} (hz : z ∈ ((openAtlas (torusAtlasR b hb d) U hU).chart i).target) :
    z ∈ (chartR b hb d i).target ∧ proj b hb (flatR b d i z) ∈ U := by
  have h1 : z ∈ (chartR b hb d i).target :=
    (chartR b hb d i).subtypeRestr_target_subset hU hz
  refine ⟨h1, ?_⟩
  have h2 := OpenPartialHomeomorph.subtypeRestr_symm_apply (chartR b hb d i) hU hz
  rw [← chartR_symm, ← h2]
  exact ((((openAtlas (torusAtlasR b hb d) U hU).chart i).symm z)).2

theorem openAtlasR_transition {U : TopologicalSpace.Opens FlatTorus} (hU : Nonempty U)
    {i j : IdxR d} {z : ℂ}
    (hz : z ∈ (transition (openAtlas (torusAtlasR b hb d) U hU).chart i j).source) :
    z ∈ (transition (chartR b hb d) i j).source ∧ proj b hb (flatR b d i z) ∈ U ∧
      (transition (openAtlas (torusAtlasR b hb d) U hU).chart i j : ℂ → ℂ) =ᶠ[𝓝 z]
        transition (chartR b hb d) i j := by
  let T := transition (chartR b hb d) i j
  let R := transition (openAtlas (torusAtlasR b hb d) U hU).chart i j
  let V := (chartR b hb d i).target ∩ (chartR b hb d i).symm ⁻¹' (U : Set FlatTorus)
  have heq : R ≈ T.restr V :=
    (chartR b hb d i).subtypeRestr_symm_trans_subtypeRestr hU (chartR b hb d j)
  have hr : z ∈ (T.restr V).source := by rw [← heq.1]; exact hz
  rw [OpenPartialHomeomorph.restr_source] at hr
  have hV : z ∈ V := interior_subset hr.2
  refine ⟨hr.1, ?_, ?_⟩
  · have := hV.2
    simp only [mem_preimage, chartR_symm] at this
    exact this
  · filter_upwards [R.open_source.mem_nhds hz] with w hw
    exact heq.2 hw

/-- **A periodic function, holomorphic on the preimage of `U`, gives the differential
`f(W) dW` on `U`** (extended atlas). -/
def flatDifferentialR {U : TopologicalSpace.Opens FlatTorus} (hU : Nonempty U) (f : ℂ → ℂ)
    (hhol : DifferentiableOn ℂ f {W | proj b hb W ∈ U})
    (hper : ∀ W l, proj b hb W ∈ U → l ∈ (lat b hb).lattice → f (W + l) = f W) :
    Differential (openAtlas (torusAtlasR b hb d) U hU) ℂ := by
  refine ⟨fun i z => scaleR b d i * f (flatR b d i z), ?_, ?_⟩
  · intro i
    apply DifferentiableOn.const_mul
    refine hhol.comp (by unfold flatR; fun_prop) ?_
    intro z hz
    exact (openAtlasR_target b hb d hU hz).2
  · intro i j z hz
    obtain ⟨hT, hU', hev⟩ := openAtlasR_transition b hb d hU hz
    change scaleR b d i * f (flatR b d i z) = deriv _ z • (scaleR b d j * f (flatR b d j _))
    rw [hev.deriv_eq, hev.self_of_nhds, transitionR_deriv b hb d i j hT, smul_eq_mul]
    have hl := transitionR_sub_mem b hb d i j hT
    have hf : f (flatR b d j (transition (chartR b hb d) i j z)) = f (flatR b d i z) := by
      rw [show flatR b d j (transition (chartR b hb d) i j z) =
        flatR b d i z + (flatR b d j (transition (chartR b hb d) i j z) - flatR b d i z) by ring]
      exact hper _ _ hU' hl
    rw [hf]
    have hs := scaleR_ne_zero b hb d j
    field_simp

@[simp] theorem coefficient_flatDifferentialR {U : TopologicalSpace.Opens FlatTorus}
    (hU : Nonempty U) (f : ℂ → ℂ) (hhol) (hper) (i : IdxR d) (z : ℂ) :
    coefficient (flatDifferentialR b hb d hU f hhol hper) i z = scaleR b d i * f (flatR b d i z) :=
  rfl

@[simp] theorem flatR_flat (k : Bool × Bool) (z : ℂ) :
    flatR b d (.inl (.inl k)) z = z := by
  simp [flatR, shiftR, scaleR, chartShift, chartScale]

@[simp] theorem scaleR_flat (k : Bool × Bool) : scaleR b d (.inl (.inl k)) = 1 := rfl

/-! ### Marked pairs of the extended atlas -/

/-- The marked points at height `h`. -/
def mp₁ (h : ℝ) : ℂ := 1 / 2 + (h : ℂ) * I
def mp₂ (h : ℝ) : ℂ := 1 + (h : ℂ) * I

@[simp] theorem mp₁_re (h : ℝ) : (mp₁ h).re = 1 / 2 := by simp [mp₁]
@[simp] theorem mp₁_im (h : ℝ) : (mp₁ h).im = h := by simp [mp₁]
@[simp] theorem mp₂_re (h : ℝ) : (mp₂ h).re = 1 := by simp [mp₂]
@[simp] theorem mp₂_im (h : ℝ) : (mp₂ h).im = h := by simp [mp₂]

/-- **A marked pair of the extended atlas**: two charts which are the marked charts
`z = (W - pₖ)/ε` around `p₁ = 1/2 + ih`, `p₂ = 1 + ih`, with `h` away from the A-line
`Im W = b/8` and the marked disks inside the flat charts `(·, c)`. -/
structure PairSpec where
  h : ℝ
  c : Bool
  e₁ : IdxR d
  e₂ : IdxR d
  B : BaseCharts FlatTorus
  first_eq : B.first = chartR b hb d e₁
  second_eq : B.second = chartR b hb d e₂
  shift₁ : shiftR b d e₁ = mp₁ h
  shift₂ : shiftR b d e₂ = mp₂ h
  scale₁ : scaleR b d e₁ = eps b
  scale₂ : scaleR b d e₂ = eps b
  lo : b / 8 + eps b ≤ h
  hi : h ≤ b / 8 + b - eps b
  clo : offset c * b + 2 * eps b ≤ h
  chi : h + 2 * eps b ≤ (offset c + 1) * b

variable {b hb d}
variable (M : PairSpec b hb d)

namespace PairSpec

def p₁ : ℂ := mp₁ M.h
def p₂ : ℂ := mp₂ M.h

theorem flat₁ (z : ℂ) : flatR b d M.e₁ z = M.p₁ + eps b * z := by
  rw [flatR, M.shift₁, M.scale₁]; rfl

theorem flat₂ (z : ℂ) : flatR b d M.e₂ z = M.p₂ + eps b * z := by
  rw [flatR, M.shift₂, M.scale₂]; rfl

theorem first_symm (u : ℂ) : M.B.first.symm u = proj b hb (M.p₁ + eps b * u) := by
  rw [M.first_eq, chartR_symm, M.flat₁]

theorem second_symm (u : ℂ) : M.B.second.symm u = proj b hb (M.p₂ + eps b * u) := by
  rw [M.second_eq, chartR_symm, M.flat₂]

@[simp] theorem p₁_re : M.p₁.re = 1 / 2 := by simp [p₁]
@[simp] theorem p₁_im : M.p₁.im = M.h := by simp [p₁]
@[simp] theorem p₂_re : M.p₂.re = 1 := by simp [p₂]
@[simp] theorem p₂_im : M.p₂.im = M.h := by simp [p₂]

theorem p₁_sub_p₂ : M.p₁ - M.p₂ = -(1 / 2) := by simp only [p₁, p₂, mp₁, mp₂]; ring

end PairSpec

/-- The exterior of a marked pair. -/
abbrev extQ : TopologicalSpace.Opens FlatTorus := M.B.exterior

/-- The extended atlas restricted to the exterior of a marked pair. -/
abbrev extAtlasQ : FiniteHolAtlas (extQ M) :=
  openAtlas (torusAtlasR b hb d) M.B.exterior M.B.exterior_nonempty

/-! ### Exterior criteria -/

/-- **Exterior criterion.** -/
theorem mem_extQ_of_far {W : ℂ}
    (h₁ : ∀ l ∈ (lat b hb).lattice, eps b / 4 < ‖W - M.p₁ - l‖)
    (h₂ : ∀ l ∈ (lat b hb).lattice, eps b / 4 < ‖W - M.p₂ - l‖) :
    proj b hb W ∈ extQ M := by
  rintro (⟨u, hu, he⟩ | ⟨u, hu, he⟩)
  · rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [M.first_symm] at he
    obtain ⟨l, hl, hn⟩ := mem_deleted_iff_aux b hb ⟨u, hu, he.symm⟩
    exact absurd (h₁ l hl) (not_lt.mpr hn)
  · rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [M.second_symm] at he
    obtain ⟨l, hl, hn⟩ := mem_deleted_iff_aux b hb ⟨u, hu, he.symm⟩
    exact absurd (h₂ l hl) (not_lt.mpr hn)

/-- No exterior point is congruent to a point of a deleted disk. -/
theorem notMem_lat_firstQ {W u : ℂ} (hW : proj b hb W ∈ extQ M) (hu : ‖u‖ ≤ 1 / 4) :
    W - (M.p₁ + eps b * u) ∉ (lat b hb).lattice := by
  intro h
  apply hW
  left
  refine ⟨u, by simpa using hu, ?_⟩
  rw [M.first_symm]
  exact (proj_eq_proj_iff b hb).mpr h

theorem notMem_lat_secondQ {W u : ℂ} (hW : proj b hb W ∈ extQ M) (hu : ‖u‖ ≤ 1 / 4) :
    W - (M.p₂ + eps b * u) ∉ (lat b hb).lattice := by
  intro h
  apply hW
  right
  refine ⟨u, by simpa using hu, ?_⟩
  rw [M.second_symm]
  exact (proj_eq_proj_iff b hb).mpr h

theorem mem_extQ_of_re {W : ℂ} {δ₁ δ₂ : ℝ} (hδ₁ : eps b / 4 < δ₁) (hδ₂ : eps b / 4 < δ₂)
    (k₁ k₂ : ℤ) (h11 : k₁ + δ₁ ≤ W.re - 1 / 2) (h12 : W.re - 1 / 2 ≤ k₁ + 1 - δ₁)
    (h21 : k₂ + δ₂ ≤ W.re - 1) (h22 : W.re - 1 ≤ k₂ + 1 - δ₂) : proj b hb W ∈ extQ M := by
  apply mem_extQ_of_far M
  · intro l hl
    exact hδ₁.trans_le (far_of_re b hb k₁ (by simpa using h11) (by simpa using h12) l hl)
  · intro l hl
    exact hδ₂.trans_le (far_of_re b hb k₂ (by simpa using h21) (by simpa using h22) l hl)

theorem mem_extQ_of_im {W : ℂ} {δ : ℝ} (hδ : eps b / 4 < δ * b) (k : ℤ)
    (h1 : k * b + δ * b ≤ W.im - M.h) (h2 : W.im - M.h ≤ k * b + b - δ * b) :
    proj b hb W ∈ extQ M := by
  apply mem_extQ_of_far M
  · intro l hl
    exact hδ.trans_le (far_of_im b hb k (by simpa using h1) (by simpa using h2) l hl)
  · intro l hl
    exact hδ.trans_le (far_of_im b hb k (by simpa using h1) (by simpa using h2) l hl)

/-! ### Segment chains in the flat charts -/

theorem openAtlasQ_mem_target {i : IdxR d} {z : ℂ} (hz : z ∈ (chartR b hb d i).target)
    (hU : proj b hb (flatR b d i z) ∈ extQ M) : z ∈ ((extAtlasQ M).chart i).target := by
  have hs : (chartR b hb d i).symm z ∈ (extQ M : Set FlatTorus) := by
    rw [chartR_symm]; exact hU
  have := (chartR b hb d i).map_subtype_source (s := extQ M)
    M.B.exterior_nonempty (x := ⟨_, hs⟩) ((chartR b hb d i).map_target hz)
  simpa [(chartR b hb d i).right_inv hz] using this

theorem extAtlasQ_symm_val (i : IdxR d) {z : ℂ} (hz : z ∈ ((extAtlasQ M).chart i).target) :
    (((extAtlasQ M).chart i).symm z : FlatTorus) = proj b hb (flatR b d i z) := by
  rw [← chartR_symm]
  exact OpenPartialHomeomorph.subtypeRestr_symm_apply (chartR b hb d i) _ hz

/-- Hypotheses for a straight segment in flat chart `k` lying in the exterior. -/
def SegOKQ (k : Bool × Bool) (W D : ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, seg W D t ∈ (torusChart 0 b hb k).target ∧ proj b hb (seg W D t) ∈ extQ M

theorem segOK_mem {k : Bool × Bool} {W D : ℂ} (hok : SegOKQ M k W D) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    seg W D t ∈ ((extAtlasQ M).chart (.inl (.inl k))).target := by
  obtain ⟨h1, h2⟩ := hok t ht
  exact openAtlasQ_mem_target M (i := .inl (.inl k)) h1 (by simpa using h2)

/-- **A chain of straight segments in flat charts.** -/
def segChainQ (n : ℕ) (idx : Fin (n + 1) → Bool × Bool) (W D : Fin (n + 1) → ℂ)
    (hok : ∀ k, SegOKQ M (idx k) (W k) (D k))
    (hjoin : ∀ k : Fin n, proj b hb (W k.castSucc + D k.castSucc) = proj b hb (W k.succ)) :
    ChartChain (extAtlasQ M) n where
  index k := .inl (.inl (idx k))
  curve k := seg (W k) (D k)
  smooth k := seg_contDiff _ _
  mem k t ht := by
    rw [uIcc_of_le zero_le_one] at ht
    exact segOK_mem M (hok k) ht
  join k := by
    apply Subtype.ext
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [extAtlasQ_symm_val M (.inl (.inl (idx k.castSucc))) (segOK_mem M (hok k.castSucc) h1),
      extAtlasQ_symm_val M (.inl (.inl (idx k.succ))) (segOK_mem M (hok k.succ) h0)]
    simpa [seg] using hjoin k

theorem segChainQ_start (n : ℕ) (idx W D hok hjoin) :
    ((segChainQ M n idx W D hok hjoin).start : FlatTorus) = proj b hb (W 0) := by
  change (((extAtlasQ M).chart (Sum.inl (Sum.inl (idx 0)) : IdxR d)).symm
    (seg (W 0) (D 0) 0) : FlatTorus) = _
  rw [extAtlasQ_symm_val M _ (segOK_mem M (hok 0) ⟨le_rfl, zero_le_one⟩)]
  simp [seg]

theorem segChainQ_finish (n : ℕ) (idx W D hok hjoin) :
    ((segChainQ M n idx W D hok hjoin).finish : FlatTorus) =
      proj b hb (W (Fin.last n) + D (Fin.last n)) := by
  change (((extAtlasQ M).chart (Sum.inl (Sum.inl (idx (Fin.last n))) : IdxR d)).symm
    (seg (W (Fin.last n)) (D (Fin.last n)) 1) : FlatTorus) = _
  rw [extAtlasQ_symm_val M _ (segOK_mem M (hok (Fin.last n)) ⟨zero_le_one, le_rfl⟩)]
  simp [seg]

/-- **Integral of a flat differential along a segment chain.** -/
theorem segChainQ_integral (n : ℕ) (idx W D hok hjoin) (f : ℂ → ℂ) (hhol hper) :
    (segChainQ M n idx W D hok hjoin).integral
        (flatDifferentialR b hb d M.B.exterior_nonempty f hhol hper) =
      ∑ k, ∫ t in (0 : ℝ)..1, D k * f (W k + (t : ℂ) * D k) := by
  unfold ChartChain.integral
  apply Finset.sum_congr rfl
  intro k _
  unfold period
  apply integral_congr
  intro t _
  change deriv (seg (W k) (D k)) t • coefficient
    (flatDifferentialR b hb d M.B.exterior_nonempty f hhol hper)
    (Sum.inl (Sum.inl (idx k)) : IdxR d) (seg (W k) (D k) t) = _
  rw [(seg_hasDerivAt _ _ t).deriv, coefficient_flatDifferentialR, smul_eq_mul]
  simp [seg]

/-! ### The A-cycle `Im W = b/8` -/

def aIdxQ : Fin 2 → Bool × Bool := ![(false, false), (true, false)]
def aWQ (b : ℝ) : Fin 2 → ℂ :=
  ![((1 / 4 : ℝ) : ℂ) + ((b / 8 : ℝ) : ℂ) * I, ((3 / 4 : ℝ) : ℂ) + ((b / 8 : ℝ) : ℂ) * I]
def aDQ : Fin 2 → ℂ := ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]

include hb in
theorem eps_div_four_lt : eps b / 4 < eps b := by have := eps_pos b hb; linarith

/-- Points at height `b/8 (mod b)` lie in the exterior. -/
theorem mem_extQ_aLine {W : ℂ} (hW : W.im = b / 8) : proj b hb W ∈ extQ M := by
  have hep := eps_pos b hb
  have hlo := M.lo
  have hhi := M.hi
  apply mem_extQ_of_im M (δ := eps b / b) (by rw [div_mul_cancel₀ _ hb.ne']; linarith) (-1) <;>
    rw [div_mul_cancel₀ _ hb.ne', hW] <;> push_cast <;> linarith

theorem aChainQ_ok (k : Fin 2) : SegOKQ M (aIdxQ k) (aWQ b k) (aDQ k) := by
  intro t ht
  obtain ⟨t0, t1⟩ := ht
  refine ⟨?_, mem_extQ_aLine M (by fin_cases k <;> simp [aWQ, aDQ, seg_im])⟩
  rw [mem_torusChart_target' b hb]
  fin_cases k <;> simp [aIdxQ, aWQ, aDQ, seg_re, seg_im, offset] <;> and_intros <;> nlinarith

/-- **The closed A-cycle** `Im W = b/8`, `Re W : 1/4 → 5/4`. -/
def aChainQ : ChartChain (extAtlasQ M) 1 :=
  segChainQ M 1 aIdxQ (aWQ b) aDQ (aChainQ_ok M) (by
    intro k
    fin_cases k
    simp only [aWQ, aDQ]
    congr 1
    simp
    push_cast
    ring)

theorem aChainQ_closed : (aChainQ M).finish = (aChainQ M).start := by
  apply Subtype.ext
  rw [aChainQ, segChainQ_finish, segChainQ_start]
  apply (proj_eq_proj_iff b hb).mpr
  refine mem_lat_of_re_im b hb (-1) 0 ?_ ?_ <;> simp [aWQ, aDQ] <;> norm_num

theorem continuousOn_lineQ {f : ℂ → ℂ} (hf : ContinuousOn f {W | proj b hb W ∈ extQ M})
    (g : ℝ → ℂ) (hg : Continuous g) (s : Set ℝ) (hs : ∀ x ∈ s, proj b hb (g x) ∈ extQ M) :
    ContinuousOn (fun x => f (g x)) s :=
  hf.comp hg.continuousOn (fun x hx => hs x hx)

/-- **The A-period of a flat differential is the bottom-edge integral.** -/
theorem aChainQ_integral (f : ℂ → ℂ) (hhol hper) :
    (aChainQ M).integral (flatDifferentialR b hb d M.B.exterior_nonempty f hhol hper) =
      ∫ x in (1 / 4 : ℝ)..(5 / 4), f (x + ((b / 8 : ℝ) : ℂ) * I) := by
  have hc : ContinuousOn (fun x : ℝ => f (x + ((b / 8 : ℝ) : ℂ) * I)) (uIcc (1 / 4) (5 / 4)) :=
    continuousOn_lineQ M hhol.continuousOn _ (by fun_prop) _ (fun x _ =>
      mem_extQ_aLine M (by simp))
  rw [aChainQ, segChainQ_integral, Fin.sum_univ_two]
  simp only [aWQ, aDQ, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [horizontal_integral, horizontal_integral,
    show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num, show (3 / 4 : ℝ) + 1 / 2 = 5 / 4 by norm_num]
  apply integral_add_adjacent_intervals
  · refine (hc.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc le_rfl (by norm_num)
  · refine (hc.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by norm_num) le_rfl

/-! ### The B-cycle `Re W = 1/4` -/

def bIdxQ : Fin 2 → Bool × Bool := ![(false, false), (false, true)]
def bWQ (b : ℝ) : Fin 2 → ℂ :=
  ![((1 / 4 : ℝ) : ℂ) + ((b / 8 : ℝ) : ℂ) * I, ((1 / 4 : ℝ) : ℂ) + ((5 * b / 8 : ℝ) : ℂ) * I]
def bDQ (b : ℝ) : Fin 2 → ℂ := ![((b / 2 : ℝ) : ℂ) * I, ((b / 2 : ℝ) : ℂ) * I]

theorem mem_extQ_bLine {W : ℂ} (hW : W.re = 1 / 4) : proj b hb W ∈ extQ M := by
  have he := eps_le_one b
  apply mem_extQ_of_re M (δ₁ := 1 / 8) (δ₂ := 1 / 8) (by linarith) (by linarith) (-1) (-1) <;>
    rw [hW] <;> push_cast <;> linarith

theorem bChainQ_ok (k : Fin 2) : SegOKQ M (bIdxQ k) (bWQ b k) (bDQ b k) := by
  intro t ht
  obtain ⟨t0, t1⟩ := ht
  refine ⟨?_, mem_extQ_bLine M (by fin_cases k <;> simp [bWQ, bDQ, seg_re])⟩
  rw [mem_torusChart_target' b hb]
  fin_cases k <;> simp [bIdxQ, bWQ, bDQ, seg_re, seg_im, offset] <;> and_intros <;> nlinarith

/-- **The closed B-cycle** `Re W = 1/4`, `Im W : b/8 → 9b/8`. -/
def bChainQ : ChartChain (extAtlasQ M) 1 :=
  segChainQ M 1 bIdxQ (bWQ b) (bDQ b) (bChainQ_ok M) (by
    intro k
    fin_cases k
    simp only [bWQ, bDQ]
    congr 1
    simp
    push_cast
    ring)

theorem bChainQ_closed : (bChainQ M).finish = (bChainQ M).start := by
  apply Subtype.ext
  rw [bChainQ, segChainQ_finish, segChainQ_start]
  apply (proj_eq_proj_iff b hb).mpr
  refine mem_lat_of_re_im b hb 0 (-1) ?_ ?_ <;> simp [bWQ, bDQ] <;> ring

/-- **The B-period of a flat differential is the left-edge integral.** -/
theorem bChainQ_integral (f : ℂ → ℂ) (hhol hper) :
    (bChainQ M).integral (flatDifferentialR b hb d M.B.exterior_nonempty f hhol hper) =
      I * ∫ y in (b / 8 : ℝ)..(9 * b / 8), f (((1 / 4 : ℝ) : ℂ) + y * I) := by
  have hc : ContinuousOn (fun y : ℝ => f (((1 / 4 : ℝ) : ℂ) + y * I)) (uIcc (b / 8) (9 * b / 8)) :=
    continuousOn_lineQ M hhol.continuousOn _ (by fun_prop) _ (fun x _ =>
      mem_extQ_bLine M (by simp))
  rw [bChainQ, segChainQ_integral, Fin.sum_univ_two]
  simp only [bWQ, bDQ, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [vertical_integral, vertical_integral, ← mul_add]
  congr 1
  rw [show b / 8 + b / 2 = 5 * b / 8 by ring, show 5 * b / 8 + b / 2 = 9 * b / 8 by ring]
  apply integral_add_adjacent_intervals
  · refine (hc.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)
  · refine (hc.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) le_rfl

/-! ### The crossing arc -/

variable (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)

def cIdxQ : Fin 3 → Bool × Bool := ![(true, M.c), (true, M.c), (true, M.c)]
def cWQ : Fin 3 → ℂ := ![M.p₂ + eps b * r, M.p₂ + eps b * r + eps b * I,
  M.p₁ + eps b * r + eps b * I]
def cDQ (b : ℝ) : Fin 3 → ℂ := ![eps b * I, -(1 / 2), -(eps b * I)]

include hr hr1 in
theorem cChainQ_ok (k : Fin 3) : SegOKQ M (cIdxQ M k) (cWQ M r k) (cDQ b k) := by
  intro t ht
  obtain ⟨t0, t1⟩ := ht
  have he := eps_le_one b
  have he' := eps_le_b b
  have hep := eps_pos b hb
  have her : eps b / 4 < eps b * r := by nlinarith
  have her1 : eps b * r < eps b := by nlinarith
  have hc1 := M.clo
  have hc2 := M.chi
  refine ⟨?_, ?_⟩
  · rw [mem_torusChart_target' b hb]
    fin_cases k <;> simp [cIdxQ, cWQ, cDQ, seg_re, seg_im, show offset true = 1 / 2 from rfl] <;>
      and_intros <;> nlinarith
  · fin_cases k
    · apply mem_extQ_of_re M (δ₁ := 1 / 4) (δ₂ := eps b * r) (by linarith) her 0 0 <;>
        simp [cWQ, cDQ, seg_re] <;> nlinarith
    · apply mem_extQ_of_im M (δ := eps b / (2 * b)) (by field_simp; linarith) 0 <;>
        simp [cWQ, cDQ, seg_im] <;> field_simp <;> nlinarith
    · apply mem_extQ_of_re M (δ₁ := eps b * r) (δ₂ := 1 / 4) her (by linarith) 0 (-1) <;>
        simp [cWQ, cDQ, seg_re] <;> nlinarith

/-- The crossing chain from `p₂ + εr` to `p₁ + εr` (up, across, down). -/
def cChainQ : ChartChain (extAtlasQ M) 2 :=
  segChainQ M 2 (cIdxQ M) (cWQ M r) (cDQ b) (cChainQ_ok M r hr hr1) (by
    intro k
    fin_cases k
    · simp [cWQ, cDQ]
    · simp only [cWQ, cDQ]
      congr 1
      rw [show M.p₁ = M.p₂ - 1 / 2 by linear_combination M.p₁_sub_p₂]
      simp
      ring)

/-- **The crossing arc** of the marked pair. -/
def crossingArcQ : CrossingArc M.B (torusAtlasR b hb d) r hr hr1 where
  n := 2
  chain := cChainQ M r hr hr1
  start_eq := by
    apply Subtype.ext
    rw [cChainQ, segChainQ_start]
    change _ = M.B.second.symm r
    rw [M.second_symm]
    simp [cWQ]
  finish_eq := by
    apply Subtype.ext
    rw [cChainQ, segChainQ_finish]
    change _ = M.B.first.symm r
    rw [M.first_symm]
    simp [cWQ, cDQ]

end ArithCoh.Jorgenson.Degeneration.TowerTorusBase
