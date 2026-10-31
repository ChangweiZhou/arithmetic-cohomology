module

public import RequestProject.Jorgenson.Degeneration.TowerTorusArcPeriods
public import RequestProject.Jorgenson.Degeneration.TowerTorusArcSpin

/-!
# The arc package of the bottom level of the tower

For the extended torus atlas `torusAtlasR b hb d` (`d + 2 ≤ b`) and the marked pairs `oldSpec`
(height `3b/4`) and `resSpec k` (height `h_k = b/4 + k/4`):

* the spin changes of `torusSpinR … true true` from the flat arc chart `(true, c)` to the marked
  charts at the arc endpoints are `√ε = 1/4` (`oldSpec_hQ₁`, …, `resSpec_hQ₂`), so the arcs are
  spin even (`TowerTorusArcSpin`);
* the arc of a pair at height `h` lies in `proj {17/32 ≤ Re ≤ 33/32 + 3/64, h ≤ Im ≤ h + 1/16}`;
  the loops of the marking lie on `Im W = b/8` and on `Re W = 1/4`; the marked chart domains of a
  pair at height `h'` lie in `proj {|W − p| < 1/8}`. Height gaps modulo `b` (`proj_ne_of_im_gap`)
  give the avoidance, cut and disjointness conditions;
* **`torusArcPackage d : ArcPackage (torusLevel d) (torusFay d)`** and
  **`torusArcResidual : ∀ d, TorusArcResidual d`**.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.Degeneration.TowerTorusBase ArithCoh.Jorgenson.Degeneration.TowerFay2

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerTorusArc

variable {b : ℝ} {hb : 0 < b} {d : ℕ}

/-! ### Gaps in the torus -/

theorem proj_ne_of_im_gap {W W' : ℂ} (n₀ : ℤ) (h1 : n₀ * b < W.im - W'.im)
    (h2 : W.im - W'.im < (n₀ + 1) * b) : proj b hb W ≠ proj b hb W' := by
  intro h
  obtain ⟨m, n, -, hn⟩ := lat_re_im b hb ((proj_eq_proj_iff b hb).mp h)
  simp only [sub_im] at hn
  have a : n₀ < -n := by
    have : (n₀ : ℝ) * b < (-n : ℤ) * b := by push_cast; linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hb.le
  have c : -n < n₀ + 1 := by
    have : ((-n : ℤ) : ℝ) * b < ((n₀ + 1 : ℤ) : ℝ) * b := by push_cast; linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hb.le
  omega

theorem proj_ne_of_re_gap {W W' : ℂ} (h1 : 0 < W.re - W'.re) (h2 : W.re - W'.re < 1) :
    proj b hb W ≠ proj b hb W' := by
  intro h
  obtain ⟨m, n, hm, -⟩ := lat_re_im b hb ((proj_eq_proj_iff b hb).mp h)
  simp only [sub_re] at hm
  have a : (-1 : ℝ) < m := by linarith
  have c : (m : ℝ) < 0 := by linarith
  have : -1 < m := by exact_mod_cast a
  have : m < 0 := by exact_mod_cast c
  omega

/-- A point of a marked chart domain is the image of a flat point within `2ε` of the centre. -/
theorem markedChart_source_pt {k : Bool × Bool} {p : ℂ} {P : FlatTorus}
    (hP : P ∈ (markedChart b hb k p).source) :
    ∃ W', |W'.im - p.im| < 2 * eps b ∧ proj b hb W' = P := by
  obtain ⟨hs, hbl⟩ := markedChart_source b hb hP
  refine ⟨torusChart 0 b hb k P, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hbl
    have := (Complex.abs_im_le_norm _).trans_lt hbl
    simpa using this
  · rw [← torusChart_symm_eq_proj b hb k]; exact (torusChart 0 b hb k).left_inv hs

/-! ### The images of the arcs and of the marking loops -/

theorem arc_image_box (M : PairSpec b hb d) (hb1 : 1 ≤ b) {P : FlatTorus}
    (hP : P ∈ (arcGeomQ M hb1).image) :
    ∃ W : ℂ, 17 / 32 ≤ W.re ∧ W.re ≤ 33 / 32 + 3 / 64 ∧ M.h ≤ W.im ∧ W.im ≤ M.h + 1 / 16 ∧
      proj b hb W = P := by
  obtain ⟨k, t, ht, rfl⟩ := (mem_arcGeomQ_image M hb1).mp hP
  obtain ⟨a1, a2, a3, a4⟩ := arcQ_box M hb1 k ht
  exact ⟨_, a1, a2, a3, a4, rfl⟩

theorem aLoop_image {P : FlatTorus} (hP : P ∈ loopImage ((towerTorusMarkingQ b hb d).a ())) :
    ∃ W' : ℂ, W'.im = b / 8 ∧ proj b hb W' = P := by
  letI := torusChartedSpace b hb
  have hc := toBaseChain_aChainQ (oldSpec b hb d)
  have hP' : P ∈ chainImage (toBaseChain (torusAtlasR b hb d) (oldSpec b hb d).B.exterior
      (oldSpec b hb d).B.exterior_nonempty (aChainQ (oldSpec b hb d))) := by
    rw [hc]; exact hP
  simp only [chainImage, mem_iUnion, mem_image] at hP'
  clear hP
  obtain ⟨k, t, -, rfl⟩ := hP'
  refine ⟨seg (aWQ b k) (aDQ k) t, ?_, ?_⟩
  · fin_cases k <;> simp [aWQ, aDQ, seg_im]
  · change _ = (chartR b hb d (Sum.inl (Sum.inl (aIdxQ k)))).symm (seg (aWQ b k) (aDQ k) t)
    rw [chartR_symm, flatR_flat]

theorem bLoop_image {P : FlatTorus} (hP : P ∈ loopImage ((towerTorusMarkingQ b hb d).b ())) :
    ∃ W' : ℂ, W'.re = 1 / 4 ∧ proj b hb W' = P := by
  letI := torusChartedSpace b hb
  have hc := toBaseChain_bChainQ (oldSpec b hb d)
  have hP' : P ∈ chainImage (toBaseChain (torusAtlasR b hb d) (oldSpec b hb d).B.exterior
      (oldSpec b hb d).B.exterior_nonempty (bChainQ (oldSpec b hb d))) := by
    rw [hc]; exact hP
  simp only [chainImage, mem_iUnion, mem_image] at hP'
  clear hP
  obtain ⟨k, t, -, rfl⟩ := hP'
  refine ⟨seg (bWQ b k) (bDQ b k) t, ?_, ?_⟩
  · fin_cases k <;> simp [bWQ, bDQ, seg_re]
  · change _ = (chartR b hb d (Sum.inl (Sum.inl (bIdxQ k)))).symm (seg (bWQ b k) (bDQ b k) t)
    rw [chartR_symm, flatR_flat]

/-- **Cut-surface condition** for the arc of a pair with `b/8 < h`, `h + 1/16 < 9b/8`. -/
theorem arc_cut (M : PairSpec b hb d) (hb1 : 1 ≤ b) (hlo : b / 8 < M.h)
    (hhi : M.h + 1 / 16 < 9 * b / 8) :
    Disjoint (arcGeomQ M hb1).image (loopImage ((towerTorusMarkingQ b hb d).a ())) ∧
      Disjoint (arcGeomQ M hb1).image (loopImage ((towerTorusMarkingQ b hb d).b ())) := by
  constructor
  · rw [Set.disjoint_left]
    intro P hP hQ
    obtain ⟨W, -, -, a3, a4, rfl⟩ := arc_image_box M hb1 hP
    obtain ⟨W', hW', hWP⟩ := aLoop_image hQ
    exact proj_ne_of_im_gap (W := W) (W' := W') 0 (by rw [hW']; push_cast; linarith)
      (by rw [hW']; push_cast; linarith) hWP.symm
  · rw [Set.disjoint_left]
    intro P hP hQ
    obtain ⟨W, a1, a2, -, -, rfl⟩ := arc_image_box M hb1 hP
    obtain ⟨W', hW', hWP⟩ := bLoop_image hQ
    exact proj_ne_of_re_gap (W := W) (W' := W') (by rw [hW']; linarith)
      (by rw [hW']; linarith) hWP.symm

/-- **Disjointness of two arcs** at heights `h, h'` with `h' + 1/16 < h`, `h + 1/16 < h' + b`. -/
theorem arcs_disjoint_of (M M' : PairSpec b hb d) (hb1 : 1 ≤ b) (h1 : M'.h + 1 / 16 < M.h)
    (h2 : M.h + 1 / 16 < M'.h + b) :
    Disjoint (arcGeomQ M hb1).image (arcGeomQ M' hb1).image := by
  rw [Set.disjoint_left]
  intro P hP hQ
  obtain ⟨W, -, -, a3, a4, rfl⟩ := arc_image_box M hb1 hP
  obtain ⟨W', -, -, c3, c4, hWP⟩ := arc_image_box M' hb1 hQ
  exact proj_ne_of_im_gap (W := W) (W' := W') 0 (by push_cast; linarith)
    (by push_cast; linarith) hWP.symm

/-- **An arc avoids a marked chart domain** centred at height `h'` with
`h' + 1/8 < h`, `h + 1/16 + 1/8 < h' + b` (`1 ≤ b`). -/
theorem arc_avoid_marked (M : PairSpec b hb d) (hb1 : 1 ≤ b) {k : Bool × Bool} {p : ℂ}
    (n₀ : ℤ) (h1 : n₀ * b + 1 / 8 < M.h - p.im) (h2 : M.h - p.im + 1 / 16 + 1 / 8 < (n₀ + 1) * b) :
    Disjoint (arcGeomQ M hb1).image (markedChart b hb k p).source := by
  have he := eps_of_one_le hb1
  rw [Set.disjoint_left]
  intro P hP hQ
  obtain ⟨W, -, -, a3, a4, rfl⟩ := arc_image_box M hb1 hP
  obtain ⟨W', hW', hWP⟩ := markedChart_source_pt hQ
  rw [he, abs_lt] at hW'
  exact proj_ne_of_im_gap (W := W) (W' := W') n₀ (by linarith) (by linarith) hWP.symm

/-! ### The marked pairs of the bottom level -/

variable (hbd : (d : ℝ) + 2 ≤ b)
include hbd

omit hbd in
theorem charExp_zero0 : charExp true true 0 = 1 := by simp [charExp]

theorem one_le_b : 1 ≤ b := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith

theorem sqrt_eps_eq : Real.sqrt (eps b) = 1 / 4 := by
  rw [eps_of_one_le (one_le_b hbd), show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

theorem oldSpec_h : (oldSpec b hb d).h = 3 * b / 4 := rfl

theorem oldSpec_hQ₁ :
    (torusSpinR b hb d true true).change (iQ (oldSpec b hb d)) (oldSpec b hb d).e₁
      (proj b hb (arcQ (oldSpec b hb d) 2 1)) = 1 / 4 := by
  have hb1 := one_le_b hbd
  rw [arcQ_two_one _ hb1]
  set W : ℂ := (oldSpec b hb d).p₁ + ((1 / 32 : ℝ) : ℂ)
  have hre : W.re = 17 / 32 := by simp [W]; norm_num
  have him : W.im = 3 * b / 4 := by simp [W]; rfl
  have h1 : W ∈ (torusChart 0 b hb (false, true)).target := by
    rw [mem_torusChart_target' b hb, hre, him]
    simp only [offset]; refine ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩
  have h2 : W ∈ (torusChart 0 b hb (true, true)).target := by
    rw [mem_torusChart_target' b hb, hre, him]
    simp only [offset]; refine ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩
  change torusSpinRChange b d true true (Sum.inl (Sum.inl (true, true)))
    (Sum.inl markedFirst) (proj b hb W) = 1 / 4
  simp only [torusSpinRChange, chartRootR, PairZero.chartRootT, flatIdxR, PairZero.flatIdx]
  rw [PairZero.TwoSegData.lift_proj h1, PairZero.TwoSegData.lift_proj h2, sub_self,
    charExp_zero0, sqrt_eps_eq hbd]
  norm_num

theorem oldSpec_hQ₂ :
    (torusSpinR b hb d true true).change (iQ (oldSpec b hb d)) (oldSpec b hb d).e₂
      (proj b hb (arcQ (oldSpec b hb d) 0 0)) = 1 / 4 := by
  change torusSpinRChange b d true true (Sum.inl (Sum.inl (true, true)))
    (Sum.inl markedSecond) _ = 1 / 4
  simp only [torusSpinRChange, chartRootR, PairZero.chartRootT, flatIdxR, PairZero.flatIdx,
    sub_self, charExp_zero0, sqrt_eps_eq hbd]
  norm_num

theorem resSpec_hQ₁ (k : Fin d) :
    (torusSpinR b hb d true true).change (iQ (resSpec b hb hbd k)) (resSpec b hb hbd k).e₁
      (proj b hb (arcQ (resSpec b hb hbd k) 2 1)) = 1 / 4 := by
  have hb1 := one_le_b hbd
  rw [arcQ_two_one _ hb1]
  set W : ℂ := (resSpec b hb hbd k).p₁ + ((1 / 32 : ℝ) : ℂ)
  have hre : W.re = 17 / 32 := by simp [W]; norm_num
  have him : W.im = rht b d k := by simp [W]; rfl
  have hl := rht_lower b k
  have hu := rht_upper b hbd k
  have h1 : W ∈ (torusChart 0 b hb (false, false)).target := by
    rw [mem_torusChart_target' b hb, hre, him]
    simp only [offset]; refine ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩
  have h2 : W ∈ (torusChart 0 b hb (true, false)).target := by
    rw [mem_torusChart_target' b hb, hre, him]
    simp only [offset]; refine ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩
  change torusSpinRChange b d true true (Sum.inl (Sum.inl (true, false)))
    (Sum.inr (k, false)) (proj b hb W) = 1 / 4
  simp only [torusSpinRChange, chartRootR, PairZero.chartRootT, flatIdxR, PairZero.flatIdx]
  rw [PairZero.TwoSegData.lift_proj h1, PairZero.TwoSegData.lift_proj h2, sub_self,
    charExp_zero0, sqrt_eps_eq hbd]
  norm_num

theorem resSpec_hQ₂ (k : Fin d) :
    (torusSpinR b hb d true true).change (iQ (resSpec b hb hbd k)) (resSpec b hb hbd k).e₂
      (proj b hb (arcQ (resSpec b hb hbd k) 0 0)) = 1 / 4 := by
  change torusSpinRChange b d true true (Sum.inl (Sum.inl (true, false)))
    (Sum.inr (k, true)) _ = 1 / 4
  simp only [torusSpinRChange, chartRootR, PairZero.chartRootT, flatIdxR, PairZero.flatIdx,
    sub_self, charExp_zero0, sqrt_eps_eq hbd]
  norm_num


theorem rht_gap {k l : Fin d} (hkl : k ≠ l) :
    (1 / 4 ≤ rht b d k - rht b d l ∧ rht b d k - rht b d l ≤ b / 4 - 3 / 4) ∨
      (1 / 4 ≤ rht b d l - rht b d k ∧ rht b d l - rht b d k ≤ b / 4 - 3 / 4) := by
  unfold rht
  have hk : (k : ℝ) + 1 ≤ d := by exact_mod_cast k.isLt
  have hl : (l : ℝ) + 1 ≤ d := by exact_mod_cast l.isLt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hne : (k : ℕ) ≠ (l : ℕ) := fun h => hkl (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
    right; constructor <;> linarith
  · have : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
    left; constructor <;> linarith

/-- The old arc stays in the exterior of every reserved pair. -/
theorem oldArc_avoid (k : Fin d) :
    (arcGeomQ (oldSpec b hb d) (one_le_b hbd)).image ⊆
      ((resSpec b hb hbd k).B.exterior : Set FlatTorus) := by
  intro P hP
  obtain ⟨W, -, -, a3, a4, rfl⟩ := arc_image_box _ (one_le_b hbd) hP
  have hb0 : 0 < b := hb
  have he := eps_of_one_le (one_le_b hbd)
  have hl := rht_lower b k
  have hu := rht_upper b hbd k
  have h3 : (oldSpec b hb d).h = 3 * b / 4 := rfl
  have hk : (resSpec b hb hbd k).h = rht b d k := rfl
  rw [h3] at a3 a4
  apply mem_extQ_of_im (resSpec b hb hbd k) (δ := 1 / (8 * b))
    (by rw [he]; field_simp; norm_num) 0 <;> rw [hk] <;> field_simp <;> push_cast <;> nlinarith

/-- A reserved arc avoids the old marked chart domains. -/
theorem resArc_avoidB (k : Fin d) :
    Disjoint (arcGeomQ (resSpec b hb hbd k) (one_le_b hbd)).image (pairSources (torusBase b hb)) := by
  have hl := rht_lower b k
  have hu := rht_upper b hbd k
  have hk : (resSpec b hb hbd k).h = rht b d k := rfl
  rw [pairSources, Set.disjoint_union_right]
  constructor
  · refine arc_avoid_marked _ (one_le_b hbd) (k := (false, true)) (p := pt₁ b) (-1) ?_ ?_ <;>
      rw [hk, pt₁_im] <;> push_cast <;> linarith
  · refine arc_avoid_marked _ (one_le_b hbd) (k := (true, true)) (p := pt₂ b) (-1) ?_ ?_ <;>
      rw [hk, pt₂_im] <;> push_cast <;> linarith

/-- A reserved arc avoids the marked chart domains of the other reserved pairs. -/
theorem resArc_avoid {k l : Fin d} (hkl : k ≠ l) :
    Disjoint (arcGeomQ (resSpec b hb hbd k) (one_le_b hbd)).image
      (pairSources (torusReservedBaseR b hb hbd l)) := by
  have hk : (resSpec b hb hbd k).h = rht b d k := rfl
  have hb2 : (2 : ℝ) ≤ b := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith
  rw [pairSources, Set.disjoint_union_right]
  rcases rht_gap hbd hkl with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · constructor
    · refine arc_avoid_marked _ (one_le_b hbd) (k := (false, false)) (p := rpt b d l false) 0 ?_ ?_
        <;> rw [hk, rpt_im] <;> push_cast <;> linarith
    · refine arc_avoid_marked _ (one_le_b hbd) (k := (true, false)) (p := rpt b d l true) 0 ?_ ?_
        <;> rw [hk, rpt_im] <;> push_cast <;> linarith
  · constructor
    · refine arc_avoid_marked _ (one_le_b hbd) (k := (false, false)) (p := rpt b d l false) (-1)
        ?_ ?_ <;> rw [hk, rpt_im] <;> push_cast <;> linarith
    · refine arc_avoid_marked _ (one_le_b hbd) (k := (true, false)) (p := rpt b d l true) (-1)
        ?_ ?_ <;> rw [hk, rpt_im] <;> push_cast <;> linarith

theorem oldArc_cut :
    Disjoint (arcGeomQ (oldSpec b hb d) (one_le_b hbd)).image
        (loopImage ((towerTorusMarkingQ b hb d).a ())) ∧
      Disjoint (arcGeomQ (oldSpec b hb d) (one_le_b hbd)).image
        (loopImage ((towerTorusMarkingQ b hb d).b ())) := by
  have hb2 : (2 : ℝ) ≤ b := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith
  exact arc_cut _ _ (by change b / 8 < 3 * b / 4; linarith) (by change 3 * b / 4 + 1 / 16 < _; linarith)

theorem resArc_cut (k : Fin d) :
    Disjoint (arcGeomQ (resSpec b hb hbd k) (one_le_b hbd)).image
        (loopImage ((towerTorusMarkingQ b hb d).a ())) ∧
      Disjoint (arcGeomQ (resSpec b hb hbd k) (one_le_b hbd)).image
        (loopImage ((towerTorusMarkingQ b hb d).b ())) := by
  have hl := rht_lower b k
  have hu := rht_upper b hbd k
  exact arc_cut _ _ (by change b / 8 < rht b d k; linarith)
    (by change rht b d k + 1 / 16 < _; linarith)

theorem arcs_disjoint_old (k : Fin d) :
    Disjoint (arcGeomQ (oldSpec b hb d) (one_le_b hbd)).image
      (arcGeomQ (resSpec b hb hbd k) (one_le_b hbd)).image := by
  have hl := rht_lower b k
  have hu := rht_upper b hbd k
  exact arcs_disjoint_of _ _ _ (by change rht b d k + 1 / 16 < 3 * b / 4; linarith)
    (by change 3 * b / 4 + 1 / 16 < rht b d k + b; linarith)

theorem arcs_disjoint_res {k l : Fin d} (hkl : k ≠ l) :
    Disjoint (arcGeomQ (resSpec b hb hbd k) (one_le_b hbd)).image
      (arcGeomQ (resSpec b hb hbd l) (one_le_b hbd)).image := by
  have hb2 : (2 : ℝ) ≤ b := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith
  rcases rht_gap hbd hkl with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · exact arcs_disjoint_of _ _ _ (by change rht b d l + 1 / 16 < rht b d k; linarith)
      (by change rht b d k + 1 / 16 < rht b d l + b; linarith)
  · exact (arcs_disjoint_of _ _ _ (by change rht b d k + 1 / 16 < rht b d l; linarith)
      (by change rht b d l + 1 / 16 < rht b d k + b; linarith)).symm

/-! ### The arc package of the bottom level -/

omit hbd

/-- **The arc package of the bottom level of the tower.** -/
def torusArcPackage (d : ℕ) : ArcPackage (torusLevel d) (torusFay d) where
  arcB :=
    { toArcGeom := arcGeomQ (oldSpec (towerB d) (towerB_pos d) d) (one_le_b (towerB_le d))
      periods := fun ω => arcChainQ_integral (oldSpec (towerB d) (towerB_pos d) d)
        (one_le_b (towerB_le d)) ω }
  arcR k :=
    { toArcGeom := arcGeomQ (resSpec (towerB d) (towerB_pos d) (towerB_le d) k)
        (one_le_b (towerB_le d))
      periods := fun ω => arcChainQ_integral (resSpec (towerB d) (towerB_pos d) (towerB_le d) k)
        (one_le_b (towerB_le d)) ω }
  arcB_spin := letI := torusChartedSpace (towerB d) (towerB_pos d); arcSpinEvenQ _ (one_le_b (towerB_le d)) (torusAtlasR_mem (towerB d) (towerB_pos d) d)
    (oldSpec_hQ₁ (towerB_le d)) (oldSpec_hQ₂ (towerB_le d))
  arcR_spin k := letI := torusChartedSpace (towerB d) (towerB_pos d); arcSpinEvenQ _ (one_le_b (towerB_le d))
    (torusAtlasR_mem (towerB d) (towerB_pos d) d)
    (resSpec_hQ₁ (towerB_le d) k) (resSpec_hQ₂ (towerB_le d) k)
  arcB_avoid k := oldArc_avoid (towerB_le d) k
  arcR_avoidB k := resArc_avoidB (towerB_le d) k
  arcR_avoid _ _ hkl := resArc_avoid (towerB_le d) hkl
  arcB_cut _ := oldArc_cut (towerB_le d)
  arcR_cut k _ := resArc_cut (towerB_le d) k
  arcs_disjoint := ⟨fun k => arcs_disjoint_old (towerB_le d) k,
    fun _ _ hkl => arcs_disjoint_res (towerB_le d) hkl⟩

/-- **The arc residual of the bottom level holds for every `d`.** -/
theorem torusArcResidual : ∀ d, TorusArcResidual d := fun d => ⟨torusArcPackage d⟩

end ArithCoh.Jorgenson.Degeneration.TowerTorusArc
