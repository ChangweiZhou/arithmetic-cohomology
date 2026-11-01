module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1StokesSymm

/-!
# The planar realization of the Fay forms of the genus-2 fibre

For a holomorphic differential `ω` on the plumbed fibre of the marked unit flat torus:

* `extRes ω`: its restriction to the exterior atlas (`exteriorChartChain` integrals of `ω` are
  `extRes ω` integrals, by `rfl`);
* `flatF ω`: the `Λ`-periodic function `ω / dW` on `ℂ` (Codex's `extQuot` read through `proj`),
  holomorphic over the exterior (`flatF_differentiableAt`), whose flat differential has the same
  chain integrals as `extRes ω` (`integral_extRes_eq_flat`);
* `toPlanar ω`: the planar form `(flatF ω, coefficient ω (inr ()))`, with the overlap
  compatibilities from `arbitrary_first_overlap`, `arbitrary_second_overlap`;
* the planar periods are Codex's periods (`toPlanar_A1`, `toPlanar_B1`, `toPlanar_A2`,
  `toPlanar_B2`);
* **`pz1Realization m : PZ1PlanarRealization m`** and hence **`pz1_periodSymm : PZ1PeriodSymm m`**
  for every `m`.
-/

@[expose] public noncomputable section

open Set Filter Topology Complex Metric
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking

attribute [local instance] pzCS pzMan

/-! ### The unit flat torus constants -/

theorem pt₁_one_Pt1 : pt₁ 1 = Stokes.Pt1 := by
  apply Complex.ext <;> simp [Stokes.Pt1]

theorem pt₂_one_Pt2 : pt₂ 1 = Stokes.Pt2 := by
  apply Complex.ext <;> simp [Stokes.Pt2]

section Restriction

variable {τ : Parameter}
variable {hc : ∀ i, (torusBaseAtlas 1 one_pos).chart i ∈ complexGroupoid.maximalAtlas FlatTorus}
variable {hf : (torusBase 1 one_pos).first ∈ complexGroupoid.maximalAtlas FlatTorus}
variable {hs : (torusBase 1 one_pos).second ∈ complexGroupoid.maximalAtlas FlatTorus}

/-- The restriction of a fibre differential to the exterior atlas. -/
def extRes (ω : Differential (plumbingDifferentialAtlas (torusBase 1 one_pos) τ
    (torusBaseAtlas 1 one_pos) hc hf hs) ℂ) : Differential (extAtlas 1 one_pos) ℂ :=
  ⟨fun i z => coefficient ω (Sum.inl i) z, fun i => coefficient_holomorphic ω (Sum.inl i),
    fun i j z hz => by
      have h := coefficient_transform ω (Sum.inl i) (Sum.inl j) (z := z) (by
        rw [exteriorTransition_eq]; exact hz)
      rw [exteriorTransition_eq] at h
      exact h⟩

theorem coefficient_extRes (ω : Differential (plumbingDifferentialAtlas (torusBase 1 one_pos) τ
    (torusBaseAtlas 1 one_pos) hc hf hs) ℂ) (i : Idx) (z : ℂ) :
    coefficient (extRes ω) i z = coefficient ω (Sum.inl i) z := rfl

theorem integral_exteriorChartChain (ω : Differential (plumbingDifferentialAtlas
    (torusBase 1 one_pos) τ (torusBaseAtlas 1 one_pos) hc hf hs) ℂ) {n : ℕ}
    (C : ChartChain (extAtlas 1 one_pos) n) :
    (exteriorChartChain τ hc hf hs C).integral ω = C.integral (extRes ω) := rfl

end Restriction

/-! ### The flat function `ω / dW` -/

section Flat

variable (ω : Differential (extAtlas 1 one_pos) ℂ)

/-- `ω / dW` as a `Λ`-periodic function on `ℂ`. -/
def flatF (W : ℂ) : ℂ := extQuot ω (fun _ _ => 0) (proj 1 one_pos W)

theorem flatF_periodic {W l : ℂ} (hl : l ∈ (lat 1 one_pos).lattice) : flatF ω (W + l) = flatF ω W := by
  unfold flatF
  rw [show proj 1 one_pos (W + l) = proj 1 one_pos W from
    (proj_eq_proj_iff 1 one_pos).mpr (by simpa using neg_mem hl)]

/-- **`ω / dW` is holomorphic over the exterior.** -/
theorem flatF_differentiableAt {W : ℂ} (hW : proj 1 one_pos W ∈ ext 1 one_pos) :
    DifferentiableAt ℂ (flatF ω) W := by
  set p := proj 1 one_pos W
  set i := torusPtChart 1 one_pos p
  have hp : p ∈ (baseChart 1 one_pos i).source := torusPtChart_mem 1 one_pos p
  set V := (baseChart 1 one_pos i).target ∩
    (baseChart 1 one_pos i).symm ⁻¹' (ext 1 one_pos : Set FlatTorus)
  have hV : IsOpen V := (baseChart 1 one_pos i).isOpen_inter_preimage_symm (ext 1 one_pos).isOpen
  have hpV : baseChart 1 one_pos i p ∈ V :=
    ⟨(baseChart 1 one_pos i).map_source hp, by
      simp only [mem_preimage, (baseChart 1 one_pos i).left_inv hp]; exact hW⟩
  set φ : ℂ → ℂ := fun z => coefficient ω i z / chartScale 1 i
  have hφ : DifferentiableOn ℂ φ V := by
    intro z hz
    have hsrc : (baseChart 1 one_pos i).symm z ∈ (baseChart 1 one_pos i).source :=
      (baseChart 1 one_pos i).map_target hz.1
    let x : ext 1 one_pos := ⟨(baseChart 1 one_pos i).symm z, hz.2⟩
    have hzx : z = (extAtlas 1 one_pos).chart i x := by
      rw [extChart_apply]; exact ((baseChart 1 one_pos i).right_inv hz.1).symm
    have hxt : z ∈ ((extAtlas 1 one_pos).chart i).target := by
      rw [hzx]; exact ((extAtlas 1 one_pos).chart i).map_source (extChart_mem_source hsrc)
    have hext : ((extAtlas 1 one_pos).chart i).target ∈ 𝓝 z :=
      ((extAtlas 1 one_pos).chart i).open_target.mem_nhds hxt
    exact (((coefficient_holomorphic ω i).differentiableAt hext).div_const _).differentiableWithinAt
  have hrep : ∀ q ∈ (baseChart 1 one_pos i).source, baseChart 1 one_pos i q ∈ V →
      extQuot ω (fun _ _ => 0) q = φ (baseChart 1 one_pos i q) := by
    intro q hq hqV
    have hqe : q ∈ ext 1 one_pos := by
      have := hqV.2
      simp only [mem_preimage, (baseChart 1 one_pos i).left_inv hq] at this
      exact this
    exact extQuot_ext ω _ hqe hq
  have hφW := hφ.differentiableAt (hV.mem_nhds hpV)
  set c := flat 1 i (baseChart 1 one_pos i p) - W
  have hcV : ∀ᶠ W' in 𝓝 W, baseChart 1 one_pos i (proj 1 one_pos W') ∈ V :=
    (ContinuousAt.comp_of_eq ((baseChart 1 one_pos i).continuousAt hp)
      (continuous_proj 1 one_pos).continuousAt rfl).preimage_mem_nhds (hV.mem_nhds hpV)
  have hev : flatF ω =ᶠ[𝓝 W] fun W' => φ ((W' + c - chartShift 1 i) / chartScale 1 i) := by
    filter_upwards [chart_proj_eventually hp, hcV] with W' ⟨hW', heq⟩ hW'V
    unfold flatF
    rw [hrep _ hW' hW'V, heq]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have hz0 : (W + c - chartShift 1 i) / chartScale 1 i = baseChart 1 one_pos i p := by
    have hs := chartScale_ne_zero 1 one_pos i
    simp only [c, flat]
    field_simp
    ring
  have hd : DifferentiableAt ℂ φ ((W + c - chartShift 1 i) / chartScale 1 i) := by
    rw [hz0]; exact hφW
  exact hd.comp W (((differentiableAt_id.add_const _).sub_const _).div_const _)

theorem flatF_differentiableOn :
    DifferentiableOn ℂ (flatF ω) {W | proj 1 one_pos W ∈ ext 1 one_pos} :=
  fun _ hW => (flatF_differentiableAt ω hW).differentiableWithinAt

theorem flatF_hper : ∀ W l, proj 1 one_pos W ∈ ext 1 one_pos → l ∈ (lat 1 one_pos).lattice →
    flatF ω (W + l) = flatF ω W := fun _ _ _ hl => flatF_periodic ω hl

/-- The coefficient of `ω` in an exterior chart is the flat coefficient of `ω / dW`. -/
theorem coefficient_eq_flatCoeff (i : Idx) {z : ℂ} (hz : z ∈ ((extAtlas 1 one_pos).chart i).target) :
    coefficient ω i z = flatCoeff 1 (flatF ω) i z := by
  have hzb : z ∈ (baseChart 1 one_pos i).target := (openAtlas_target 1 one_pos _ hz).1
  have hext : proj 1 one_pos (flat 1 i z) ∈ ext 1 one_pos := (openAtlas_target 1 one_pos _ hz).2
  have hsrc : proj 1 one_pos (flat 1 i z) ∈ (baseChart 1 one_pos i).source := by
    rw [← baseChart_symm]; exact (baseChart 1 one_pos i).map_target hzb
  unfold flatCoeff flatF
  rw [extQuot_ext ω _ hext hsrc]
  rw [show baseChart 1 one_pos i (proj 1 one_pos (flat 1 i z)) = z by
    rw [← baseChart_symm]; exact (baseChart 1 one_pos i).right_inv hzb]
  have := chartScale_ne_zero 1 one_pos i
  field_simp

/-- **Chain integrals of an exterior differential are those of its flat differential.** -/
theorem integral_eq_flat {n : ℕ} (C : ChartChain (extAtlas 1 one_pos) n) :
    C.integral ω = C.integral (flatDifferential 1 one_pos (torusBase 1 one_pos).exterior_nonempty
      (flatF ω) (flatF_differentiableOn ω) (flatF_hper ω)) := by
  unfold ChartChain.integral period
  refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_congr fun t ht => ?_
  rw [coefficient_eq_flatCoeff ω _ (C.mem k ht)]
  rfl

end Flat

/-! ### The holomorphy region lies over the exterior -/

theorem far_lattice {W p : ℂ} {l : ℂ} (hl : l ∈ (lat 1 one_pos).lattice) (h0 : 1 / 64 < ‖W - p‖)
    (hre : ∀ m : ℤ, m ≠ 0 → 1 / 64 < |W.re - p.re - m|)
    (him : ∀ n : ℤ, n ≠ 0 → 1 / 64 < |W.im - p.im - n|) : 1 / 64 < ‖W - p - l‖ := by
  obtain ⟨m, n, hm, hn⟩ := lat_re_im 1 one_pos hl
  by_cases hm0 : m = 0
  · by_cases hn0 : n = 0
    · have : l = 0 := Complex.ext (by simp [hm, hm0]) (by simp [hn, hn0])
      rw [this, sub_zero]; exact h0
    · refine (him n hn0).trans_le ?_
      have := Complex.abs_im_le_norm (W - p - l)
      simpa [hn] using this
  · refine (hre m hm0).trans_le ?_
    have := Complex.abs_re_le_norm (W - p - l)
    simpa [hm] using this

theorem int_cases_ne_zero {m : ℤ} (hm : m ≠ 0) : (1 : ℝ) ≤ m ∨ (m : ℝ) ≤ -1 := by
  rcases lt_or_gt_of_ne hm with h | h
  · right; exact_mod_cast Int.le_sub_one_of_lt h
  · left; exact_mod_cast h

/-- **The planar holomorphy region lies over the exterior of the torus.** -/
theorem dom_mem_ext {W : ℂ} (hW : W ∈ Stokes.Dom) : proj 1 one_pos W ∈ ext 1 one_pos := by
  obtain ⟨hbox, h1, h2⟩ := hW
  rw [Stokes.mem_orect] at hbox
  obtain ⟨b1, b2, b3, b4⟩ := hbox
  apply mem_exterior_of_far 1 one_pos
  · intro l hl
    rw [eps_one, pt₁_one_Pt1]
    refine lt_of_eq_of_lt (by norm_num) (far_lattice hl h1 (fun m hm => ?_) (fun n hn => ?_))
    · simp only [Stokes.Pt1_re]
      rcases int_cases_ne_zero hm with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    · simp only [Stokes.Pt1_im]
      rcases int_cases_ne_zero hn with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
  · intro l hl
    rw [eps_one, pt₂_one_Pt2]
    refine lt_of_eq_of_lt (by norm_num) (far_lattice hl h2 (fun m hm => ?_) (fun n hn => ?_))
    · simp only [Stokes.Pt2_re]
      rcases int_cases_ne_zero hm with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    · simp only [Stokes.Pt2_im]
      rcases int_cases_ne_zero hn with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith

theorem dom_subset_ext : Stokes.Dom ⊆ {W | proj 1 one_pos W ∈ ext 1 one_pos} :=
  fun _ hW => dom_mem_ext hW

/-! ### The planar form of a fibre differential -/

section Planar

variable {τ : Parameter}
variable {hc : ∀ i, (torusBaseAtlas 1 one_pos).chart i ∈ complexGroupoid.maximalAtlas FlatTorus}
variable {hf : (torusBase 1 one_pos).first ∈ complexGroupoid.maximalAtlas FlatTorus}
variable {hs : (torusBase 1 one_pos).second ∈ complexGroupoid.maximalAtlas FlatTorus}
variable (ω : Differential (plumbingDifferentialAtlas (torusBase 1 one_pos) τ
    (torusBaseAtlas 1 one_pos) hc hf hs) ℂ)

theorem neck_target_eq : ((plumbingDifferentialAtlas (torusBase 1 one_pos) τ
    (torusBaseAtlas 1 one_pos) hc hf hs).chart (Sum.inr ())).target = (τ.neck : Set ℂ) := by
  change (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target = _
  rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]

theorem NA_subset_neck : Stokes.NA τ.value ⊆ ((plumbingDifferentialAtlas (torusBase 1 one_pos) τ
    (torusBaseAtlas 1 one_pos) hc hf hs).chart (Sum.inr ())).target := by
  rw [neck_target_eq]
  intro z hz
  exact ⟨by simpa using hz.1, by simpa using hz.2⟩

theorem one_mem_lat : (1 : ℂ) ∈ (lat 1 one_pos).lattice :=
  mem_lat_of_re_im 1 one_pos 1 0 (by simp) (by simp)

theorem I_mem_lat : I ∈ (lat 1 one_pos).lattice :=
  mem_lat_of_re_im 1 one_pos 0 1 (by simp) (by simp)

/-- The exterior point with first marked coordinate `z`, `1/4 < |z| < 1`. -/
theorem first_point {z : ℂ} (h1 : 1 / 4 < ‖z‖) (h2 : ‖z‖ < 1) :
    ∃ x : (torusBase 1 one_pos).exterior, (torusBase 1 one_pos).first x = z ∧
      x ∈ (firstBranch (torusBase 1 one_pos) τ).source ∧
      ((extAtlas 1 one_pos).chart markedFirst) x = z ∧
      x ∈ ((extAtlas 1 one_pos).chart markedFirst).source := by
  set B := torusBase 1 one_pos
  have hzt : z ∈ B.first.target := B.first_disk (by simpa using h2.le)
  have hsrc : B.first.symm z ∈ B.first.source := B.first.map_target hzt
  have hval : B.first (B.first.symm z) = z := B.first.right_inv hzt
  have hext : B.first.symm z ∈ B.exterior :=
    B.first_outer_mem_exterior hsrc (by rw [hval]; exact h1)
  refine ⟨⟨_, hext⟩, hval, firstBranch_mem_source B τ _ hsrc (by rw [hval]; exact h2), hval,
    extChart_mem_source hsrc⟩

theorem second_point {z : ℂ} (h1 : 1 / 4 < ‖z‖) (h2 : ‖z‖ < 1) :
    ∃ x : (torusBase 1 one_pos).exterior, (torusBase 1 one_pos).second x = z ∧
      x ∈ (secondBranch (torusBase 1 one_pos) τ).source ∧
      ((extAtlas 1 one_pos).chart markedSecond) x = z ∧
      x ∈ ((extAtlas 1 one_pos).chart markedSecond).source := by
  set B := torusBase 1 one_pos
  have hzt : z ∈ B.second.target := B.second_disk (by simpa using h2.le)
  have hsrc : B.second.symm z ∈ B.second.source := B.second.map_target hzt
  have hval : B.second (B.second.symm z) = z := B.second.right_inv hzt
  have hext : B.second.symm z ∈ B.exterior := by
    rintro (h | h)
    · exact Set.disjoint_left.mp B.disjoint (deletedDisk_subset_source B.first B.first_disk h) hsrc
    · rcases h with ⟨u, hu, heq⟩
      have hnorm : ‖u‖ ≤ (1 / 4 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have : B.second (B.second.symm u) = u := B.second.right_inv (quarter_disk_subset B.second_disk hu)
      rw [heq, hval] at this
      rw [this] at h1
      linarith
  refine ⟨⟨_, hext⟩, hval, secondBranch_mem_source B τ _ hsrc (by rw [hval]; exact h2), hval,
    extChart_mem_source hsrc⟩

/-- **The planar form of a fibre differential.** -/
def toPlanar : Stokes.PlanarForm τ.value where
  f := flatF (extRes ω)
  h := coefficient ω (Sum.inr ())
  hf := (flatF_differentiableOn (extRes ω)).mono dom_subset_ext
  hh := (coefficient_holomorphic ω (Sum.inr ())).mono NA_subset_neck
  per_re y _ := by
    rw [show ((5 / 4 : ℝ) : ℂ) + y * I = (((1 / 4 : ℝ) : ℂ) + y * I) + 1 by push_cast; ring]
    exact flatF_periodic _ one_mem_lat
  per_im x _ := by
    rw [show (x : ℂ) + ((5 / 4 : ℝ) : ℂ) * I = ((x : ℂ) + ((1 / 4 : ℝ) : ℂ) * I) + I by
      push_cast; ring]
    exact flatF_periodic _ I_mem_lat
  comp₁ z h1 h2 := by
    obtain ⟨x, hx, hxb, hxc, hxs⟩ := first_point (τ := τ) h1 h2
    have hov := arbitrary_first_overlap (torusBase 1 one_pos) τ (torusBaseAtlas 1 one_pos) hc hf hs
      ω markedFirst rfl x hxb
    rw [hx] at hov
    rw [← hov, ← coefficient_extRes, coefficient_eq_flatCoeff _ markedFirst
      (by rw [← hxc]; exact ((extAtlas 1 one_pos).chart markedFirst).map_source hxs)]
    simp [flatCoeff, flat, chartShift, chartScale, eps_one, pt₁_one_Pt1]
  comp₂ z h1 h2 := by
    obtain ⟨x, hx, hxb, hxc, hxs⟩ := second_point (τ := τ) h1 h2
    have hov := arbitrary_second_overlap (torusBase 1 one_pos) τ (torusBaseAtlas 1 one_pos) hc hf
      hs ω markedSecond rfl x hxb
    rw [hx, ← coefficient_extRes, coefficient_eq_flatCoeff _ markedSecond
      (by rw [← hxc]; exact ((extAtlas 1 one_pos).chart markedSecond).map_source hxs)] at hov
    simp only [flatCoeff, flat, chartShift, chartScale, eps_one, pt₂_one_Pt2] at hov
    push_cast at hov ⊢
    rw [hov]
    ring

end Planar

/-! ### The planar periods of the Fay forms are Codex's periods -/

section Periods

variable (m : ℕ) (j : Unit ⊕ Unit)

theorem toPlanar_A1 : (toPlanar (pz1Form m j)).A1 = (pz1Acyc m pzU₁).integral (pz1Form m j) := by
  change _ = (aChain 1 one_pos).integral (extRes (pz1Form m j))
  rw [integral_eq_flat, aChain_integral]
  rfl

theorem toPlanar_B1 : (toPlanar (pz1Form m j)).B1 = pz1Ω m pzU₁ j := by
  change _ = (bChain 1 one_pos).integral (extRes (pz1Form m j))
  rw [integral_eq_flat, bChain_integral]
  rw [show (1 : ℝ) / 4 = 1 / 4 from rfl, show (5 * 1 / 4 : ℝ) = 5 / 4 by norm_num]
  rfl

theorem corePoint_eq (τ : Parameter) :
    corePoint τ = fun t : ℝ => circleMap 0 τ.coreRadius (2 * Real.pi * t) := by
  funext t
  simp only [corePoint, ArithCoh.Jorgenson.Degeneration.Cylinder.angularMode,
    ArithCoh.Jorgenson.Degeneration.Cylinder.frequency, circleMap, zero_add]
  push_cast
  ring_nf

/-- The core period is the circle integral at the core radius. -/
theorem period_core (τ : Parameter) (h : ℂ → ℂ) :
    (∫ t in (0 : ℝ)..1, deriv (corePoint τ) t • h (corePoint τ t)) =
      ∮ z in C(0, τ.coreRadius), h z := by
  rw [corePoint_eq]
  set R := τ.coreRadius
  set g : ℝ → ℂ := fun θ => deriv (circleMap 0 R) θ • h (circleMap 0 R θ)
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => circleMap 0 R (2 * Real.pi * t)) t =
      deriv (circleMap 0 R) (2 * Real.pi * t) * (2 * Real.pi) := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun t : ℝ => circleMap 0 R (2 * Real.pi * t))
        ((2 * Real.pi) • (circleMap 0 R (2 * Real.pi * t) * I)) t :=
      (hasDerivAt_circleMap 0 R (2 * Real.pi * t)).scomp t h1
    rw [h2.deriv, deriv_circleMap, Complex.real_smul]
    push_cast
    ring
  have e : (fun t : ℝ => deriv (fun t : ℝ => circleMap 0 R (2 * Real.pi * t)) t •
      h (circleMap 0 R (2 * Real.pi * t))) = fun t => ((2 * Real.pi : ℝ) : ℂ) * g (2 * Real.pi * t) := by
    funext t
    simp only [hd, g, smul_eq_mul]
    push_cast
    ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
    (fun θ => g θ) (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  simp only [mul_zero, mul_one, circleIntegral, g]
  rw [Complex.real_smul]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  push_cast
  field_simp

theorem toPlanar_A2 : (toPlanar (pz1Form m j)).A2 = (pz1Acyc m pzU₂).integral (pz1Form m j) := by
  change _ = (coreChartChain (torusBase 1 one_pos) (pzN₁.parameter m) (torusBaseAtlas 1 one_pos)
    _ _ _).integral (pz1Form m j)
  rw [coreChartChain_integral]
  unfold period
  rw [period_core]
  set τ := pzN₁.parameter m
  have hτ0 : τ.value ≠ 0 := τ.nonzero
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr hτ0
  have hR1 := τ.norm_lt_coreRadius
  have hR2 := τ.coreRadius_lt_quarter
  have hhol := (toPlanar (pz1Form m j)).hh
  change (∮ z in C(0, 1 / 2), coefficient (pz1Form m j) (Sum.inr ()) z) = _
  have hsub : closedBall (0 : ℂ) (1 / 2) \ ball 0 τ.coreRadius ⊆ Stokes.NA τ.value := by
    intro z hz
    obtain ⟨h1, h2⟩ := hz
    rw [mem_closedBall, dist_zero_right] at h1
    rw [mem_ball, dist_zero_right, not_lt] at h2
    refine ⟨?_, ?_⟩ <;> simp only [sub_zero] <;> linarith
  apply circleIntegral_eq_of_differentiable_on_annulus_off_countable τ.coreRadius_pos
    (by linarith) countable_empty (hhol.continuousOn.mono hsub)
  intro z hz
  have hz' : z ∈ Stokes.NA τ.value :=
    hsub ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩
  exact (hhol z hz').differentiableAt ((Stokes.isOpen_annulus 0 _ 1).mem_nhds hz')

theorem cW_eq : cW 1 (1 / 2) = Stokes.PlanarForm.cutW := by
  funext k
  fin_cases k <;> apply Complex.ext <;>
    simp [cW, Stokes.PlanarForm.cutW, eps_one, pt₁, pt₂, Stokes.Pt1, Stokes.Pt2] <;> norm_num

theorem cD_eq : cD 1 = Stokes.PlanarForm.cutD := by
  funext k
  fin_cases k <;> apply Complex.ext <;>
    simp [cD, Stokes.PlanarForm.cutD, eps_one]

/-- The neck path of Codex's crossing cycle. -/
abbrev pz1γ : ℝ → ℂ := neckCrossing (pzN₁.parameter m) (1 / 2)

theorem toPlanar_B2 : (toPlanar (pz1Form m j)).B2 (pz1γ m) = pz1Ω m pzU₂ j := by
  change _ = ((pzP₁.crossing).chartChain (torusBase 1 one_pos) (pzN₁.parameter m)
    (torusBaseAtlas 1 one_pos) _ _ _).integral (pz1Form m j)
  rw [CrossingArc.chartChain_integral, integral_exteriorChartChain]
  change _ = (cChain 1 one_pos (1 / 2) pairZero_hr₁ pairZero_hr1₁).integral
    (extRes (pz1Form m j)) + _
  rw [integral_eq_flat, cChain, segChain_integral, cW_eq, cD_eq]
  unfold Stokes.PlanarForm.B2 period
  simp only [smul_eq_mul]
  rfl

end Periods

/-! ### The realization and (α′) -/

/-- **The planar realization of the Fay forms of the `m`-th fibre.** -/
def pz1Realization (m : ℕ) : PZ1PlanarRealization m where
  form j := toPlanar (pz1Form m j)
  γ := pz1γ m
  γ_smooth := neckCrossing_smooth _ _
  γ_zero := by rw [pz1γ, neckCrossing_zero _ _ (by norm_num)]; push_cast; ring
  γ_one := by
    rw [pz1γ, neckCrossing_one _ _ (by norm_num)]
    push_cast
    field_simp
  γ_mem := by
    intro t ht
    have h := neckCrossing_mem (pzN₁.parameter m) (1 / 2) (by norm_num) (by norm_num)
      (by linarith [(pzN₁.parameter m).small]) ht
    change ‖(pzN₁.parameter m).value‖ < ‖neckCrossing (pzN₁.parameter m) (1 / 2) t‖ ∧
      ‖neckCrossing (pzN₁.parameter m) (1 / 2) t‖ < 1 at h
    show ‖pz1τ m‖ < ‖pz1γ m t - 0‖ ∧ ‖pz1γ m t - 0‖ < 1
    rw [sub_zero]
    exact h
  A1_eq j := toPlanar_A1 m j
  A2_eq j := toPlanar_A2 m j
  B1_eq j := toPlanar_B1 m j
  B2_eq j := toPlanar_B2 m j

/-- **(α′) The B-period matrix of the plumbed genus-2 fibre is symmetric**, for every `m`. -/
theorem pz1_periodSymm (m : ℕ) : PZ1PeriodSymm m :=
  pz1_periodSymm_of_realization m (pz1Realization m)

/-- **`I₁` from the area identity and lattice periods alone.** -/
theorem pairZeroSyncFayCore_I₁Prop_of_area_lattice (hβ : ∀ᶠ m in atTop, PZ1AreaBasis m)
    (hγ : ∀ᶠ m in atTop, PZ1LatticePeriods m) : pairZeroSyncFayCore.I₁Prop :=
  pairZeroSyncFayCore_I₁Prop_of_fay (Eventually.of_forall pz1_periodSymm) hβ hγ

end ArithCoh.Jorgenson.Degeneration.PairZero
