module

public import RequestProject.Jorgenson.Degeneration.TowerChordOpenSeed
public import RequestProject.Jorgenson.Degeneration.TowerFayFinalAssembly
public import RequestProject.Jorgenson.Degeneration.FayRegularReconstruction
public import RequestProject.Jorgenson.Degeneration.TowerDualOldGenus

/-!
# Route D §5: `LiftBilinearMarkedR` proved, and `FayBaseDataEv` unconditionally

**`bilinear_of_seeds`** (generic form of `LiftBilinearMarkedR`): on a compact surface with the
Hodge input, for a symplectic marking `mF` whose loops avoid the radial segments of a marked pair
`Bc`, normalized seeds `N` on `Bc` whose first-kind seeds are restrictions of global differentials
`Ωg`, old A-loops, B-loops `bE` in the exterior and a crossing arc `c` avoiding the loops:

  `∫_{bE i} ω₃ = ∫_c ω_i + regularCrossingLimit a₀ r`.

Proof (`TOWER_INTERSECTION_DESIGN.md` §5): the chord path `Γ_c` = radial chord `[0, r]` in the second
chart, a near chord realization of `c`, radial chord `[r, 0]` in the first chart
(`chordRealizable_open_near`, all supports off the loops); the seed `ω₃` extended into the disks is a
third-kind differential (`thirdKindOfSeed`); exact reciprocity (`period_b_eq_pathPeriod`) gives
`B_i ω₃ = pathPeriod Γ_c ω_i`; the three pieces are the radial primitives
(`coefficientPrimitive`, `regularCrossingLimit`) and `∫_c ω_i`.

* **`liftBilinearMarkedR_proved : LiftBilinearMarkedR`**;
* **`towerFayBaseDataEv_uncond : ∃ S : SupplyOfPairs, Nonempty (FayBaseDataEv S)`**.
-/

@[expose] public noncomputable section

open Set Complex Filter Metric TopologicalSpace
open scoped Topology ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerChordOpen

open ArithCoh.Theta ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.KernelSewing
  ArithCoh.Jorgenson.Degeneration.FibreMarking ArithCoh.Jorgenson.Degeneration.TowerFay2
  ArithCoh.Jorgenson.Degeneration.TowerFay3 ArithCoh.Jorgenson.Degeneration.TowerDualForms
  ArithCoh.Jorgenson.Degeneration.TowerDual

variable {X : Type} [TopologicalSpace X] [T2Space X] {S : FiniteHolAtlas X}

theorem integral_cast {n n' : ℕ} (h : n = n') (C : ChartChain S n) (C' : ChartChain S n')
    (hC : h ▸ C = C') (w0 : Differential S ℂ) : C.integral w0 = C'.integral w0 := by
  subst h
  subst hC
  rfl

/-! ### Radial chains -/

/-- The straight chain `t ↦ a + t (b − a)` (real points) in chart `e`. -/
def segChain (e : S.ι) (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hdisk : closedBall (0 : ℂ) 1 ⊆ (S.chart e).target) : ChartChain S 0 where
  index _ := e
  curve _ t := ((a + t * (b - a) : ℝ) : ℂ)
  smooth _ := ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  mem _ t ht := by
    rw [uIcc_of_le zero_le_one] at ht
    apply hdisk
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, ht.1, ht.2]
  join k := k.elim0

theorem seg_lt_one {a b t : ℝ} (ha1 : a < 1) (hb1 : b < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    a + t * (b - a) < 1 := by
  set m := min (1 - a) (1 - b)
  have hm : 0 < m := lt_min (by linarith) (by linarith)
  have h1 : m ≤ 1 - a := min_le_left _ _
  have h2 : m ≤ 1 - b := min_le_right _ _
  nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 h1), mul_nonneg ht.1 (sub_nonneg.2 h2)]

theorem segChain_curve_mem {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : a + t * (b - a) ∈ Icc (0 : ℝ) 1 := by
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, ht.1, ht.2]

theorem segChain_start {e : S.ι} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hdisk : closedBall (0 : ℂ) 1 ⊆ (S.chart e).target) :
    (segChain (S := S) e a b ha hb hdisk).start = (S.chart e).symm (a : ℂ) := by
  simp [ChartChain.start, segChain]

theorem segChain_finish {e : S.ι} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hdisk : closedBall (0 : ℂ) 1 ⊆ (S.chart e).target) :
    (segChain (S := S) e a b ha hb hdisk).finish = (S.chart e).symm (b : ℂ) := by
  simp [ChartChain.finish, segChain]

/-- The image of a segment chain with `a, b < 1` lies on the radial segment of the chart. -/
theorem segChain_image {e : S.ι} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hdisk : closedBall (0 : ℂ) 1 ⊆ (S.chart e).target) (ha1 : a < 1) (hb1 : b < 1) :
    chainImage (segChain (S := S) e a b ha hb hdisk) ⊆ radialSeg (S.chart e) := by
  intro x hx
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hx
  exact ⟨a + t * (b - a), ⟨(segChain_curve_mem ha hb ht).1, seg_lt_one ha1 hb1 ht⟩, rfl⟩

/-- The integral of a form along a segment chain, by a disk primitive. -/
theorem segChain_integral {e : S.ι} {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hdisk : closedBall (0 : ℂ) 1 ⊆ (S.chart e).target) (ha1 : a < 1) (hb1 : b < 1)
    (w0 : Differential S ℂ) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (ball 0 1))
    (hω : ∀ z : ℂ, ‖z‖ < 1 → coefficient w0 e z = F z) :
    (segChain (S := S) e a b ha hb hdisk).integral w0 =
      diskPrimitive F hF (b : ℂ) - diskPrimitive F hF (a : ℂ) := by
  set C := segChain (S := S) e a b ha hb hdisk
  have hmem : MapsTo (C.curve 0) (uIcc (0 : ℝ) 1) (ball 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h := segChain_curve_mem ha hb ht
    rw [mem_ball, dist_zero_right]
    change ‖((a + t * (b - a) : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
    exact seg_lt_one ha1 hb1 ht
  have hP := diskPrimitive_integral F hF (C.curve 0) (C.smooth 0) hmem
  rw [ChartChain.integral, Fin.sum_univ_one, period]
  have h1 : C.curve 0 1 = (b : ℂ) := by simp [C, segChain]
  have h0 : C.curve 0 0 = (a : ℂ) := by simp [C, segChain]
  rw [h1, h0] at hP
  rw [← hP]
  refine intervalIntegral.integral_congr fun t ht => ?_
  change deriv (C.curve 0) t • coefficient w0 e (C.curve 0 t) = F (C.curve 0 t) * deriv (C.curve 0) t
  have hn : ‖C.curve 0 t‖ < 1 := by simpa using hmem ht
  rw [hω _ hn, smul_eq_mul, mul_comm]

/-! ### The first-kind seeds near the disks -/

/-- A first-kind seed which is the restriction of a global differential agrees with its regular part on
the whole open unit disk of the second chart (identity theorem). -/
theorem coeff_eq_seedRegular_second {B : BaseCharts X} {e₁ e₂ : S.ι}
    (Dj : FixedScalarKernelData B S e₁ e₂) (Ωg : Differential S ℂ)
    (hseed : Dj.seed = restrict Ωg B.exterior B.exterior_nonempty) (hres : Dj.residue = 0)
    {z : ℂ} (hz : ‖z‖ < 1) : coefficient Ωg e₂ z = Dj.seedRegular 1 z := by
  have hball : ball (0 : ℂ) 1 ⊆ (S.chart e₂).target := by
    rw [Dj.second_chart]; exact ball_subset_closedBall.trans B.second_disk
  have hF : AnalyticOnNhd ℂ (coefficient Ωg e₂) (ball 0 1) :=
    ((coefficient_holomorphic Ωg e₂).mono hball).analyticOnNhd isOpen_ball
  have hG : AnalyticOnNhd ℂ (Dj.seedRegular 1) (ball 0 1) :=
    ((Dj.seedRegular_holomorphic 1).mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have h0 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball, dist_zero_right]; norm_num
  have hev : coefficient Ωg e₂ =ᶠ[𝓝 (1 / 2 : ℂ)] Dj.seedRegular 1 := by
    filter_upwards [ball_mem_nhds (1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with u hu
    rw [mem_ball, dist_eq_norm] at hu
    have hu1 : ‖u‖ < 1 := by
      have := norm_le_norm_add_norm_sub' u (1 / 2 : ℂ)
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith [norm_sub_rev u (1 / 2 : ℂ)]
    have hu4 : 1 / 4 < ‖u‖ := by
      have := norm_sub_norm_le (1 / 2 : ℂ) u
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith [norm_sub_rev u (1 / 2 : ℂ)]
    have hut : u ∈ B.second.target := B.second_disk (by simpa using hu1.le)
    have hsrc : B.second.symm u ∈ B.second.source := B.second.map_target hut
    have hcoord : B.second (B.second.symm u) = u := B.second.right_inv hut
    have hext : B.second.symm u ∈ B.exterior :=
      B.second_outer_mem_exterior hsrc (by rw [hcoord]; exact hu4)
    have := Dj.seed_second ⟨_, hext⟩ hsrc (by rw [hcoord]; exact hu1)
    simp only [hcoord, hres, neg_zero, zero_div, zero_add] at this
    rw [hseed, coefficient_restrict] at this
    exact this
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_ball 0 1).isPreconnected h0 hev
    (by rwa [mem_ball, dist_zero_right])

theorem coeff_eq_seedRegular_first {B : BaseCharts X} {e₁ e₂ : S.ι}
    (Dj : FixedScalarKernelData B S e₁ e₂) (Ωg : Differential S ℂ)
    (hseed : Dj.seed = restrict Ωg B.exterior B.exterior_nonempty) (hres : Dj.residue = 0)
    {z : ℂ} (hz : ‖z‖ < 1) : coefficient Ωg e₁ z = Dj.seedRegular 0 z := by
  have hball : ball (0 : ℂ) 1 ⊆ (S.chart e₁).target := by
    rw [Dj.first_chart]; exact ball_subset_closedBall.trans B.first_disk
  have hF : AnalyticOnNhd ℂ (coefficient Ωg e₁) (ball 0 1) :=
    ((coefficient_holomorphic Ωg e₁).mono hball).analyticOnNhd isOpen_ball
  have hG : AnalyticOnNhd ℂ (Dj.seedRegular 0) (ball 0 1) :=
    ((Dj.seedRegular_holomorphic 0).mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have h0 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball, dist_zero_right]; norm_num
  have hev : coefficient Ωg e₁ =ᶠ[𝓝 (1 / 2 : ℂ)] Dj.seedRegular 0 := by
    filter_upwards [ball_mem_nhds (1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with u hu
    rw [mem_ball, dist_eq_norm] at hu
    have hu1 : ‖u‖ < 1 := by
      have := norm_le_norm_add_norm_sub' u (1 / 2 : ℂ)
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith [norm_sub_rev u (1 / 2 : ℂ)]
    have hu4 : 1 / 4 < ‖u‖ := by
      have := norm_sub_norm_le (1 / 2 : ℂ) u
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith [norm_sub_rev u (1 / 2 : ℂ)]
    have hut : u ∈ B.first.target := B.first_disk (by simpa using hu1.le)
    have hsrc : B.first.symm u ∈ B.first.source := B.first.map_target hut
    have hcoord : B.first (B.first.symm u) = u := B.first.right_inv hut
    have hext : B.first.symm u ∈ B.exterior :=
      B.first_outer_mem_exterior hsrc (by rw [hcoord]; exact hu4)
    have := Dj.seed_first ⟨_, hext⟩ hsrc (by rw [hcoord]; exact hu1)
    simp only [hcoord, hres, zero_div, zero_add] at this
    rw [hseed, coefficient_restrict] at this
    exact this
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_ball 0 1).isPreconnected h0 hev
    (by rwa [mem_ball, dist_zero_right])

/-! ### The generic coupling identity -/

variable [CompactSpace X]

/-- **Route D §5, generic form of `LiftBilinearMarkedR`.** -/
theorem bilinear_of_seeds (hH : HodgeDecompositionExistsSmooth S) {B : BaseCharts X}
    {e₁ e₂ : S.ι} {κ : Type} [Fintype κ] [DecidableEq κ] (mF : SymplecticMarking S κ)
    (hrad : ∀ x, Disjoint (chainImage (markingLoops mF x).chain) (pairRadial B))
    (N : NormalizedSeedCollection (ι := κ) B S e₁ e₂) (Ωg : κ → Differential S ℂ)
    (hN : ∀ a, (N.data (Sum.inl a)).seed = restrict (Ωg a) B.exterior B.exterior_nonempty)
    (hA : ∀ a, ∃ γ : EmbeddedLoop (openAtlas S B.exterior B.exterior_nonempty),
      mF.a a = toBaseLoop _ _ _ γ ∧ ∃ h : γ.len = N.oldSegments a, h ▸ γ.chain = N.oldA a)
    (bE : κ → EmbeddedLoop (openAtlas S B.exterior B.exterior_nonempty))
    (hb : ∀ i, mF.b i = toBaseLoop _ _ _ (bE i))
    (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) (c : CrossingArc B S r hr hr1)
    (hc : ∀ i, Disjoint (chainImage (toBaseChain _ _ _ c.chain)) (loopImage (mF.a i)) ∧
      Disjoint (chainImage (toBaseChain _ _ _ c.chain)) (loopImage (mF.b i))) (i : κ) :
    (bE i).chain.integral (N.data (Sum.inr ())).seed =
      c.chain.integral (N.data (Sum.inl i)).seed +
        regularCrossingLimit (N.fixed (Sum.inl i)).seedCoefficients r := by
  classical
  set D := N.data (Sum.inr ())
  have hres : D.residue = kap := by
    rw [N.seedResidues, if_pos rfl, kap]
  have hres0 : ∀ j, (N.data (Sum.inl j)).residue = 0 := fun j => by
    rw [N.seedResidues, if_neg (by simp)]
  -- the loops
  set K : Set X := ⋃ x, (chainImage (mF.a x).chain ∪ chainImage (mF.b x).chain)
  have hK : IsCompact K := isCompact_iUnion fun x =>
    (isCompact_chainImage _).union (isCompact_chainImage _)
  set U : Set X := Kᶜ
  have hU : IsOpen U := hK.isClosed.isOpen_compl
  have hmemU : ∀ {Y : Set X}, (∀ x, Disjoint Y (chainImage (mF.a x).chain) ∧
      Disjoint Y (chainImage (mF.b x).chain)) → Y ⊆ U := by
    intro Y hY y hy hyK
    obtain ⟨x, hx⟩ := mem_iUnion.1 hyK
    rcases hx with hx | hx
    · exact Set.disjoint_left.1 (hY x).1 hy hx
    · exact Set.disjoint_left.1 (hY x).2 hy hx
  have hradU : ∀ x, Disjoint (pairRadial B) (chainImage (mF.a x).chain) ∧
      Disjoint (pairRadial B) (chainImage (mF.b x).chain) := fun x =>
    ⟨(hrad (Sum.inl x)).symm, (hrad (Sum.inr x)).symm⟩
  -- the three chains
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hr1.le⟩
  have hd₂ : closedBall (0 : ℂ) 1 ⊆ (S.chart e₂).target := by
    rw [D.second_chart]; exact B.second_disk
  have hd₁ : closedBall (0 : ℂ) 1 ⊆ (S.chart e₁).target := by
    rw [D.first_chart]; exact B.first_disk
  set C₂ := segChain (S := S) e₂ 0 r h0 hrI hd₂
  set C₁ := segChain (S := S) e₁ r 0 hrI h0 hd₁
  set C₀ := toBaseChain S B.exterior B.exterior_nonempty c.chain
  have hC₂U : chainImage C₂ ⊆ U := fun y hy => hmemU (fun x => ⟨
      Set.disjoint_of_subset_left (by rw [pairRadial, ← D.second_chart]; exact subset_union_right)
        (hradU x).1,
      Set.disjoint_of_subset_left (by rw [pairRadial, ← D.second_chart]; exact subset_union_right)
        (hradU x).2⟩) (segChain_image h0 hrI hd₂ one_pos hr1 hy)
  have hC₁U : chainImage C₁ ⊆ U := fun y hy => hmemU (fun x => ⟨
      Set.disjoint_of_subset_left (by rw [pairRadial, ← D.first_chart]; exact subset_union_left)
        (hradU x).1,
      Set.disjoint_of_subset_left (by rw [pairRadial, ← D.first_chart]; exact subset_union_left)
        (hradU x).2⟩) (segChain_image hrI h0 hd₁ hr1 one_pos hy)
  have hC₀U : chainImage C₀ ⊆ U := hmemU hc
  obtain ⟨ι₂, _, s₂, hp₂, hs₂, hb₂⟩ := chordRealizable_open_near C₂ hU hC₂U
  obtain ⟨ι₀, _, s₀, hp₀, hs₀, hb₀⟩ := chordRealizable_open_near C₀ hU hC₀U
  obtain ⟨ι₁, _, s₁, hp₁, hs₁, hb₁⟩ := chordRealizable_open_near C₁ hU hC₁U
  -- endpoints
  have hst₂ : C₂.start = q₂ B := by
    rw [segChain_start, q₂, D.second_chart]; simp
  have hfi₂ : C₂.finish = C₀.start := by
    rw [segChain_finish, toBaseChain_start, c.start_eq, D.second_chart]; rfl
  have hfi₀ : C₀.finish = C₁.start := by
    rw [segChain_start, toBaseChain_finish, c.finish_eq, D.first_chart]; rfl
  have hfi₁ : C₁.finish = q₁ B := by
    rw [segChain_finish, q₁, D.first_chart]; simp
  have hbd : HasBoundary (Sum.elim s₂ (Sum.elim s₀ s₁)) (q₂ B) (q₁ B) := by
    rw [← hst₂, ← hfi₁]
    exact hb₂.sum (hfi₂ ▸ (hb₀.sum (hfi₀ ▸ hb₁)))
  have hne : q₂ B ≠ q₁ B := fun h => Set.disjoint_left.1 B.disjoint
    (show q₁ B ∈ B.first.source from B.first.map_target zero_mem_first)
    (h ▸ (show q₂ B ∈ B.second.source from B.second.map_target zero_mem_second))
  set P := ChordPath.ofBoundary _ hne hbd
  have hPsupp : P.supp ⊆ U := by
    rw [supp_ofBoundary, chordsSupp_sum, chordsSupp_sum]
    exact union_subset hs₂ (union_subset hs₀ hs₁)
  set T₃ := thirdKindOfSeed hres P rfl rfl
  -- the loops avoid the chord supports
  have hsupp : ∀ x, Disjoint (chainImage (mF.a x).chain) P.supp ∧
      Disjoint (chainImage (mF.b x).chain) P.supp := fun x =>
    ⟨Set.disjoint_left.2 fun y hy hy' => hPsupp hy' (mem_iUnion.2 ⟨x, Or.inl hy⟩),
      Set.disjoint_left.2 fun y hy hy' => hPsupp hy' (mem_iUnion.2 ⟨x, Or.inr hy⟩)⟩
  -- A-periods
  have hAper : ∀ x, T₃.period (mF.a x).chain = 0 := by
    intro x
    obtain ⟨γ, hγ, h, hγc⟩ := hA x
    rw [hγ]
    change T₃.period (toBaseChain S B.exterior B.exterior_nonempty γ.chain) = 0
    rw [period_toBaseChain, integral_cast h γ.chain (N.oldA x) hγc, N.seedAPeriods, if_neg]
    simp
  -- the holomorphic form
  set f := differentialToHolForm S (Ωg i)
  have hf : ∀ x, mF.A x f = if x = i then 1 else 0 := by
    intro x
    obtain ⟨γ, hγ, h, hγc⟩ := hA x
    change chartChainIntegral S (mF.a x).chain f = _
    rw [chartChainIntegral_differentialToHolForm, hγ]
    change (toBaseChain S B.exterior B.exterior_nonempty γ.chain).integral (Ωg i) = _
    rw [toBaseChain_integral, ← hN, integral_cast h γ.chain (N.oldA x) hγc, N.seedAPeriods]
    simp
  have key := T₃.period_b_eq_pathPeriod hH mF hsupp hAper f i hf
  rw [hb i] at key
  change T₃.period (toBaseChain S B.exterior B.exterior_nonempty (bE i).chain) = _ at key
  rw [period_toBaseChain, pathPeriod_ofBoundary, chordsPeriod_sum, chordsPeriod_sum, hp₂, hp₀,
    hp₁] at key
  rw [key]
  -- the three pieces
  have hhol : ∀ {n : ℕ} (C : ChartChain S n),
      C.integral (holFormToDifferential S f) = C.integral (Ωg i) :=
    fun C => chartChainIntegral_differentialToHolForm S C (Ωg i)
  rw [hhol, hhol, hhol, toBaseChain_integral, ← hN]
  set a₀ := (N.fixed (Sum.inl i)).seedCoefficients
  have hreg : ∀ (k : Fin 2) {z : ℂ}, ‖z‖ < 1 →
      (N.data (Sum.inl i)).seedRegular k z = coefficientFunction a₀ k z := fun k z hz =>
    regularFunction_eq_of_circleCoefficients _ a₀ k
      ((N.data (Sum.inl i)).seedRegular_holomorphic k)
      (fun n => (N.fixed (Sum.inl i)).seedCoefficients_eq k n) hz
  have hI₂ : C₂.integral (Ωg i) = coefficientPrimitive a₀ 1 r := by
    rw [segChain_integral h0 hrI hd₂ one_pos hr1 (Ωg i) (coefficientFunction a₀ 1)
      (coefficientFunction_holomorphic a₀ 1) (fun z hz => by
        rw [coeff_eq_seedRegular_second _ (Ωg i) (hN i) (hres0 i) hz, hreg 1 hz])]
    simp [coefficientPrimitive]
  have hI₁ : C₁.integral (Ωg i) = -coefficientPrimitive a₀ 0 r := by
    rw [segChain_integral hrI h0 hd₁ hr1 one_pos (Ωg i) (coefficientFunction a₀ 0)
      (coefficientFunction_holomorphic a₀ 0) (fun z hz => by
        rw [coeff_eq_seedRegular_first _ (Ωg i) (hN i) (hres0 i) hz, hreg 0 hz])]
    simp [coefficientPrimitive]
  rw [hI₂, hI₁, regularCrossingLimit]
  ring

end ArithCoh.Jorgenson.Degeneration.TowerChordOpen

namespace ArithCoh.Jorgenson.Degeneration.TowerFayFinal

open ArithCoh.Jorgenson.Degeneration.TowerChordOpen ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.TowerFay2
  ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2

attribute [local instance] fiberChartedSpace

/-- **`LiftBilinearMarkedR` holds** (route D §5). -/
theorem liftBilinearMarkedR_proved : LiftBilinearMarkedR := by
  intro g d L T m R mF hrad hH N hN hA bE hb _ r hr hr1 c hc i
  exact bilinear_of_seeds hH mF hrad N
    (fun a => T.base.N.form L.hcharts L.hfirst L.hsecond m a) hN hA bE hb r hr hr1 c hc i

/-- **`FayBaseDataEv` for a synchronized supply of pairs, unconditionally.** -/
theorem towerFayBaseDataEv_uncond : ∃ S : SupplyOfPairs, Nonempty (FayBaseDataEv S) :=
  nonempty_towerFayBaseDataEv_of_R liftBilinearMarkedR_proved

end ArithCoh.Jorgenson.Degeneration.TowerFayFinal
