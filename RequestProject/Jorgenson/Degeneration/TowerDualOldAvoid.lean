module

public import RequestProject.Jorgenson.Degeneration.TowerDualFormsResidual
public import RequestProject.Jorgenson.Degeneration.TowerFay2GeomNeck

/-!
# Route D residual (c′) proved: `BNewAvoidsOld`

On the `m`-th fibre, a neck closure `bNew` of the base arc (`Closes`) misses the pushed old loops:

* its pushed arc segments are exterior points of the arc, which misses the old loops in the base
  (`arcB_cut`, through the injectivity of `exteriorInclusion`);
* its neck segment is the real positive neck crossing `ρ ∈ [s/r, r]` (`τ = s > 0`); a point of it
  glued to an exterior point lies on the radial segments `R.first.symm [0, 1)` or
  `R.second.symm [0, 1)`, which the old loops avoid (`RadialAvoid.loopsB`).
-/

@[expose] public noncomputable section

open Set Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDualForms

open ArithCoh.Theta ArithCoh.Jorgenson.Surface
  ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.PairTower
  ArithCoh.Jorgenson.Degeneration.TowerFay2 ArithCoh.Jorgenson.Degeneration.TowerFay3
  ArithCoh.Jorgenson.Degeneration.TowerDual ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairZero ArithCoh.Jorgenson.Degeneration.MarkingLift
  ArithCoh.Jorgenson.Degeneration.Differentials

attribute [local instance] fiberChartedSpace

section Generic

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {r₁ r₂ : S.ι}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hr₁ : S.chart r₁ = R.first) (hr₂ : S.chart r₂ = R.second) (τ : Parameter)

/-- The points of a pushed exterior chain are pushed points of the base chain. -/
theorem mem_chainImage_exteriorChartChain {n : ℕ}
    (C : ChartChain (openAtlas S R.exterior R.exterior_nonempty) n) {y : Fiber R τ}
    (hy : y ∈ chainImage (exteriorChartChain τ hcharts (hr₁ ▸ hcharts r₁) (hr₂ ▸ hcharts r₂) C)) :
    ∃ x : R.exterior, y = exteriorInclusion R τ x ∧
      (x : X) ∈ chainImage (toBaseChain S R.exterior R.exterior_nonempty C) := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hy
  obtain ⟨t, ht, rfl⟩ := hk
  refine ⟨((openAtlas S R.exterior R.exterior_nonempty).chart (C.index k)).symm (C.curve k t),
    rfl, mem_iUnion.mpr ⟨k, t, ht, ?_⟩⟩
  exact (openChart_symm_val S R.exterior R.exterior_nonempty _
    (C.mem k (by simpa only [uIcc_of_le zero_le_one] using ht))).symm

variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S R r hr hr1)

/-- **The points of a neck closure**: pushed arc points, or neck points on the crossing. -/
theorem mem_chainImage_of_closes {bNew : EmbeddedLoop (pairFib hcharts hr₁ hr₂ τ)}
    (hc : Closes hcharts hr₁ hr₂ A τ bNew) {y : Fiber R τ} (hy : y ∈ chainImage bNew.chain) :
    (∃ x : R.exterior, y = exteriorInclusion R τ x ∧ (x : X) ∈ A.image) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, ∃ hz : neckCrossing τ r u ∈ τ.neck,
        y = neckInclusion R τ ⟨neckCrossing τ r u, hz⟩ := by
  obtain ⟨h, hidx, hlast, φ, hφ0, hφ1, -, hφm, hφc⟩ := hc
  obtain ⟨k, hk⟩ := mem_iUnion.mp hy
  obtain ⟨t, ht, rfl⟩ := hk
  set k' := Fin.cast (congrArg (· + 1) h) k with hk'
  have hkk : k = Fin.cast (congrArg (· + 1) h.symm) k' := by ext; simp [hk']
  clear_value k'
  subst hkk
  rcases Fin.eq_castSucc_or_eq_last k' with ⟨j, rfl⟩ | rfl
  · left
    rw [(hidx j).1, (hidx j).2]
    exact ⟨_, rfl, arc_mem_image A j ht⟩
  · right
    have hu : φ t ∈ Icc (0 : ℝ) 1 := by
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      exact ⟨hφ0 ▸ hφm.monotoneOn h0 ht ht.1, hφ1 ▸ hφm.monotoneOn ht h1 ht.2⟩
    have hz : neckCrossing τ r (φ t) ∈ τ.neck :=
      neckCrossing_mem τ r (by linarith) hr1 (by linarith [τ.small]) hu
    refine ⟨φ t, hu, hz, ?_⟩
    rw [hlast, hφc]
    exact pairFib_inr_symm hcharts hr₁ hr₂ τ hz

/-- **A real neck crossing point glued to an exterior point lies on a radial segment.** -/
theorem exterior_eq_crossing_mem_pairRadial (hr : 1 / 4 < r) (hr1 : r < 1) {s : ℝ}
    (hs : τ.value = s) (hs0 : 0 < s)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hz : neckCrossing τ r u ∈ τ.neck) {x : R.exterior}
    (hx : exteriorInclusion R τ x = neckInclusion R τ ⟨neckCrossing τ r u, hz⟩) :
    (x : X) ∈ pairRadial R := by
  have hr0 : 0 < r := by linarith
  have hL : nL s r < 0 := nL_neg hs0 (s_lt_r_sq τ hs r hr)
  set ρ := r * Real.exp (nL s r * u) with hρ
  have hnk : neckCrossing τ r u = (ρ : ℂ) := neckCrossing_real τ hs hs0 r hr u
  have hρpos : 0 < ρ := by positivity
  have hρle : ρ ≤ r := by
    have : Real.exp (nL s r * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
    nlinarith
  have hexpL : Real.exp (nL s r) = s / r ^ 2 := by
    rw [nL, Real.exp_sub, Real.exp_log hs0, show 2 * Real.log r = Real.log (r ^ 2) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
  have hρge : s / r ≤ ρ := by
    have h1 : Real.exp (nL s r) ≤ Real.exp (nL s r * u) :=
      Real.exp_le_exp.mpr (by nlinarith [hu.2])
    rw [hexpL] at h1
    have e : s / r = r * (s / r ^ 2) := by field_simp
    rw [e, hρ]
    exact mul_le_mul_of_nonneg_left h1 hr0.le
  obtain ⟨hov, hval⟩ := (OpenGluing.left_eq_right (overlap R τ) x _).mp hx
  rw [overlap_source] at hov
  rcases hov with hf | hsec
  · left
    rw [overlap_first R τ x hf] at hval
    have hv1 := congrArg Subtype.val hval
    rw [firstBranch_apply _ _ _ hf] at hv1
    dsimp only at hv1
    rw [hnk] at hv1
    obtain ⟨hsrc, -⟩ := firstBranch_source R τ x hf
    refine ⟨ρ, ⟨hρpos.le, by linarith⟩, ?_⟩
    change R.first.symm (ρ : ℂ) = (x : X)
    rw [← hv1]; exact R.first.left_inv hsrc
  · right
    rw [overlap_second R τ x hsec] at hval
    have hv1 := congrArg Subtype.val hval
    rw [secondBranch_apply _ _ _ hsec] at hv1
    dsimp only at hv1
    rw [hnk, hs] at hv1
    obtain ⟨hsrc, -⟩ := secondBranch_source R τ x hsec
    have hB0 : R.second x ≠ 0 := by
      intro h0; rw [h0, div_zero] at hv1
      have : ρ = 0 := by exact_mod_cast hv1.symm
      linarith
    have hBx : R.second x = ((s / ρ : ℝ) : ℂ) := by
      have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
      rw [div_eq_iff hB0] at hv1
      push_cast
      rw [eq_div_iff hρC]
      linear_combination -hv1
    have hle : s / ρ ≤ r := by
      rw [div_le_iff₀ hρpos]
      rw [div_le_iff₀ hr0] at hρge
      linarith
    refine ⟨s / ρ, ⟨div_nonneg hs0.le hρpos.le, by linarith⟩, ?_⟩
    change R.second.symm ((s / ρ : ℝ) : ℂ) = (x : X)
    rw [← hBx]; exact R.second.left_inv hsrc

/-- **A neck closure misses a pushed exterior chain** that misses the arc and the radial
segments in the base. -/
theorem closes_disjoint_push {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
    {bNew : EmbeddedLoop (pairFib hcharts hr₁ hr₂ τ)} (hc : Closes hcharts hr₁ hr₂ A τ bNew)
    {n : ℕ} (C : ChartChain (openAtlas S R.exterior R.exterior_nonempty) n)
    (hA : Disjoint A.image (chainImage (toBaseChain S R.exterior R.exterior_nonempty C)))
    (hR : Disjoint (chainImage (toBaseChain S R.exterior R.exterior_nonempty C)) (pairRadial R)) :
    Disjoint (chainImage bNew.chain)
      (chainImage (exteriorChartChain τ hcharts (hr₁ ▸ hcharts r₁) (hr₂ ▸ hcharts r₂) C)) := by
  refine Set.disjoint_left.mpr fun y hy hy' => ?_
  obtain ⟨x', rfl, hx'⟩ := mem_chainImage_exteriorChartChain hcharts hr₁ hr₂ τ C hy'
  rcases mem_chainImage_of_closes hcharts hr₁ hr₂ τ A hc hy with ⟨x, hxy, hx⟩ | ⟨u, hu, hz, hzy⟩
  · have := (exterior_openEmbedding R τ).injective hxy
    subst this
    exact Set.disjoint_left.mp hA hx hx'
  · exact Set.disjoint_left.mp hR hx'
      (exterior_eq_crossing_mem_pairRadial τ hr hr1 hs hs0 hu hz hzy)

end Generic

/-! ### The residual (c′) -/

/-- **Residual (c′), proved: `BNewAvoidsOld`.** -/
theorem bNewAvoidsOld : BNewAvoidsOld := by
  intro g d L T
  refine Filter.Eventually.of_forall fun m bNew hb x => ?_
  have hs := base_parameter_value L T.toTowerFay m
  have hs0 : (0 : ℝ) < 1 / (((m + Fay.commonCutoff (PairZero.nseedRegions T.base.N) : ℕ) : ℝ) + 1) := by
    positivity
  rcases x with a | i
  · exact closes_disjoint_push L.hcharts L.he₁ L.he₂ _ _ hs hs0 hb (T.oldB.aE a).chain
      (by
        have h := (T.arcs.arcB_cut a).1
        rw [T.oldB.base_a a] at h
        exact h)
      (by
        have h := T.radial.loopsB (Sum.inl a)
        change Disjoint (chainImage (T.mB.a a).chain) _ at h
        rw [T.oldB.base_a a] at h
        exact h)
  · exact closes_disjoint_push L.hcharts L.he₁ L.he₂ _ _ hs hs0 hb (T.oldB.bE i).chain
      (by
        have h := (T.arcs.arcB_cut i).2
        rw [T.oldB.base_b i] at h
        exact h)
      (by
        have h := T.radial.loopsB (Sum.inr i)
        change Disjoint (chainImage (T.mB.b i).chain) _ at h
        rw [T.oldB.base_b i] at h
        exact h)

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
