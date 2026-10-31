module

public import RequestProject.Jorgenson.Degeneration.TowerFay2GeomNeck

/-!
# Neck closures with a prescribed reparametrization

For an arc `A`, a real positive parameter `τ = s` and a C¹ strictly monotone `φ` of `[0, 1]` with
`φ 0 = 0`, `φ 1 = 1`, the chain `(pushed A) · neckCrossing τ r ∘ φ` (`phiChain`) is an embedded
loop as soon as the neck segment is regular and the two junctions with the neck are C¹
(`phiLoop`, hypotheses `hreg`, `hjoin`, `hseam`); it is a neck closure of `A` (`phiLoop_closes`).
This is used to compare neck closures on two different plumbings of the same arc.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay2

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.MarkingLift
  ArithCoh.Jorgenson.Degeneration.PairZero

attribute [local instance] fiberChartedSpace

section Phi

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {r₁ r₂ : S.ι}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hr₁ : S.chart r₁ = R.first) (hr₂ : S.chart r₂ = R.second)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S R r hr hr1)
variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
variable (φ : ℝ → ℝ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hφ : ContDiff ℝ 1 φ)
  (hmono : StrictMonoOn φ (Icc 0 1))

include h0 h1 hmono in
theorem phi_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : φ t ∈ Icc (0 : ℝ) 1 := by
  have m := hmono.monotoneOn
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact ⟨h0 ▸ m z ht ht.1, h1 ▸ m ht o ht.2⟩

include h1 hmono in
theorem phi_lt_one {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : φ t < 1 := by
  have o : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  simpa [h1] using hmono (Ico_subset_Icc_self ht) o ht.2

/-- The neck segment `neckCrossing τ r ∘ φ`. -/
def phiNeck (t : ℝ) : ℂ := neckCrossing τ r (φ t)

include hφ in
theorem phiNeck_contDiff : ContDiff ℝ 1 (phiNeck (r := r) τ φ) :=
  (neckCrossing_smooth τ r).comp hφ

include A h0 h1 hmono in
theorem phiNeck_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : phiNeck (r := r) τ φ t ∈ τ.neck :=
  neckCrossing_mem τ r (by linarith) hr1 (by linarith [τ.small]) (phi_mem φ h0 h1 hmono ht)

/-- **The chain** `(pushed A) · neckCrossing τ r ∘ φ`. -/
def phiChain : ChartChain (pairFib hcharts hr₁ hr₂ τ) (A.n + 1) :=
  (exteriorChartChain τ hcharts (hr₁ ▸ hcharts r₁) (hr₂ ▸ hcharts r₂) A.chain).appendSegment
    (Sum.inr ()) (phiNeck (r := r) τ φ) (phiNeck_contDiff τ φ hφ) (by
      intro t ht
      change phiNeck (r := r) τ φ t ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
      rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
      exact phiNeck_mem A τ φ h0 h1 hmono (by simpa only [uIcc_of_le zero_le_one] using ht))
    (by
      rw [exteriorChartChain_finish]
      change _ = ((pairFib hcharts hr₁ hr₂ τ).chart (Sum.inr ())).symm (neckCrossing τ r (φ 0))
      rw [h0, A.finish_eq]
      exact (neck_crossing_chart_start R τ S hcharts _ _ r hr hr1).symm)

theorem phiChain_closed :
    (phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).finish =
      (phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).start := by
  rw [phiChain, ChartChain.appendSegment_finish, ChartChain.appendSegment_start,
    exteriorChartChain_start]
  change ((pairFib hcharts hr₁ hr₂ τ).chart (Sum.inr ())).symm (neckCrossing τ r (φ 1)) = _
  rw [h1, neck_crossing_chart_finish R τ S hcharts _ _ r hr hr1, A.start_eq]

theorem phiChain_index_cs (j : Fin (A.n + 1)) :
    (phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).index j.castSucc =
      Sum.inl (A.chain.index j) := by
  change Fin.lastCases (motive := fun _ => (pairFib hcharts hr₁ hr₂ τ).ι) (Sum.inr ())
    (fun k => Sum.inl (A.chain.index k)) j.castSucc = _
  rw [Fin.lastCases_castSucc]

theorem phiChain_curve_cs (j : Fin (A.n + 1)) :
    (phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).curve j.castSucc = A.chain.curve j := by
  change Fin.lastCases (motive := fun _ => ℝ → ℂ) (phiNeck (r := r) τ φ) A.chain.curve j.castSucc = _
  rw [Fin.lastCases_castSucc]

theorem phiChain_index_last :
    (phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).index (Fin.last (A.n + 1)) = Sum.inr () := by
  change Fin.lastCases (motive := fun _ => (pairFib hcharts hr₁ hr₂ τ).ι) (Sum.inr ())
    (fun k => Sum.inl (A.chain.index k)) (Fin.last (A.n + 1)) = _
  rw [Fin.lastCases_last]

theorem phiChain_curve_last :
    (phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).curve (Fin.last (A.n + 1)) =
      phiNeck (r := r) τ φ := by
  change Fin.lastCases (motive := fun _ => ℝ → ℂ) (phiNeck (r := r) τ φ) A.chain.curve
    (Fin.last (A.n + 1)) = _
  rw [Fin.lastCases_last]

/-! #### Embeddedness -/

/-- The real value of the neck segment. -/
def phiRho (s : ℝ) (t : ℝ) : ℝ := r * Real.exp (nL s r * φ t)

include A hs hs0 in
theorem phiNeck_real (t : ℝ) : phiNeck (r := r) τ φ t = (phiRho (r := r) φ s t : ℂ) := by
  rw [phiNeck, neckCrossing_real τ hs hs0 r hr]
  rfl

include A hs hs0 h0 h1 hmono in
theorem phiRho_inj {a c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (h : phiRho (r := r) φ s a = phiRho (r := r) φ s c) : a = c := by
  have hr0 : 0 < r := by linarith
  unfold phiRho at h
  have e1 := Real.exp_injective (mul_left_cancel₀ hr0.ne' h)
  have e2 := mul_left_cancel₀ (closure_nL_neg A τ hs hs0).ne e1
  exact hmono.injOn ha hc e2

include A hs hs0 h0 h1 hmono in
theorem phiRho_bounds {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    s / r < phiRho (r := r) φ s c ∧ phiRho (r := r) φ s c ≤ r ∧
      (phiRho (r := r) φ s c = r → c = 0) := by
  have hr0 : 0 < r := by linarith
  have hL := closure_nL_neg A τ hs hs0
  have hh := phi_mem φ h0 h1 hmono (Ico_subset_Icc_self hc)
  have hlt := phi_lt_one φ h1 hmono hc
  have hexpL : Real.exp (nL s r) = s / r ^ 2 := by
    rw [nL, Real.exp_sub, Real.exp_log hs0, show 2 * Real.log r = Real.log (r ^ 2) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · unfold phiRho
    have : Real.exp (nL s r) < Real.exp (nL s r * φ c) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    rw [hexpL] at this
    have e : s / r = r * (s / r ^ 2) := by field_simp
    rw [e]
    exact mul_lt_mul_of_pos_left this hr0
  · unfold phiRho
    have : Real.exp (nL s r * φ c) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hh.1])
    nlinarith
  · intro hρ
    unfold phiRho at hρ
    have e1 : Real.exp (nL s r * φ c) = 1 := mul_left_cancel₀ hr0.ne' (hρ.trans (mul_one r).symm)
    have e2 : nL s r * φ c = 0 := Real.exp_eq_one_iff (nL s r * φ c) |>.mp e1
    have e3 : φ c = 0 := (mul_eq_zero.mp e2).resolve_left hL.ne
    exact hmono.injOn (Ico_subset_Icc_self hc) ⟨le_rfl, zero_le_one⟩ (e3.trans h0.symm)

include hs hs0 h0 h1 hmono in
/-- **No arc point is glued to a point of the neck segment.** -/
theorem arc_ne_phiNeck (j : Fin (A.n + 1)) {a c : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hc : c ∈ Ico (0 : ℝ) 1) (hz : phiNeck (r := r) τ φ c ∈ τ.neck) :
    exteriorInclusion R τ (((openAtlas S R.exterior R.exterior_nonempty).chart
        (A.chain.index j)).symm (A.chain.curve j a)) ≠
      neckInclusion R τ ⟨phiNeck (r := r) τ φ c, hz⟩ := by
  intro h
  set x := ((openAtlas S R.exterior R.exterior_nonempty).chart (A.chain.index j)).symm
    (A.chain.curve j a) with hxdef
  have hxm : (x : X) ∈ A.image := arc_mem_image A j (Ico_subset_Icc_self ha)
  obtain ⟨hov, hval⟩ := (OpenGluing.left_eq_right (overlap R τ) x _).mp h
  obtain ⟨hlo, hhi, heq⟩ := phiRho_bounds A τ hs hs0 φ h0 h1 hmono hc
  set ρ := phiRho (r := r) φ s c with hρ
  have hnk : phiNeck (r := r) τ φ c = (ρ : ℂ) := phiNeck_real A τ hs hs0 φ c
  have hr0 : 0 < r := by linarith
  have hρpos : 0 < ρ := lt_of_le_of_lt (div_nonneg hs0.le hr0.le) hlo
  rw [overlap_source] at hov
  rcases hov with hf | hsec
  · rw [overlap_first R τ x hf] at hval
    have hv1 := congrArg Subtype.val hval
    rw [firstBranch_apply _ _ _ hf] at hv1
    dsimp only at hv1
    rw [hnk] at hv1
    obtain ⟨hsrc, -⟩ := firstBranch_source R τ x hf
    have hsym : R.first.symm (ρ : ℂ) = (x : X) := by rw [← hv1]; exact R.first.left_inv hsrc
    rcases lt_or_eq_of_le hhi with hlt | heqr
    · exact A.avoid_first ρ hρpos.le hlt (hsym ▸ hxm)
    · have hfin : x = A.chain.finish := by
        rw [A.finish_eq]
        apply Subtype.ext
        rw [← hsym, heqr]
        rfl
      exact A.finish_ne j a ha hfin
  · rw [overlap_second R τ x hsec] at hval
    have hv1 := congrArg Subtype.val hval
    rw [secondBranch_apply _ _ _ hsec] at hv1
    dsimp only at hv1
    rw [hnk, hs] at hv1
    obtain ⟨hsrc, -⟩ := secondBranch_source R τ x hsec
    have hB0 : R.second x ≠ 0 := by
      intro h0'; rw [h0', div_zero] at hv1
      have : ρ = 0 := by exact_mod_cast hv1.symm
      linarith
    have hBx : R.second x = ((s / ρ : ℝ) : ℂ) := by
      have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
      rw [div_eq_iff hB0] at hv1
      push_cast
      rw [eq_div_iff hρC]
      linear_combination -hv1
    have hsym : R.second.symm ((s / ρ : ℝ) : ℂ) = (x : X) := by
      rw [← hBx]; exact R.second.left_inv hsrc
    have hlt : s / ρ < r := by
      rw [div_lt_iff₀ hρpos]
      rw [div_lt_iff₀ hr0] at hlo
      linarith
    exact A.avoid_second (s / ρ) (div_nonneg hs0.le hρpos.le) hlt (hsym ▸ hxm)

theorem phi_pt_cs (j : Fin (A.n + 1)) (t : ℝ) :
    ((pairFib hcharts hr₁ hr₂ τ).chart ((phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).index
        j.castSucc)).symm ((phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).curve j.castSucc t) =
      exteriorInclusion R τ (((openAtlas S R.exterior R.exterior_nonempty).chart
        (A.chain.index j)).symm (A.chain.curve j t)) := by
  rw [phiChain_index_cs, phiChain_curve_cs]
  rfl

theorem phi_pt_last {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((pairFib hcharts hr₁ hr₂ τ).chart ((phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).index
        (Fin.last (A.n + 1)))).symm
        ((phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).curve (Fin.last (A.n + 1)) t) =
      neckInclusion R τ ⟨phiNeck (r := r) τ φ t, phiNeck_mem A τ φ h0 h1 hmono ht⟩ := by
  rw [phiChain_index_last, phiChain_curve_last]
  exact pairFib_inr_symm hcharts hr₁ hr₂ τ _

include hs hs0 in
theorem phi_injective : ∀ (k l : Fin (A.n + 1 + 1)) (a c : ℝ), a ∈ Ico (0 : ℝ) 1 →
    c ∈ Ico (0 : ℝ) 1 →
    ((pairFib hcharts hr₁ hr₂ τ).chart
        ((phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).index k)).symm
        ((phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).curve k a) =
      ((pairFib hcharts hr₁ hr₂ τ).chart
        ((phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).index l)).symm
        ((phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono).curve l c) →
    k = l ∧ a = c := by
  intro k l a c ha hc h
  induction k using Fin.lastCases with
  | last =>
    induction l using Fin.lastCases with
    | last =>
      rw [phi_pt_last hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono (Ico_subset_Icc_self ha),
        phi_pt_last hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono (Ico_subset_Icc_self hc)] at h
      have h' := congrArg Subtype.val (OpenGluing.right_injective _ h)
      dsimp only at h'
      rw [phiNeck_real A τ hs hs0, phiNeck_real A τ hs hs0] at h'
      exact ⟨rfl, phiRho_inj A τ hs hs0 φ h0 h1 hmono (Ico_subset_Icc_self ha)
        (Ico_subset_Icc_self hc) (by exact_mod_cast h')⟩
    | cast j =>
      rw [phi_pt_last hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono (Ico_subset_Icc_self ha),
        phi_pt_cs] at h
      exact absurd h.symm (arc_ne_phiNeck A τ hs hs0 φ h0 h1 hmono j hc ha _)
  | cast i =>
    induction l using Fin.lastCases with
    | last =>
      rw [phi_pt_cs, phi_pt_last hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono (Ico_subset_Icc_self hc)] at h
      exact absurd h (arc_ne_phiNeck A τ hs hs0 φ h0 h1 hmono i ha hc _)
    | cast j =>
      rw [phi_pt_cs, phi_pt_cs] at h
      obtain ⟨rfl, rfl⟩ := A.injective i j a c ha hc (OpenGluing.left_injective _ h)
      exact ⟨rfl, rfl⟩

/-! #### The loop -/

variable (hreg : ∀ t ∈ uIcc (0 : ℝ) 1, deriv (phiNeck (r := r) τ φ) t ≠ 0)
  (hjoin : deriv (transition (pairFib hcharts hr₁ hr₂ τ).chart
      (Sum.inl (A.chain.index (Fin.last A.n))) (Sum.inr ())) (A.chain.curve (Fin.last A.n) 1) *
      deriv (A.chain.curve (Fin.last A.n)) 1 = deriv (phiNeck (r := r) τ φ) 0)
  (hseam : deriv (transition (pairFib hcharts hr₁ hr₂ τ).chart (Sum.inr ())
      (Sum.inl (A.chain.index 0))) (phiNeck (r := r) τ φ 1) * deriv (phiNeck (r := r) τ φ) 1 =
      deriv (A.chain.curve 0) 0)

/-- **The neck closure of `A` with reparametrization `φ`**, as an embedded C¹ loop. -/
def phiLoop : ArithCoh.Theta.EmbeddedLoop (pairFib hcharts hr₁ hr₂ τ) where
  len := A.n + 1
  chain := phiChain hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono
  closed := phiChain_closed hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono
  regular k t ht := by
    induction k using Fin.lastCases with
    | last => rw [phiChain_curve_last]; exact hreg t ht
    | cast j => rw [phiChain_curve_cs]; exact A.regular j t ht
  velocity_join k := by
    induction k using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, phiChain_index_cs, phiChain_index_last, phiChain_curve_cs,
        phiChain_curve_last]
      exact hjoin
    | cast j =>
      rw [Fin.succ_castSucc, phiChain_index_cs, phiChain_index_cs, phiChain_curve_cs,
        phiChain_curve_cs, pairFib_transition_inl]
      exact A.velocity_join j
  velocity_seam := by
    rw [← Fin.castSucc_zero, phiChain_index_last, phiChain_index_cs, phiChain_curve_last,
      phiChain_curve_cs]
    exact hseam
  injective := phi_injective hcharts hr₁ hr₂ A τ hs hs0 φ h0 h1 hφ hmono

theorem phiLoop_closes :
    Closes hcharts hr₁ hr₂ A τ
      (phiLoop hcharts hr₁ hr₂ A τ hs hs0 φ h0 h1 hφ hmono hreg hjoin hseam) :=
  ⟨rfl, fun k => ⟨phiChain_index_cs hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono k,
    phiChain_curve_cs hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono k⟩,
    phiChain_index_last hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono, φ, h0, h1, hφ, hmono,
    phiChain_curve_last hcharts hr₁ hr₂ A τ φ h0 h1 hφ hmono⟩

end Phi

end ArithCoh.Jorgenson.Degeneration.TowerFay2
