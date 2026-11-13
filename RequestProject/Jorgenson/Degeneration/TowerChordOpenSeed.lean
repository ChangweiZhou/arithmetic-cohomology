module

public import RequestProject.Jorgenson.Degeneration.TowerChordOpenRealize
public import RequestProject.Jorgenson.Degeneration.KernelSewingLocal
public import RequestProject.Jorgenson.Degeneration.FayNormalizedSeedCollection
public import RequestProject.Jorgenson.Degeneration.PlumbingCrossingCycle

/-!
# Route D §5 step 2: the exterior third-kind seed extended into the two disks

For fixed seed data `D : FixedScalarKernelData B S e₁ e₂` with residue `κ = 1/2πi`, the seed
`ω₃ = D.seed` lives on the exterior `B.exterior` (the complement of the two closed `1/4`-disks).
On `1/4 < |z| < 1` it is `κ/z + h₀(z)` in the first chart and `−κ/z + h₁(z)` in the second, with
`h₀, h₁` holomorphic on the closed unit disk (`seed_first`, `seed_second`). Hence it extends
(`Ωs`): the seed on the exterior, the local models `κ/z + h₀`, `−κ/z + h₁` (read in any chart by the
covector law, `model`) inside the disks.

**`thirdKindOfSeed`**: for an open chord path `P` from `q₂ = B.second⁻¹ 0` to `q₁ = B.first⁻¹ 0`,
`Ωs` is a third-kind differential `ThirdKind S P` (holomorphic with the covector law off the two
centres, residue `κ` at `q₁`, `−κ` at `q₂`). On exterior chains its period is the seed's
(`period_toBaseChain`).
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
  ArithCoh.Jorgenson.Degeneration.FibreMarking

variable {M : Type} [TopologicalSpace M] [T2Space M] {S : FiniteHolAtlas M} {B : BaseCharts M}
  {e₁ e₂ : S.ι}

/-! ### Local models read in any chart -/

/-- The local model `φ` (a coefficient in chart `e`) read in chart `i`. -/
def model (e : S.ι) (φ : ℂ → ℂ) (i : S.ι) (w : ℂ) : ℂ :=
  deriv (transition S.chart i e) w * φ (transition S.chart i e w)

theorem transition_analyticAt {i j : S.ι} {w : ℂ} (hw : w ∈ (transition S.chart i j).source) :
    AnalyticAt ℂ (transition S.chart i j) w :=
  (analyticOnNhd_of_mem_complexGroupoid (S.holo i j)) w hw

theorem model_cocycle (e : S.ι) (φ : ℂ → ℂ) {i j : S.ι} {w : ℂ}
    (hw : w ∈ (transition S.chart i j).source) (he : (S.chart i).symm w ∈ (S.chart e).source) :
    model e φ i w = deriv (transition S.chart i j) w * model e φ j (transition S.chart i j w) := by
  have hp : (S.chart j).symm (transition S.chart i j w) = (S.chart i).symm w :=
    (S.chart j).left_inv hw.2
  have hie : w ∈ (transition S.chart i e).source := ⟨hw.1, he⟩
  have hje : transition S.chart i j w ∈ (transition S.chart j e).source :=
    ⟨((transition S.chart i j).map_source hw).1, by
      change (S.chart j).symm (transition S.chart i j w) ∈ (S.chart e).source; rw [hp]; exact he⟩
  have happ := transition_trans_apply (S.chart i) (S.chart j) (S.chart e) hw
  have hder := transition_trans_deriv (S.chart i) (S.chart j) (S.chart e) hw
    (transition_analyticAt hw).differentiableAt (transition_analyticAt hje).differentiableAt
  unfold model
  change deriv ((S.chart i).symm.trans (S.chart e)) w *
      φ (((S.chart i).symm.trans (S.chart e)) w) = deriv ((S.chart i).symm.trans (S.chart j)) w *
      (deriv ((S.chart j).symm.trans (S.chart e)) (((S.chart i).symm.trans (S.chart j)) w) *
        φ (((S.chart j).symm.trans (S.chart e)) (((S.chart i).symm.trans (S.chart j)) w)))
  rw [hder, happ]
  ring

theorem model_differentiableAt (e : S.ι) {φ : ℂ → ℂ} {i : S.ι} {w : ℂ}
    (hw : w ∈ (transition S.chart i e).source)
    (hφ : DifferentiableAt ℂ φ (transition S.chart i e w)) :
    DifferentiableAt ℂ (model e φ i) w :=
  (transition_analyticAt hw).deriv.differentiableAt.mul
    (hφ.comp w (transition_analyticAt hw).differentiableAt)

/-! ### The extension of the seed -/

variable (D : FixedScalarKernelData B S e₁ e₂)

/-- The first local model `κ/z + h₀`. -/
def phi₁ (z : ℂ) : ℂ := kap / z + D.seedRegular 0 z

/-- The second local model `−κ/z + h₁`. -/
def phi₂ (z : ℂ) : ℂ := -kap / z + D.seedRegular 1 z

open scoped Classical in
/-- **The seed extended into the two disks.** -/
def Ωs (i : S.ι) (w : ℂ) : ℂ :=
  if (S.chart i).symm w ∈ (B.exterior : Set M) then
    coefficient D.seed i w
  else if (S.chart i).symm w ∈ B.first.source then model e₁ (phi₁ D) i w
  else model e₂ (phi₂ D) i w

theorem seed_localCov : LocalCov S (B.exterior : Set M) (fun i z => coefficient D.seed i z) :=
  LocalCov.of_openAtlasDifferential B.exterior_nonempty D.seed

theorem transition_first (D : FixedScalarKernelData B S e₁ e₂) {i : S.ι} {w : ℂ} :
    transition S.chart i e₁ w = B.first ((S.chart i).symm w) := by
  change S.chart e₁ ((S.chart i).symm w) = _
  rw [D.first_chart]

theorem transition_second (D : FixedScalarKernelData B S e₁ e₂) {i : S.ι} {w : ℂ} :
    transition S.chart i e₂ w = B.second ((S.chart i).symm w) := by
  change S.chart e₂ ((S.chart i).symm w) = _
  rw [D.second_chart]

variable {D}

theorem Ωs_first (hres : D.residue = kap) {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target)
    (hx : (S.chart i).symm w ∈ B.first.source) (h1 : ‖B.first ((S.chart i).symm w)‖ < 1) :
    Ωs D i w = model e₁ (phi₁ D) i w := by
  unfold Ωs
  by_cases hE : (S.chart i).symm w ∈ (B.exterior : Set M)
  · rw [if_pos hE]
    have hT : w ∈ (transition S.chart i e₁).source := ⟨hw, by rw [D.first_chart]; exact hx⟩
    have hc := (seed_localCov D).2 i e₁ w hT hE
    simp only at hc
    rw [hc, smul_eq_mul, model, transition_first D]
    have := D.seed_first ⟨(S.chart i).symm w, hE⟩ hx h1
    simp only at this
    rw [this, hres, phi₁]
  · rw [if_neg hE, if_pos hx]

theorem Ωs_second (hres : D.residue = kap) {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target)
    (hx : (S.chart i).symm w ∈ B.second.source) (h1 : ‖B.second ((S.chart i).symm w)‖ < 1) :
    Ωs D i w = model e₂ (phi₂ D) i w := by
  unfold Ωs
  by_cases hE : (S.chart i).symm w ∈ (B.exterior : Set M)
  · rw [if_pos hE]
    have hT : w ∈ (transition S.chart i e₂).source := ⟨hw, by rw [D.second_chart]; exact hx⟩
    have hc := (seed_localCov D).2 i e₂ w hT hE
    simp only at hc
    rw [hc, smul_eq_mul, model, transition_second D]
    have := D.seed_second ⟨(S.chart i).symm w, hE⟩ hx h1
    simp only at this
    rw [this, hres, phi₂, neg_div]
  · have hx1 : (S.chart i).symm w ∉ B.first.source := fun h =>
      Set.disjoint_left.1 B.disjoint h hx
    rw [if_neg hE, if_neg hx1]

/-- A non-exterior point lies in one of the two closed `1/4`-disks. -/
theorem notMem_exterior {x : M} (hx : x ∉ (B.exterior : Set M)) :
    (x ∈ B.first.source ∧ ‖B.first x‖ ≤ 1 / 4) ∨ (x ∈ B.second.source ∧ ‖B.second x‖ ≤ 1 / 4) := by
  have : x ∈ deletedDisk B.first ∪ deletedDisk B.second := by
    by_contra h
    exact hx h
  rcases this with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · have hzt := quarter_disk_subset B.first_disk hz
    refine Or.inl ⟨B.first.map_target hzt, ?_⟩
    rw [B.first.right_inv hzt]
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  · have hzt := quarter_disk_subset B.second_disk hz
    refine Or.inr ⟨B.second.map_target hzt, ?_⟩
    rw [B.second.right_inv hzt]
    simpa [Metric.mem_closedBall, dist_zero_right] using hz

/-- The open region `{x ∈ e.source, |e x| < 1}` read in chart `i`. -/
theorem isOpen_region (e : OpenPartialHomeomorph M ℂ) (i : S.ι) :
    IsOpen ((S.chart i).target ∩ (S.chart i).symm ⁻¹' (e.source ∩ e ⁻¹' ball 0 1)) :=
  (S.chart i).continuousOn_symm.isOpen_inter_preimage (S.chart i).open_target
    (e.isOpen_inter_preimage isOpen_ball)

theorem phi₁_differentiableAt {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    DifferentiableAt ℂ (phi₁ D) z :=
  ((differentiableAt_const _).div differentiableAt_id hz0).add
    ((D.seedRegular_holomorphic 0).differentiableAt
      (closedBall_mem_nhds_of_mem (by simpa using hz1)))

theorem phi₂_differentiableAt {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    DifferentiableAt ℂ (phi₂ D) z :=
  ((differentiableAt_const _).div differentiableAt_id hz0).add
    ((D.seedRegular_holomorphic 1).differentiableAt
      (closedBall_mem_nhds_of_mem (by simpa using hz1)))

/-- The first centre `q₁ = B.first⁻¹ 0`. -/
def q₁ (B : BaseCharts M) : M := B.first.symm 0

/-- The second centre `q₂ = B.second⁻¹ 0`. -/
def q₂ (B : BaseCharts M) : M := B.second.symm 0

theorem zero_mem_first : (0 : ℂ) ∈ B.first.target :=
  B.first_disk (by simp)

theorem zero_mem_second : (0 : ℂ) ∈ B.second.target :=
  B.second_disk (by simp)

theorem first_ne_zero {x : M} (hx : x ∈ B.first.source) (hq : x ≠ q₁ B) : B.first x ≠ 0 := by
  intro h
  apply hq
  rw [q₁, ← h, B.first.left_inv hx]

theorem second_ne_zero {x : M} (hx : x ∈ B.second.source) (hq : x ≠ q₂ B) :
    B.second x ≠ 0 := by
  intro h
  apply hq
  rw [q₂, ← h, B.second.left_inv hx]

variable (hres : D.residue = kap)
include hres

theorem Ωs_holo {i : S.ι} {w : ℂ} (hw : w ∈ (S.chart i).target)
    (h1 : (S.chart i).symm w ≠ q₁ B) (h2 : (S.chart i).symm w ≠ q₂ B) :
    DifferentiableAt ℂ (Ωs D i) w := by
  by_cases hE : (S.chart i).symm w ∈ (B.exterior : Set M)
  · have hO : IsOpen ((S.chart i).target ∩ (S.chart i).symm ⁻¹' (B.exterior : Set M)) :=
      (S.chart i).continuousOn_symm.isOpen_inter_preimage (S.chart i).open_target
        B.exterior.isOpen
    have hev : Ωs D i =ᶠ[𝓝 w] fun z => coefficient D.seed i z := by
      filter_upwards [hO.mem_nhds ⟨hw, hE⟩] with u hu
      rw [Ωs, if_pos (show (S.chart i).symm u ∈ (B.exterior : Set M) from hu.2)]
    exact (((seed_localCov D).1 i).differentiableAt (hO.mem_nhds ⟨hw, hE⟩)).congr_of_eventuallyEq
      hev
  · rcases notMem_exterior hE with ⟨hx, hn⟩ | ⟨hx, hn⟩
    · have hmem : w ∈ (S.chart i).target ∩ (S.chart i).symm ⁻¹' (B.first.source ∩
          B.first ⁻¹' ball 0 1) := ⟨hw, hx, by simp; linarith⟩
      have hev : Ωs D i =ᶠ[𝓝 w] model e₁ (phi₁ D) i := by
        filter_upwards [(isOpen_region B.first i).mem_nhds hmem] with u hu
        exact Ωs_first hres hu.1 hu.2.1 (by simpa using hu.2.2)
      have hT : w ∈ (transition S.chart i e₁).source := ⟨hw, by rw [D.first_chart]; exact hx⟩
      refine (model_differentiableAt e₁ hT ?_).congr_of_eventuallyEq hev
      rw [transition_first D]
      exact phi₁_differentiableAt (first_ne_zero hx h1) (by linarith)
    · have hmem : w ∈ (S.chart i).target ∩ (S.chart i).symm ⁻¹' (B.second.source ∩
          B.second ⁻¹' ball 0 1) := ⟨hw, hx, by simp; linarith⟩
      have hev : Ωs D i =ᶠ[𝓝 w] model e₂ (phi₂ D) i := by
        filter_upwards [(isOpen_region B.second i).mem_nhds hmem] with u hu
        exact Ωs_second hres hu.1 hu.2.1 (by simpa using hu.2.2)
      have hT : w ∈ (transition S.chart i e₂).source := ⟨hw, by rw [D.second_chart]; exact hx⟩
      refine (model_differentiableAt e₂ hT ?_).congr_of_eventuallyEq hev
      rw [transition_second D]
      exact phi₂_differentiableAt (second_ne_zero hx h2) (by linarith)

theorem Ωs_cocycle {i j : S.ι} {w : ℂ} (hw : w ∈ (transition S.chart i j).source) :
    Ωs D i w = deriv (transition S.chart i j) w * Ωs D j (transition S.chart i j w) := by
  have hp : (S.chart j).symm (transition S.chart i j w) = (S.chart i).symm w :=
    (S.chart j).left_inv hw.2
  have hwj : transition S.chart i j w ∈ (S.chart j).target :=
    ((transition S.chart i j).map_source hw).1
  by_cases hE : (S.chart i).symm w ∈ (B.exterior : Set M)
  · have hc := (seed_localCov D).2 i j w hw hE
    simp only at hc
    rw [Ωs, if_pos hE, Ωs, if_pos (by rw [hp]; exact hE), hc, smul_eq_mul]
  · rcases notMem_exterior hE with ⟨hx, hn⟩ | ⟨hx, hn⟩
    · rw [Ωs_first hres hw.1 hx (by linarith), Ωs_first hres hwj (by rw [hp]; exact hx)
        (by rw [hp]; linarith)]
      exact model_cocycle e₁ _ hw (by rw [D.first_chart]; exact hx)
    · rw [Ωs_second hres hw.1 hx (by linarith), Ωs_second hres hwj (by rw [hp]; exact hx)
        (by rw [hp]; linarith)]
      exact model_cocycle e₂ _ hw (by rw [D.second_chart]; exact hx)

theorem chart_first_q₁ : S.chart e₁ (q₁ B) = 0 := by
  rw [D.first_chart, q₁, B.first.right_inv zero_mem_first]

theorem chart_second_q₂ : S.chart e₂ (q₂ B) = 0 := by
  rw [D.second_chart, q₂, B.second.right_inv zero_mem_second]

/-- In the first chart, near `0`, the extension is `κ/z + h₀`. -/
theorem Ωs_local₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Ωs D e₁ z = kap / (z - 0) + D.seedRegular 0 z := by
  have hball : ball (0 : ℂ) 1 ⊆ (S.chart e₁).target := by
    rw [D.first_chart]; exact ball_subset_closedBall.trans B.first_disk
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z hz
  have hzt := hball hz
  have hid : ∀ u ∈ (S.chart e₁).target, transition S.chart e₁ e₁ u = u := fun u hu =>
    (S.chart e₁).right_inv hu
  have hx : (S.chart e₁).symm z ∈ B.first.source := by
    rw [← D.first_chart]; exact (S.chart e₁).map_target hzt
  have hn : ‖B.first ((S.chart e₁).symm z)‖ < 1 := by
    rw [← transition_first D, hid z hzt]; simpa using hz
  rw [Ωs_first hres hzt hx hn, model, hid z hzt]
  have hd : deriv (transition S.chart e₁ e₁) z = 1 := by
    have hev : (transition S.chart e₁ e₁ : ℂ → ℂ) =ᶠ[𝓝 z] id := by
      filter_upwards [(S.chart e₁).open_target.mem_nhds hzt] with u hu
      exact hid u hu
    rw [hev.deriv_eq, deriv_id]
  rw [hd, one_mul, phi₁, sub_zero]

/-- In the second chart, near `0`, the extension is `−κ/z + h₁`. -/
theorem Ωs_local₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Ωs D e₂ z = -kap / (z - 0) + D.seedRegular 1 z := by
  have hball : ball (0 : ℂ) 1 ⊆ (S.chart e₂).target := by
    rw [D.second_chart]; exact ball_subset_closedBall.trans B.second_disk
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z hz
  have hzt := hball hz
  have hid : ∀ u ∈ (S.chart e₂).target, transition S.chart e₂ e₂ u = u := fun u hu =>
    (S.chart e₂).right_inv hu
  have hx : (S.chart e₂).symm z ∈ B.second.source := by
    rw [← D.second_chart]; exact (S.chart e₂).map_target hzt
  have hn : ‖B.second ((S.chart e₂).symm z)‖ < 1 := by
    rw [← transition_second D, hid z hzt]; simpa using hz
  rw [Ωs_second hres hzt hx hn, model, hid z hzt]
  have hd : deriv (transition S.chart e₂ e₂) z = 1 := by
    have hev : (transition S.chart e₂ e₂ : ℂ → ℂ) =ᶠ[𝓝 z] id := by
      filter_upwards [(S.chart e₂).open_target.mem_nhds hzt] with u hu
      exact hid u hu
    rw [hev.deriv_eq, deriv_id]
  rw [hd, one_mul, phi₂, sub_zero]

theorem seedRegular_contDiffAt (k : Fin 2) : ContDiffAt ℝ ∞ (D.seedRegular k) 0 :=
  (((D.seedRegular_holomorphic k).analyticAt (closedBall_mem_nhds 0 one_pos)).contDiffAt).restrict_scalars ℝ

omit hres in
theorem q₁_mem (D : FixedScalarKernelData B S e₁ e₂) : q₁ B ∈ (S.chart e₁).source := by
  rw [D.first_chart]; exact B.first.map_target zero_mem_first

omit hres in
theorem q₂_mem (D : FixedScalarKernelData B S e₁ e₂) : q₂ B ∈ (S.chart e₂).source := by
  rw [D.second_chart]; exact B.second.map_target zero_mem_second

/-- **The extended seed as a third-kind differential** for an open chord path from `q₂` to
`q₁`. -/
def thirdKindOfSeed (P : ChordPath S) (h₁ : P.tgt = q₁ B) (h₂ : P.src = q₂ B) :
    ThirdKind S P where
  Ω := Ωs D
  holo i w hw he := Ωs_holo hres hw (fun h => he (Or.inr (h.trans h₁.symm)))
    (fun h => he (Or.inl (h.trans h₂.symm)))
  cocycle i j w hw _ := Ωs_cocycle hres hw
  e₁ := e₁
  mem₁ := h₁ ▸ q₁_mem D
  h₁ := D.seedRegular 0
  h₁_smooth := by rw [h₁, chart_first_q₁ (D := D) hres]; exact seedRegular_contDiffAt hres 0
  local₁ := by rw [h₁, chart_first_q₁ (D := D) hres]; exact Ωs_local₁ hres
  e₂ := e₂
  mem₂ := h₂ ▸ q₂_mem D
  h₂ := D.seedRegular 1
  h₂_smooth := by rw [h₂, chart_second_q₂ (D := D) hres]; exact seedRegular_contDiffAt hres 1
  local₂ := by rw [h₂, chart_second_q₂ (D := D) hres]; exact Ωs_local₂ hres

/-- On exterior chains, the period of the extension is the seed's. -/
theorem period_toBaseChain (P : ChordPath S) (h₁ : P.tgt = q₁ B) (h₂ : P.src = q₂ B) {n : ℕ}
    (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n) :
    (thirdKindOfSeed hres P h₁ h₂).period (toBaseChain S B.exterior B.exterior_nonempty C) =
      C.integral D.seed := by
  rw [ThirdKind.period, ChartChain.integral]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [period]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have hm := C.mem k ht
  rw [openAtlas_target] at hm
  change Ωs D (C.index k) (C.curve k t) * deriv (C.curve k) t = _
  rw [Ωs, if_pos (show (S.chart (C.index k)).symm (C.curve k t) ∈ (B.exterior : Set M) from hm.2),
    smul_eq_mul, mul_comm]

end ArithCoh.Jorgenson.Degeneration.TowerChordOpen
