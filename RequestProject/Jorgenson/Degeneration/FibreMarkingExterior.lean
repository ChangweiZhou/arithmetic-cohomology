module

public import RequestProject.Jorgenson.Degeneration.FibreMarkingSpinConstant
public import RequestProject.Jorgenson.Degeneration.PlumbingExteriorChains
public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphicSpin

/-!
# Base loops pushed into the fibre exterior, and their spin values

A loop of the exterior atlas `openAtlas S U` (a base loop that stays in the open set `U`)

* forgets to an embedded loop of the base atlas `S` (`toBaseLoop`), and
* for `U = B.exterior`, pushes into the plumbing fibre (`pushLoop`), with chain Codex's
  `exteriorChartChain` — exactly the chains Codex uses for the old cycles `N.aCycles n (.inl a)`
  and `N.bCycles n (.inl i)`.

`pushLoop_spinQuadratic`: the spin quadratic value of Codex's plumbed spin structure
`plumbingSpinAtlas` on the pushed loop equals the value of the base spin structure `Q` on the
base loop (both computed with their chosen `L ⊗ L ≅ K`; on a connected base the chosen
isomorphisms are constants, `FibreMarkingSpinConstant`). The reason: on the exterior the
plumbed spin transitions *are* `Q`'s (`plumbingSpinChange_exterior`).
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.FibreMarking

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.ThetaBridge

universe u

/-! ### Exterior atlas versus base atlas -/

section Open

variable {X : Type u} [TopologicalSpace X] (S : FiniteHolAtlas X) (U : Opens X)
  (hU : Nonempty U)

theorem openChart_target_subset (i : S.ι) :
    ((openAtlas S U hU).chart i).target ⊆ (S.chart i).target :=
  (S.chart i).subtypeRestr_target_subset hU

theorem openChart_symm_val (i : S.ι) {z : ℂ} (hz : z ∈ ((openAtlas S U hU).chart i).target) :
    ((((openAtlas S U hU).chart i).symm z : U) : X) = (S.chart i).symm z :=
  (S.chart i).subtypeRestr_symm_apply hU hz

theorem openTransition_source_subset (i j : S.ι) :
    (transition (openAtlas S U hU).chart i j).source ⊆ (transition S.chart i j).source := by
  intro z hz
  have hzt : z ∈ ((openAtlas S U hU).chart i).target := hz.1
  refine ⟨openChart_target_subset S U hU i hzt, ?_⟩
  have h2 : ((openAtlas S U hU).chart i).symm z ∈ ((openAtlas S U hU).chart j).source := hz.2
  change (S.chart i).symm z ∈ (S.chart j).source
  rw [← openChart_symm_val S U hU i hzt]
  change _ ∈ ((S.chart j).subtypeRestr hU).source at h2
  rwa [OpenPartialHomeomorph.subtypeRestr_source] at h2

theorem openTransition_deriv (i j : S.ι) {z : ℂ}
    (hz : z ∈ (transition (openAtlas S U hU).chart i j).source) :
    deriv (transition (openAtlas S U hU).chart i j) z = deriv (transition S.chart i j) z := by
  have hE := (S.chart i).subtypeRestr_symm_trans_subtypeRestr hU (S.chart j)
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [(transition (openAtlas S U hU).chart i j).open_source.mem_nhds hz] with w hw
  exact hE.eqOn hw

/-- A chain of the exterior atlas, read in the base atlas. -/
def toBaseChain {n : ℕ} (C : ChartChain (openAtlas S U hU) n) : ChartChain S n where
  index := C.index
  curve := C.curve
  smooth := C.smooth
  mem k := (C.mem k).mono_right (openChart_target_subset S U hU _)
  join k := by
    have h := congrArg Subtype.val (C.join k)
    rwa [openChart_symm_val S U hU _ (C.mem _ (by simp)),
      openChart_symm_val S U hU _ (C.mem _ (by simp))] at h

theorem toBaseChain_start {n : ℕ} (C : ChartChain (openAtlas S U hU) n) :
    (toBaseChain S U hU C).start = (C.start : X) :=
  (openChart_symm_val S U hU _ (C.mem 0 (by simp))).symm

theorem toBaseChain_finish {n : ℕ} (C : ChartChain (openAtlas S U hU) n) :
    (toBaseChain S U hU C).finish = (C.finish : X) :=
  (openChart_symm_val S U hU _ (C.mem _ (by simp))).symm

/-- An embedded loop of the exterior atlas is an embedded loop of the base atlas. -/
def toBaseLoop (γ : ArithCoh.Theta.EmbeddedLoop (openAtlas S U hU)) :
    ArithCoh.Theta.EmbeddedLoop S where
  len := γ.len
  chain := toBaseChain S U hU γ.chain
  closed := by rw [toBaseChain_start, toBaseChain_finish, γ.closed]
  regular := γ.regular
  velocity_join k := by
    have h := γ.velocity_join k
    have hz : γ.chain.curve k.castSucc 1 ∈
        (transition (openAtlas S U hU).chart (γ.chain.index k.castSucc)
          (γ.chain.index k.succ)).source := by
      refine ⟨γ.chain.mem _ (by simp), ?_⟩
      have h1 : ((openAtlas S U hU).chart (γ.chain.index k.castSucc)).symm
          (γ.chain.curve k.castSucc 1) ∈ ((openAtlas S U hU).chart (γ.chain.index k.succ)).source := by
        rw [γ.chain.join k]
        exact ((openAtlas S U hU).chart _).map_target (γ.chain.mem _ (by simp))
      exact h1
    rw [openTransition_deriv S U hU _ _ hz] at h
    exact h
  velocity_seam := by
    have h := γ.velocity_seam
    have hz : γ.chain.curve (Fin.last γ.len) 1 ∈
        (transition (openAtlas S U hU).chart (γ.chain.index (Fin.last γ.len))
          (γ.chain.index 0)).source := by
      refine ⟨γ.chain.mem _ (by simp), ?_⟩
      have h1 : γ.chain.finish ∈ ((openAtlas S U hU).chart (γ.chain.index 0)).source := by
        rw [γ.closed]
        exact ((openAtlas S U hU).chart _).map_target (γ.chain.mem _ (by simp))
      exact h1
    rw [openTransition_deriv S U hU _ _ hz] at h
    exact h
  injective k l s t hs ht h := by
    apply γ.injective k l s t hs ht
    apply Subtype.ext
    have hs' : s ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ico_subset_Icc_self hs
    have ht' : t ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ico_subset_Icc_self ht
    rw [openChart_symm_val S U hU _ (γ.chain.mem k hs'),
      openChart_symm_val S U hU _ (γ.chain.mem l ht')]
    exact h

end Open

/-! ### Pushing exterior loops into the plumbing fibre -/

section Push

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

theorem exteriorTransition_eq (i j : S.ι) :
    transition (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inl i)
        (Sum.inl j) =
      transition (openAtlas S B.exterior B.exterior_nonempty).chart i j :=
  OpenPartialHomeomorph.lift_openEmbedding_trans _ _ (exterior_openEmbedding B τ)

/-- A loop of the exterior atlas pushed into the fibre; its chain is `exteriorChartChain`. -/
def pushLoop (γ : ArithCoh.Theta.EmbeddedLoop (openAtlas S B.exterior B.exterior_nonempty)) :
    ArithCoh.Theta.EmbeddedLoop (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) where
  len := γ.len
  chain := exteriorChartChain τ hcharts hfirst hsecond γ.chain
  closed := by
    simpa only [exteriorChartChain_finish, exteriorChartChain_start] using
      congrArg (exteriorInclusion B τ) γ.closed
  regular := γ.regular
  velocity_join k := by
    change deriv (transition (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart
      (Sum.inl _) (Sum.inl _)) _ * _ = _
    rw [exteriorTransition_eq]
    exact γ.velocity_join k
  velocity_seam := by
    change deriv (transition (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart
      (Sum.inl _) (Sum.inl _)) _ * _ = _
    rw [exteriorTransition_eq]
    exact γ.velocity_seam
  injective k l s t hs ht h := γ.injective k l s t hs ht ((exterior_openEmbedding B τ).injective h)

@[simp] theorem pushLoop_chain
    (γ : ArithCoh.Theta.EmbeddedLoop (openAtlas S B.exterior B.exterior_nonempty)) :
    (pushLoop B τ S hcharts hfirst hsecond γ).chain =
      exteriorChartChain τ hcharts hfirst hsecond γ.chain := rfl

end Push

/-! ### Spin values on pushed loops -/

section Spin

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (Q : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)

/-- On the exterior, the plumbed spin cocycle is the base one. -/
theorem plumbingSpinCocycle_coeff_exterior (i j : S.ι) {z : ℂ}
    (hz : z ∈ (transition (openAtlas S B.exterior B.exterior_nonempty).chart i j).source) :
    (spinCocycle (plumbingSpinAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts)).coeff (Sum.inl i)
        (Sum.inl j) z = (spinCocycle Q).coeff i j z := by
  have hzF : z ∈ (transition (plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁)
      (he₂ ▸ hcharts e₂)).chart (Sum.inl i) (Sum.inl j)).source := by
    rw [exteriorTransition_eq]; exact hz
  have hzB := openTransition_source_subset S B.exterior B.exterior_nonempty i j hz
  have hzt : z ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart i).target := hz.1
  have hxi : (((openAtlas S B.exterior B.exterior_nonempty).chart i).symm z : X) ∈
      (S.chart i).source := by
    have := ((openAtlas S B.exterior B.exterior_nonempty).chart i).map_target hzt
    change _ ∈ ((S.chart i).subtypeRestr _).source at this
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at this
  have hval := openChart_symm_val S B.exterior B.exterior_nonempty i hzt
  have hxj : (((openAtlas S B.exterior B.exterior_nonempty).chart i).symm z : X) ∈
      (S.chart j).source := by
    rw [hval]; exact hzB.2
  have e1 : (spinCocycle (plumbingSpinAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts)).coeff (Sum.inl i)
      (Sum.inl j) z = plumbingSpinChange B τ S Q e₁ e₂ he₁ he₂ (Sum.inl j) (Sum.inl i)
        (exteriorInclusion B τ (((openAtlas S B.exterior B.exterior_nonempty).chart i).symm z)) :=
    spinLineCoeff_of_mem _ _ _ hzF
  have e2 : (spinCocycle Q).coeff i j z = Q.change j i ((S.chart i).symm z) :=
    spinLineCoeff_of_mem _ _ _ hzB
  rw [e1, e2, plumbingSpinChange_exterior B τ S Q e₁ e₂ he₁ he₂ j i _ ⟨hxj, hxi⟩, hval]

/-- **The square-root lift (w.r.t. `h ≡ 1`) along a pushed loop is the base one.** -/
theorem pushLoop_spinLiftPeriodic_one_iff
    (γ : ArithCoh.Theta.EmbeddedLoop (openAtlas S B.exterior B.exterior_nonempty)) :
    ArithCoh.Theta.SpinLiftPeriodic _ (spinCocycle (plumbingSpinAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts))
        (fun _ _ => 1)
        (pushLoop B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) γ).toImmersedLoop ↔
      ArithCoh.Theta.SpinLiftPeriodic S (spinCocycle Q) (fun _ _ => 1)
        (toBaseLoop S B.exterior B.exterior_nonempty γ).toImmersedLoop := by
  have hjoin : ∀ k : Fin γ.len, γ.chain.curve k.castSucc 1 ∈
      (transition (openAtlas S B.exterior B.exterior_nonempty).chart (γ.chain.index k.castSucc)
        (γ.chain.index k.succ)).source := by
    intro k
    refine ⟨γ.chain.mem _ (by simp), ?_⟩
    have h1 : ((openAtlas S B.exterior B.exterior_nonempty).chart (γ.chain.index k.castSucc)).symm
        (γ.chain.curve k.castSucc 1) ∈
          ((openAtlas S B.exterior B.exterior_nonempty).chart (γ.chain.index k.succ)).source := by
      rw [γ.chain.join k]
      exact ((openAtlas S B.exterior B.exterior_nonempty).chart _).map_target (γ.chain.mem _ (by simp))
    exact h1
  have hseam : γ.chain.curve (Fin.last γ.len) 1 ∈
      (transition (openAtlas S B.exterior B.exterior_nonempty).chart
        (γ.chain.index (Fin.last γ.len)) (γ.chain.index 0)).source := by
    refine ⟨γ.chain.mem _ (by simp), ?_⟩
    have h1 : γ.chain.finish ∈
        ((openAtlas S B.exterior B.exterior_nonempty).chart (γ.chain.index 0)).source := by
      rw [γ.closed]
      exact ((openAtlas S B.exterior B.exterior_nonempty).chart _).map_target (γ.chain.mem _ (by simp))
    exact h1
  have cj := fun k : Fin γ.len =>
    plumbingSpinCocycle_coeff_exterior B τ S Q e₁ e₂ he₁ he₂ hcharts _ _ (hjoin k)
  have cs := plumbingSpinCocycle_coeff_exterior B τ S Q e₁ e₂ he₁ he₂ hcharts _ _ hseam
  constructor
  · rintro ⟨u, hu, hpos, hj, hs⟩
    exact ⟨u, hu, hpos, fun k => (hj k).trans (congrArg (fun w => w * u k.succ 0) (cj k)),
      hs.trans (congrArg (fun w => w * u 0 0) cs)⟩
  · rintro ⟨u, hu, hpos, hj, hs⟩
    exact ⟨u, hu, hpos, fun k => (hj k).trans (congrArg (fun w => w * u k.succ 0) (cj k).symm),
      hs.trans (congrArg (fun w => w * u 0 0) cs.symm)⟩

theorem pushLoop_spinQuadraticOf_one
    (γ : ArithCoh.Theta.EmbeddedLoop (openAtlas S B.exterior B.exterior_nonempty)) :
    ArithCoh.Theta.spinQuadraticOf _ (spinCocycle (plumbingSpinAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts))
        (fun _ _ => 1)
        (pushLoop B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) γ).toImmersedLoop =
      ArithCoh.Theta.spinQuadraticOf S (spinCocycle Q) (fun _ _ => 1)
        (toBaseLoop S B.exterior B.exterior_nonempty γ).toImmersedLoop := by
  classical
  unfold ArithCoh.Theta.spinQuadraticOf
  exact if_congr (pushLoop_spinLiftPeriodic_one_iff B τ S Q e₁ e₂ he₁ he₂ hcharts γ) rfl rfl

/-- **The spin value of the plumbed spin structure on a pushed base loop is the base value**
(connected base). -/
theorem pushLoop_spinQuadratic [PreconnectedSpace X]
    (γ : ArithCoh.Theta.EmbeddedLoop (openAtlas S B.exterior B.exterior_nonempty)) :
    ArithCoh.Theta.spinQuadratic _ (spinCocycle (plumbingSpinAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts))
        (spinData_spinCocycle (plumbingSpinAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts))
        (pushLoop B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) γ).toImmersedLoop =
      ArithCoh.Theta.spinQuadratic S (spinCocycle Q) (spinData_spinCocycle Q)
        (toBaseLoop S B.exterior B.exterior_nonempty γ).toImmersedLoop := by
  rw [spinQuadratic_spinCocycle_eq_one, spinQuadratic_spinCocycle_eq_one]
  exact pushLoop_spinQuadraticOf_one B τ S Q e₁ e₂ he₁ he₂ hcharts γ

end Spin

end ArithCoh.Jorgenson.Degeneration.FibreMarking
