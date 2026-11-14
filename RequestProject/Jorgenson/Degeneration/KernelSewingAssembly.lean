module

public import RequestProject.Jorgenson.Degeneration.KernelSewingContinuity

/-!
# `KernelSewing`: the lifted kernels on the plumbing fibre

Let `L` be a tower level with Fay data `T`, `τ = stepParam L T m`, `R` a reserved pair of `L` and
`K : FixedScalarKernelData R.R L.S R.r₁ R.r₂` scalar kernel data of `L` w.r.t. `R` (Cauchy
kernels with poles in the `R`-disks, a third-kind seed). With `D = T.base.N.fixed (inr ())`
(Codex's `B`-kernel data, for which `τ` is admissible) we sew, on the exterior `W` of the lifted
reserved disks in `Fiber L.B τ`:

* the `R`-kernels, for each pole `w` separately (`kernelScalar'`): the seed `K.kernelScalar l · · w`
  is a local covector family on `R.R.exterior`, holomorphic near the `B`-disks, so
  `sewn_localCov` applies; the coefficients `kA l w` depend continuously on `w`
  (`famCoeffs_continuousOn`), giving joint continuity in `(z, w)`;
* the third-kind seed `K.seed` (`seed₃`).

Near the lifted reserved disks the sewn objects are the old ones plus the exterior correction,
which is holomorphic there; so all principal/regular expansions of `K` persist with regular parts
shifted by the correction. The first-kind seeds are Codex's forms `T.base.N.form … m a`
restricted to `W`. This gives `LiftedKernels L T m R` for **every** `m`
(`liftedKernels`), hence `PairTower.kernelSewing : PairTower.KernelSewing`.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Filter

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.KernelSewing

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.IteratedPlumbing ArithCoh.Jorgenson.Degeneration.PairTower

attribute [local instance] fiberChartedSpace

section Point

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel (⊤ : ℕ∞) X]
variable {B : BaseCharts X} (τ : Parameter) {S : FiniteHolAtlas X}

theorem secondLevel_point (k : S.ι) (c : OpenPartialHomeomorph X ℂ) (hk : S.chart k = c)
    (x : Fiber B τ) (hx : x ∈ (differentialChart B τ S (Sum.inl k)).source) :
    ∃ x₀ : B.exterior, exteriorInclusion B τ x₀ = x ∧ (x₀ : X) ∈ c.source ∧
      differentialChart B τ S (Sum.inl k) x = c x₀ := by
  rw [differentialChart_inl_source, hk] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  refine ⟨x₀, rfl, hx₀, ?_⟩
  change ((S.chart k).subtypeRestr B.exterior_nonempty).lift_openEmbedding
    (exterior_openEmbedding B τ) (exteriorInclusion B τ x₀) = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  change S.chart k x₀ = _
  rw [hk]

end Point

variable {g d : ℕ}

section Assembly

variable (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) (R : ReservedCharts L.B L.S)
variable (K : FixedScalarKernelData R.R L.S R.r₁ R.r₂)

/-- Codex's `B`-kernel data used for the sewing. -/
abbrev bData : FixedKernelData L.B L.S L.e₁ L.e₂ := T.base.N.fixed (Sum.inr ())

theorem bData_valid :
    ‖(stepParam L T m).value‖ < (bData L T).radius ∧
      (bData L T).columns.admissible (stepParam L T m).value :=
  sequenceParameter_valid T.base.N.fixed (Sum.inr ()) m

/-- The two `B`-chart indices. -/
def eB : Fin 2 → L.S.ι := ![L.e₁, L.e₂]

/-- The two reserved chart indices. -/
def rB : Fin 2 → L.S.ι := ![R.r₁, R.r₂]

/-- The exterior of the lifted reserved disks. -/
abbrev liftW : Opens (Fiber L.B (stepParam L T m)) := (secondLevelCharts (stepParam L T m) R).exterior

abbrev liftAtlas : FiniteHolAtlas (Fiber L.B (stepParam L T m)) :=
  plumbingDifferentialAtlas L.B (stepParam L T m) L.S L.hcharts L.hfirst L.hsecond

theorem B_first_sub : L.B.first.source ⊆ (R.R.exterior : Set L.X) :=
  source_subset_exterior R.R L.B.first R.first_first.symm R.second_first.symm

theorem B_second_sub : L.B.second.source ⊆ (R.R.exterior : Set L.X) :=
  source_subset_exterior R.R L.B.second R.first_second.symm R.second_second.symm

theorem R_first_sub : R.R.first.source ⊆ (L.B.exterior : Set L.X) :=
  source_subset_exterior L.B R.R.first R.first_first R.first_second

theorem R_second_sub : R.R.second.source ⊆ (L.B.exterior : Set L.X) :=
  source_subset_exterior L.B R.R.second R.second_first R.second_second

theorem closedBall_sub_eB (i : Fin 2) :
    Metric.closedBall (0 : ℂ) 1 ⊆
      ((openAtlas L.S R.R.exterior R.R.exterior_nonempty).chart (eB L i)).target := by
  intro z hz
  rw [openAtlas_target]
  fin_cases i
  · change z ∈ (L.S.chart L.e₁).target ∩ (L.S.chart L.e₁).symm ⁻¹' (R.R.exterior : Set L.X)
    rw [L.he₁]
    have ht := L.B.first_disk hz
    exact ⟨ht, B_first_sub L R (L.B.first.map_target ht)⟩
  · change z ∈ (L.S.chart L.e₂).target ∩ (L.S.chart L.e₂).symm ⁻¹' (R.R.exterior : Set L.X)
    rw [L.he₂]
    have ht := L.B.second_disk hz
    exact ⟨ht, B_second_sub L R (L.B.second.map_target ht)⟩

theorem rB_source_sub (i : Fin 2) : (L.S.chart (rB L R i)).source ⊆ (L.B.exterior : Set L.X) := by
  fin_cases i
  · change (L.S.chart R.r₁).source ⊆ _
    rw [R.hr₁]; exact R_first_sub L R
  · change (L.S.chart R.r₂).source ⊆ _
    rw [R.hr₂]; exact R_second_sub L R

theorem closedBall_sub_rB (i : Fin 2) :
    Metric.closedBall (0 : ℂ) 1 ⊆ (L.S.chart (rB L R i)).target := by
  fin_cases i
  · change _ ⊆ (L.S.chart R.r₁).target
    rw [R.hr₁]; exact R.R.first_disk
  · change _ ⊆ (L.S.chart R.r₂).target
    rw [R.hr₂]; exact R.R.second_disk

theorem rB_target_sub (i : Fin 2) :
    (L.S.chart (rB L R i)).target ⊆
      ((openAtlas L.S L.B.exterior L.B.exterior_nonempty).chart (rB L R i)).target := by
  intro z hz
  rw [openAtlas_target]
  exact ⟨hz, rB_source_sub L R i ((L.S.chart (rB L R i)).map_target hz)⟩

theorem liftW_neck : Set.range (neckInclusion L.B (stepParam L T m)) ⊆ (liftW L T m R : Set _) :=
  neck_subset_secondLevel_exterior (stepParam L T m) R

theorem liftW_over (x : L.B.exterior) (hx : exteriorInclusion L.B (stepParam L T m) x ∈ liftW L T m R) :
    (x : L.X) ∈ (R.R.exterior : Set L.X) :=
  (exteriorInclusion_mem_secondLevel_exterior (stepParam L T m) R x).mp hx

/-- Targets of the restricted fibre atlas at exterior charts. -/
theorem liftTarget_inl (k : L.S.ι) {z : ℂ}
    (hz : z ∈ ((openAtlas (liftAtlas L T m) (liftW L T m R)
      (secondLevelCharts (stepParam L T m) R).exterior_nonempty).chart (Sum.inl k)).target) :
    z ∈ ((openAtlas L.S L.B.exterior L.B.exterior_nonempty).chart k).target ∧
      z ∈ ((openAtlas L.S R.R.exterior R.R.exterior_nonempty).chart k).target := by
  rw [openAtlas_target] at hz
  obtain ⟨hz1, hz2⟩ := hz
  have hzB : z ∈ ((openAtlas L.S L.B.exterior L.B.exterior_nonempty).chart k).target := hz1
  refine ⟨hzB, ?_⟩
  have hsym : exteriorInclusion L.B (stepParam L T m)
      (((openAtlas L.S L.B.exterior L.B.exterior_nonempty).chart k).symm z) ∈ liftW L T m R := hz2
  have hU := liftW_over L T m R _ hsym
  rw [openAtlas_symm_val L.S L.B.exterior L.B.exterior_nonempty k hzB] at hU
  rw [openAtlas_target L.S L.B.exterior] at hzB
  rw [openAtlas_target]
  exact ⟨hzB.1, hU⟩

theorem liftTarget_inr {z : ℂ}
    (hz : z ∈ ((openAtlas (liftAtlas L T m) (liftW L T m R)
      (secondLevelCharts (stepParam L T m) R).exterior_nonempty).chart (Sum.inr ())).target) :
    z ∈ ((stepParam L T m).neck : Set ℂ) := by
  rw [openAtlas_target] at hz
  have h : z ∈ ((neckDifferentialAtlas (stepParam L T m)).chart ()).target := hz.1
  change z ∈ ((stepParam L T m).neck.openPartialHomeomorphSubtypeCoe
    (stepParam L T m).neck_nonempty).target at h
  rwa [Opens.openPartialHomeomorphSubtypeCoe_target] at h

/-! ### The sewn kernels -/

/-- The kernel seed with pole `w`. -/
def kc (l : Fin 2) (w : ℂ) : L.S.ι → ℂ → ℂ := fun k z => K.kernelScalar l k z w

/-- Its regular parts at the `B`-charts. -/
def kf (l : Fin 2) (w : ℂ) : Fin 2 → ℂ → ℂ := fun i z => K.kernelScalar l (eB L i) z w

theorem kf_holo (l : Fin 2) : ∀ w ∈ Metric.sphere (0 : ℂ) K.radius, ∀ i,
    DifferentiableOn ℂ (kf L R K l w i) (Metric.closedBall 0 1) :=
  fun w hw i => (K.kernel_scalar_holomorphic l (eB L i) w hw).mono (closedBall_sub_eB L R i)

theorem kf_joint (l : Fin 2) (i : Fin 2) :
    ContinuousOn (fun p : ℂ × ℂ => kf L R K l p.2 i p.1)
      (Metric.sphere 0 1 ×ˢ Metric.sphere 0 K.radius) :=
  (K.kernel_joint l (eB L i)).mono (prod_mono
    (Metric.sphere_subset_closedBall.trans (closedBall_sub_eB L R i)) subset_rfl)

theorem kc_localCov (l : Fin 2) (w : ℂ) (hw : w ∈ Metric.sphere (0 : ℂ) K.radius) :
    LocalCov L.S (R.R.exterior : Set L.X) (kc L R K l w) :=
  LocalCov.of_openAtlas R.R.exterior_nonempty (fun k => K.kernel_scalar_holomorphic l k w hw)
    (fun k k' z hz => by rw [smul_eq_mul]; exact K.kernel_covector l k k' z hz w hw)

/-- The solved coefficients of the kernel with pole `w`. -/
def kA (l : Fin 2) : ℂ → CoeffSpace :=
  famCoeffs (Metric.sphere 0 K.radius) (kf L R K l) (kf_holo L R K l) (bData L T)
    (stepParam L T m).value

/-- **The sewn kernels on the fibre.** -/
def kernelScalar' (l : Fin 2) (i : L.S.ι ⊕ Unit) (z w : ℂ) : ℂ :=
  Sum.elim (sewnFamily (bData L T) (kc L R K l w) (kA L T m R K l w) (stepParam L T m).value
      (bData_valid L T m).1)
    (fun _ => sewnDifferential (stepParam L T m) 0 (coefficientFunction (kA L T m R K l w) 0)
      (coefficientFunction (kA L T m R K l w) 1)) i z

theorem kernel_localCov (l : Fin 2) (w : ℂ) (hw : w ∈ Metric.sphere (0 : ℂ) K.radius) :
    LocalCov (liftAtlas L T m) (liftW L T m R) (fun i z => kernelScalar' L T m R K l i z w) := by
  have h := sewn_localCov (bData L T) L.he₁ L.he₂ L.hcharts L.hfirst L.hsecond
    (R.R.exterior : Set L.X) (kc L R K l w) (kc_localCov L R K l w hw) 0 (kf L R K l w)
    (kf_holo L R K l w hw)
    (fun x _ _ => by simp [kc, kf, eB])
    (fun x _ _ => by simp [kc, kf, eB])
    (stepParam L T m) (bData_valid L T m).1 (bData_valid L T m).2 (liftW L T m R)
    (liftW_neck L T m R) (liftW_over L T m R)
  have he : kA L T m R K l w = sewnCoeffs (bData L T) (kf L R K l w) (kf_holo L R K l w hw)
      (stepParam L T m).value :=
    famCoeffs_of_mem _ _ _ _ _ hw
  unfold kernelScalar'
  rw [he]
  exact h

theorem kA_continuousOn (l : Fin 2) :
    ContinuousOn (kA L T m R K l) (Metric.sphere 0 K.radius) :=
  famCoeffs_continuousOn _ _ _ _ _ (isCompact_sphere 0 K.radius) (kf_joint L R K l)

theorem kernel'_joint (l : Fin 2) (i : L.S.ι ⊕ Unit) :
    ContinuousOn (Function.uncurry (kernelScalar' L T m R K l i))
      (((openAtlas (liftAtlas L T m) (liftW L T m R)
        (secondLevelCharts (stepParam L T m) R).exterior_nonempty).chart i).target ×ˢ
          Metric.sphere 0 K.radius) := by
  cases i with
  | inl k =>
    have h₁ : ContinuousOn (fun p : ℂ × ℂ => K.kernelScalar l k p.1 p.2)
        (((openAtlas (liftAtlas L T m) (liftW L T m R)
          (secondLevelCharts (stepParam L T m) R).exterior_nonempty).chart (Sum.inl k)).target ×ˢ
            Metric.sphere 0 K.radius) :=
      (K.kernel_joint l k).mono (prod_mono (fun z hz => (liftTarget_inl L T m R k hz).2) subset_rfl)
    have h₂ := (correction_continuousOn (bData L T) (stepParam L T m).value (bData_valid L T m).1
      (Metric.sphere 0 K.radius) (kA L T m R K l) (kA_continuousOn L T m R K l) k).mono
      (prod_mono (fun z hz => (liftTarget_inl L T m R k hz).1) subset_rfl)
    exact h₁.add h₂
  | inr u =>
    cases u
    exact (neck_continuousOn (stepParam L T m) 0 (Metric.sphere 0 K.radius) (kA L T m R K l)
      (kA_continuousOn L T m R K l)).mono
      (prod_mono (fun z hz => liftTarget_inr L T m R hz) subset_rfl)

/-- The regular open sets: those of `K`, intersected with the reserved chart targets. -/
def regularOpen' (i l : Fin 2) : Opens ℂ :=
  K.regularOpen i l ⊓ ⟨(L.S.chart (rB L R i)).target, (L.S.chart (rB L R i)).open_target⟩

/-- The regular parts: those of `K` plus the exterior correction. -/
def regularScalar' (i l : Fin 2) (z w : ℂ) : ℂ :=
  K.regularScalar i l z w +
    correction (bData L T) (kA L T m R K l w) (stepParam L T m).value (bData_valid L T m).1
      (rB L R i) z

theorem point_first (x : liftW L T m R)
    (hx : (x : Fiber L.B (stepParam L T m)) ∈ (secondLevelCharts (stepParam L T m) R).first.source) :
    ∃ x₀ : R.R.exterior, (x₀ : L.X) ∈ R.R.first.source ∧
      (secondLevelCharts (stepParam L T m) R).first x = R.R.first x₀ := by
  obtain ⟨x₀, hx₀, hs, hv⟩ := secondLevel_point (stepParam L T m) R.r₁ R.R.first R.hr₁ _ hx
  have hU : (x₀ : L.X) ∈ (R.R.exterior : Set L.X) := liftW_over L T m R x₀ (by rw [hx₀]; exact x.2)
  exact ⟨⟨x₀, hU⟩, hs, hv⟩

theorem point_second (x : liftW L T m R)
    (hx : (x : Fiber L.B (stepParam L T m)) ∈ (secondLevelCharts (stepParam L T m) R).second.source) :
    ∃ x₀ : R.R.exterior, (x₀ : L.X) ∈ R.R.second.source ∧
      (secondLevelCharts (stepParam L T m) R).second x = R.R.second x₀ := by
  obtain ⟨x₀, hx₀, hs, hv⟩ := secondLevel_point (stepParam L T m) R.r₂ R.R.second R.hr₂ _ hx
  have hU : (x₀ : L.X) ∈ (R.R.exterior : Set L.X) := liftW_over L T m R x₀ (by rw [hx₀]; exact x.2)
  exact ⟨⟨x₀, hU⟩, hs, hv⟩

/-! ### The lifted kernel data with a given seed -/

/-- **Lifted fixed scalar kernel data** with a given seed on the exterior of the lifted disks. -/
def liftedData (seed : Differential (openAtlas (liftAtlas L T m) (liftW L T m R)
      (secondLevelCharts (stepParam L T m) R).exterior_nonempty) ℂ)
    (residue : ℂ) (sr : Fin 2 → ℂ → ℂ)
    (hsr : ∀ i, DifferentiableOn ℂ (sr i) (Metric.closedBall 0 1))
    (h₁ : ∀ x : liftW L T m R,
      (x : Fiber L.B (stepParam L T m)) ∈ (secondLevelCharts (stepParam L T m) R).first.source →
      ‖(secondLevelCharts (stepParam L T m) R).first x‖ < 1 →
      coefficient seed (Sum.inl R.r₁) ((secondLevelCharts (stepParam L T m) R).first x) =
        residue / (secondLevelCharts (stepParam L T m) R).first x +
          sr 0 ((secondLevelCharts (stepParam L T m) R).first x))
    (h₂ : ∀ x : liftW L T m R,
      (x : Fiber L.B (stepParam L T m)) ∈ (secondLevelCharts (stepParam L T m) R).second.source →
      ‖(secondLevelCharts (stepParam L T m) R).second x‖ < 1 →
      coefficient seed (Sum.inl R.r₂) ((secondLevelCharts (stepParam L T m) R).second x) =
        -residue / (secondLevelCharts (stepParam L T m) R).second x +
          sr 1 ((secondLevelCharts (stepParam L T m) R).second x)) :
    FixedScalarKernelData (secondLevelCharts (stepParam L T m) R) (liftAtlas L T m)
      (Sum.inl R.r₁) (Sum.inl R.r₂) where
  first_chart := rfl
  second_chart := rfl
  radius := K.radius
  radius_pos := K.radius_pos
  radius_lt_quarter := K.radius_lt_quarter
  regularOpen := regularOpen' L R K
  closedDisk i l := le_inf (K.closedDisk i l) (closedBall_sub_rB L R i)
  regularScalar := regularScalar' L T m R K
  regular_joint i l := by
    show ContinuousOn (fun p : ℂ × ℂ => K.regularScalar i l p.1 p.2 +
        correction (bData L T) (kA L T m R K l p.2) (stepParam L T m).value (bData_valid L T m).1
          (rB L R i) p.1) ((regularOpen' L R K i l : Set ℂ) ×ˢ Metric.sphere 0 K.radius)
    refine ContinuousOn.add ?_ ?_
    · exact (K.regular_joint i l).mono (prod_mono inter_subset_left subset_rfl)
    · exact (correction_continuousOn (bData L T) (stepParam L T m).value (bData_valid L T m).1
        (Metric.sphere 0 K.radius) (kA L T m R K l) (kA_continuousOn L T m R K l) (rB L R i)).mono
        (prod_mono (inter_subset_right.trans (rB_target_sub L R i)) subset_rfl)
  regular_scalar_holomorphic i l w hw :=
    ((K.regular_scalar_holomorphic i l w hw).mono inter_subset_left).add
      ((correction_holomorphic (bData L T) (kA L T m R K l w) (stepParam L T m).value
        (bData_valid L T m).1 (rB L R i) (rB_source_sub L R i)).mono inter_subset_right)
  kernelScalar := kernelScalar' L T m R K
  kernel_joint := kernel'_joint L T m R K
  kernel_scalar_holomorphic l i w hw :=
    ((kernel_localCov L T m R K l w hw).toOpenAtlas _).1 i
  kernel_covector l i i' z hz w hw := by
    have h := ((kernel_localCov L T m R K l w hw).toOpenAtlas
      (secondLevelCharts (stepParam L T m) R).exterior_nonempty).2 i i' z hz
    rwa [smul_eq_mul] at h
  seedRegular := sr
  seedRegular_holomorphic := hsr
  seed := seed
  residue := residue
  seed_first := h₁
  seed_second := h₂
  kernel_first_regular x hx hlt w hw := by
    obtain ⟨x₀, hs, hv⟩ := point_first L T m R x hx
    rw [hv] at hlt ⊢
    have h := K.kernel_first_regular x₀ hs hlt w hw
    change K.kernelScalar 0 R.r₁ (R.R.first x₀) w + _ = K.regularScalar 0 0 (R.R.first x₀) w + _
    rw [h]
    rfl
  kernel_second_regular x hx hlt w hw := by
    obtain ⟨x₀, hs, hv⟩ := point_second L T m R x hx
    rw [hv] at hlt ⊢
    have h := K.kernel_second_regular x₀ hs hlt w hw
    change K.kernelScalar 1 R.r₂ (R.R.second x₀) w + _ = K.regularScalar 1 1 (R.R.second x₀) w + _
    rw [h]
    rfl
  kernel_first_principal x hx hlt w hw := by
    obtain ⟨x₀, hs, hv⟩ := point_first L T m R x hx
    rw [hv] at hlt ⊢
    have h := K.kernel_first_principal x₀ hs hlt w hw
    change _ = K.regularScalar 0 1 (R.R.first x₀) w + correction _ _ _ _ R.r₁ _ -
      (K.kernelScalar 1 R.r₁ (R.R.first x₀) w + correction _ _ _ _ R.r₁ _)
    rw [h]
    ring
  kernel_second_principal x hx hlt w hw := by
    obtain ⟨x₀, hs, hv⟩ := point_second L T m R x hx
    rw [hv] at hlt ⊢
    have h := K.kernel_second_principal x₀ hs hlt w hw
    change _ = K.regularScalar 1 0 (R.R.second x₀) w + correction _ _ _ _ R.r₂ _ -
      (K.kernelScalar 0 R.r₂ (R.R.second x₀) w + correction _ _ _ _ R.r₂ _)
    rw [h]
    ring

end Assembly

end ArithCoh.Jorgenson.Degeneration.KernelSewing
