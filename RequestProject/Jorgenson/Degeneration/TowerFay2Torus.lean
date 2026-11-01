module

public import RequestProject.Jorgenson.Degeneration.TowerFay2Data
public import RequestProject.Jorgenson.Degeneration.TowerTorusBase
public import RequestProject.Jorgenson.Degeneration.PairZeroTorusArea

/-!
# The bottom level of the redesigned tower: compatible torus marking

`TowerTorusBase` uses the torus marking `towerTorusMarking` with loops at height `b/4`, while the
Fay chains of every marked pair of the extended atlas (`aChainQ`, `bChainQ`) run on the lines
`Im W = b/8` and `Re W = 1/4` (to stay below all reserved pairs). So the old marking is **not**
compatible with the seeds. We replace it:

* `torusADataQ`, `torusBDataQ`: two-segment straight loops on `Im W = b/8` (`D = 1/2`) and
  `Re W = 1/4` from height `b/8` (`D = ib/2`) — the same charts and steps as `torusAData`,
  `torusBData`; `torusALoopQ`, `torusBLoopQ`, periods `1`, `ib` of `dW`;
* `torusMarkingQ`: the symplectic marking of `torusBaseAtlas b hb` on these loops, period matrix
  `(ib)`; `towerTorusMarkingQ`: pushed to the extended atlas `torusAtlasR`, period matrix `(ib)`,
  spin characteristic `0` for `torusSpinR … true true`;
* `oldLoopsQ M : OldLoops (torusSeedsQ M) (torusBPeriodsQ M (1/2) …) (towerTorusMarkingQ …)`:
  for **every** marked pair `M` of the extended atlas, the pushed loops lie in the exterior of `M`
  with chains *literally* `aChainQ M`, `bChainQ M` (`toBaseChain_aChainQ`, `toBaseChain_bChainQ`);
* `torusFay d : TowerFay (torusLevel d)` (explicit seeds `seedFayQ`, no choice) and
  `torusFay2 d h : TowerFay2 (torusLevel d)` from the arc residual `TorusArcResidual d`
  (`Nonempty (ArcPackage (torusLevel d) (torusFay d))`).
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.Degeneration.MarkingLift ArithCoh.Jorgenson.Degeneration.TowerTorusBase
open ArithCoh.Jorgenson.ThetaBridge

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay2

open ArithCoh.Jorgenson.Degeneration.PairZero

variable (b : ℝ) (hb : 0 < b)

/-! ### The loops on `Im W = b/8` and `Re W = 1/4` -/

/-- The A-loop data on `Im W = b/8`. -/
def torusADataQ : TwoSegData b hb where
  k₀ := (false, false)
  k₁ := (true, false)
  W := ((1 / 4 : ℝ) : ℂ) + ((b / 8 : ℝ) : ℂ) * I
  D := ((1 / 2 : ℝ) : ℂ)
  D_ne := by norm_num
  mem₀ t ht := by
    obtain ⟨h0, h1⟩ := mem_uIcc01 ht
    apply mem_target_inl b hb <;> simp [lineSeg, offset] <;> field_simp <;> nlinarith
  mem₁ t ht := by
    obtain ⟨h0, h1⟩ := mem_uIcc01 ht
    apply mem_target_inl b hb <;> simp [lineSeg, offset] <;> field_simp <;> nlinarith
  period := (mem_lat_iff b hb).mpr ⟨1, 0, by push_cast; ring⟩
  inj θ θ' hθ hθ' h := by
    obtain ⟨m, n, hm, -⟩ := lat_re_im b hb h
    simp at hm
    have h1 : (m : ℝ) < 1 := by linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
    have h2 : (-1 : ℝ) < m := by linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
    have : m = 0 := by
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    rw [this] at hm
    simp at hm
    linarith

/-- The B-loop data on `Re W = 1/4`, starting at height `b/8`. -/
def torusBDataQ : TwoSegData b hb where
  k₀ := (false, false)
  k₁ := (false, true)
  W := ((1 / 4 : ℝ) : ℂ) + ((b / 8 : ℝ) : ℂ) * I
  D := ((b / 2 : ℝ) : ℂ) * I
  D_ne := by
    have : (b / 2 : ℝ) ≠ 0 := by positivity
    simpa using this
  mem₀ t ht := by
    obtain ⟨h0, h1⟩ := mem_uIcc01 ht
    apply mem_target_inl b hb <;> simp [lineSeg, offset] <;> field_simp <;> nlinarith
  mem₁ t ht := by
    obtain ⟨h0, h1⟩ := mem_uIcc01 ht
    apply mem_target_inl b hb <;> simp [lineSeg, offset] <;> field_simp <;> nlinarith
  period := (mem_lat_iff b hb).mpr ⟨0, 1, by push_cast; ring⟩
  inj θ θ' hθ hθ' h := by
    obtain ⟨m, n, -, hn⟩ := lat_re_im b hb h
    simp at hn
    have hn' : (θ' - θ) / 2 = n := by
      field_simp
      nlinarith
    have h1 : (n : ℝ) < 1 := by linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
    have h2 : (-1 : ℝ) < n := by linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
    have : n = 0 := by
      have h1' : n < 1 := by exact_mod_cast h1
      have h2' : -1 < n := by exact_mod_cast h2
      omega
    rw [this] at hn'
    simp at hn'
    linarith

/-- **The A-loop on `Im W = b/8`.** -/
def torusALoopQ : ArithCoh.Theta.EmbeddedLoop (torusBaseAtlas b hb) := (torusADataQ b hb).loop

/-- **The B-loop on `Re W = 1/4`.** -/
def torusBLoopQ : ArithCoh.Theta.EmbeddedLoop (torusBaseAtlas b hb) := (torusBDataQ b hb).loop

theorem torusALoopQ_dW :
    ArithCoh.Theta.chainIntegral _ (torusALoopQ b hb).toChartLoop (torusDW b hb) = 1 := by
  rw [torusALoopQ, TwoSegData.dW_period]
  simp [torusADataQ]

theorem torusBLoopQ_dW :
    ArithCoh.Theta.chainIntegral _ (torusBLoopQ b hb).toChartLoop (torusDW b hb) =
      (b : ℂ) * I := by
  rw [torusBLoopQ, TwoSegData.dW_period]
  simp [torusBDataQ]
  ring

/-! ### The marking -/

/-- **The symplectic marking of the torus on the lines `Im W = b/8`, `Re W = 1/4`.** -/
def torusMarkingQ (hA : TorusAreaIdentity b hb) :
    ArithCoh.Theta.SymplecticMarking (torusBaseAtlas b hb) Unit where
  a _ := torusALoopQ b hb
  b _ := torusBLoopQ b hb
  holo_alt f g := by
    obtain ⟨c, rfl⟩ := torus_exists_smul b hb f
    obtain ⟨d, rfl⟩ := torus_exists_smul b hb g
    simp only [map_smul, torusALoopQ_dW, torusBLoopQ_dW, Finset.univ_unique,
      Finset.sum_singleton, smul_eq_mul]
    ring
  inner_eq P f g := by
    obtain ⟨c, rfl⟩ := torus_exists_smul b hb f
    obtain ⟨d, rfl⟩ := torus_exists_smul b hb g
    rw [formInner_smul_smul, hA P]
    simp only [map_smul, torusALoopQ_dW, torusBLoopQ_dW, Finset.univ_unique,
      Finset.sum_singleton, smul_eq_mul, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  generates γ := by
    obtain ⟨m, n, hmn⟩ := (mem_lat_iff b hb).mp (torusDW_loop_mem_lat b hb γ)
    refine ⟨fun _ => m, fun _ => n, fun f => ?_⟩
    obtain ⟨c, rfl⟩ := torus_exists_smul b hb f
    simp only [map_smul, torusALoopQ_dW, torusBLoopQ_dW, Finset.univ_unique,
      Finset.sum_singleton, smul_eq_mul, hmn]
    ring

theorem torusMarkingQ_isNormalized (hA : TorusAreaIdentity b hb) :
    ArithCoh.Theta.IsNormalizedPeriodMatrix _ (torusMarkingQ b hb hA) (Ωt b) := by
  refine ⟨fun _ => torusDW b hb, fun i j => ?_, fun i j => ?_⟩
  · simp only [ArithCoh.Theta.SymplecticMarking.A_apply]
    exact (torusALoopQ_dW b hb).trans (if_pos trivial).symm
  · simp only [ArithCoh.Theta.SymplecticMarking.B_apply]
    exact (torusBLoopQ_dW b hb).symm

theorem torusMarkingQ_periodMatrix (hA : TorusAreaIdentity b hb) :
    ArithCoh.Theta.periodMatrix _ (torusMarkingQ b hb hA) = Ωt b :=
  ArithCoh.Theta.periodMatrix_eq_of_isNormalized _ _ (torusMarkingQ_isNormalized b hb hA)

theorem torusADataQ_join_seam :
    (spinCocycle (torusMarkedSpin b hb true true)).coeff ((torusADataQ b hb).idx 0)
        ((torusADataQ b hb).idx 1) ((torusADataQ b hb).crv 0 1) *
      (spinCocycle (torusMarkedSpin b hb true true)).coeff ((torusADataQ b hb).idx 1)
        ((torusADataQ b hb).idx 0) ((torusADataQ b hb).crv 1 1) = -1 := by
  rw [TwoSegData.spin_join_seam]
  convert charExp_true_one using 2
  simp [torusADataQ]

theorem torusBDataQ_join_seam :
    (spinCocycle (torusMarkedSpin b hb true true)).coeff ((torusBDataQ b hb).idx 0)
        ((torusBDataQ b hb).idx 1) ((torusBDataQ b hb).crv 0 1) *
      (spinCocycle (torusMarkedSpin b hb true true)).coeff ((torusBDataQ b hb).idx 1)
        ((torusBDataQ b hb).idx 0) ((torusBDataQ b hb).crv 1 1) = -1 := by
  rw [TwoSegData.spin_join_seam]
  convert charExp_true_two using 2
  simp [torusBDataQ]
  field_simp

theorem torusALoopQ_spinQuadratic :
    ArithCoh.Theta.spinQuadratic _ (spinCocycle (torusMarkedSpin b hb true true))
      (spinData_spinCocycle (torusMarkedSpin b hb true true)) (torusALoopQ b hb).toImmersedLoop = 0 :=
  spinQuadratic_eq_zero b hb _ (torusADataQ_join_seam b hb)

theorem torusBLoopQ_spinQuadratic :
    ArithCoh.Theta.spinQuadratic _ (spinCocycle (torusMarkedSpin b hb true true))
      (spinData_spinCocycle (torusMarkedSpin b hb true true)) (torusBLoopQ b hb).toImmersedLoop = 0 :=
  spinQuadratic_eq_zero b hb _ (torusBDataQ_join_seam b hb)

/-! ### The marking of the extended atlas -/

variable (d : ℕ)

/-- **The compatible marking of `torusAtlasR`**: the loops `torusALoopQ`, `torusBLoopQ` pushed to
the extended atlas. -/
def towerTorusMarkingQ : ArithCoh.Theta.SymplecticMarking (torusAtlasR b hb d) Unit :=
  PairOne.subPushMarking (torusAtlasR_subQ b hb d) (retQ_source b hb d) Sum.inl_injective
    (torusMarkingQ b hb (PairZero.torusAreaIdentity b hb))

theorem towerTorusMarkingQ_periodMatrix :
    ArithCoh.Theta.periodMatrix _ (towerTorusMarkingQ b hb d) = Ωt b :=
  (PairOne.sub_periodMatrix (torusAtlasR_subQ b hb d) (retQ_source b hb d) Sum.inl_injective
    _).trans (torusMarkingQ_periodMatrix b hb _)

theorem towerTorusMarkingQ_spin :
    ArithCoh.Theta.IsSpinCharacteristic (torusAtlasR b hb d) (towerTorusMarkingQ b hb d)
      (spinCocycle (torusSpinR b hb d true true))
      (spinData_spinCocycle (torusSpinR b hb d true true))
      (0 : ArithCoh.Theta.HalfChar Unit) := by
  have hQ := PairOne.sub_spinQuadratic (torusAtlasR_subQ b hb d) (torusSpinR b hb d true true)
    (PairZero.torusMarkedSpin b hb true true) (fun _ _ _ _ => rfl)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact (torusALoopQ_spinQuadratic b hb).symm.trans (hQ _).symm
  · exact (torusBLoopQ_spinQuadratic b hb).symm.trans (hQ _).symm

/-! ### Compatibility with the seeds of every marked pair -/

variable {b hb d}

theorem toBaseChain_aChainQ (M : PairSpec b hb d) :
    letI := torusChartedSpace b hb
    toBaseChain (torusAtlasR b hb d) M.B.exterior M.B.exterior_nonempty (aChainQ M) =
      ((towerTorusMarkingQ b hb d).a ()).chain := by
  letI := torusChartedSpace b hb
  have hi : (toBaseChain (torusAtlasR b hb d) M.B.exterior M.B.exterior_nonempty
      (aChainQ M)).index = ((towerTorusMarkingQ b hb d).a ()).chain.index := by
    funext k
    fin_cases k <;> rfl
  have hc : (toBaseChain (torusAtlasR b hb d) M.B.exterior M.B.exterior_nonempty
      (aChainQ M)).curve = ((towerTorusMarkingQ b hb d).a ()).chain.curve := by
    funext k t
    fin_cases k
    · change seg _ _ t = lineSeg _ _ t
      simp [seg, lineSeg, aWQ, aDQ, torusADataQ]
    · change seg _ _ t = lineSeg _ _ t
      simp only [seg, lineSeg, aWQ, aDQ, torusADataQ]
      push_cast
      ring
  exact chartChain_ext hi hc

theorem toBaseChain_bChainQ (M : PairSpec b hb d) :
    letI := torusChartedSpace b hb
    toBaseChain (torusAtlasR b hb d) M.B.exterior M.B.exterior_nonempty (bChainQ M) =
      ((towerTorusMarkingQ b hb d).b ()).chain := by
  letI := torusChartedSpace b hb
  have hi : (toBaseChain (torusAtlasR b hb d) M.B.exterior M.B.exterior_nonempty
      (bChainQ M)).index = ((towerTorusMarkingQ b hb d).b ()).chain.index := by
    funext k
    fin_cases k <;> rfl
  have hc : (toBaseChain (torusAtlasR b hb d) M.B.exterior M.B.exterior_nonempty
      (bChainQ M)).curve = ((towerTorusMarkingQ b hb d).b ()).chain.curve := by
    funext k t
    fin_cases k
    · change seg _ _ t = lineSeg _ _ t
      simp [seg, lineSeg, bWQ, bDQ, torusBDataQ]
    · change seg _ _ t = lineSeg _ _ t
      simp only [seg, lineSeg, bWQ, bDQ, torusBDataQ]
      push_cast
      ring
  exact chartChain_ext hi hc

/-- **The compatible old loops of every marked pair** of the extended torus atlas: the loops of
`towerTorusMarkingQ` lie in the exterior of `M`, with chains literally `aChainQ M`, `bChainQ M`. -/
def oldLoopsQ (M : PairSpec b hb d) :
    letI := torusChartedSpace b hb
    OldLoops (seedFayQ M).N (seedFayQ M).P (towerTorusMarkingQ b hb d) :=
  letI := torusChartedSpace b hb
  { aE := fun _ => liftLoop (torusAtlasR b hb d) M.B.exterior M.B.exterior_nonempty
      ((towerTorusMarkingQ b hb d).a ()) (aChainQ M) (aChainQ_closed M) (toBaseChain_aChainQ M)
    bE := fun _ => liftLoop (torusAtlasR b hb d) M.B.exterior M.B.exterior_nonempty
      ((towerTorusMarkingQ b hb d).b ()) (bChainQ M) (bChainQ_closed M) (toBaseChain_bChainQ M)
    base_a := fun _ => (toBaseLoop_liftLoop _ _ _ _ _ _ _).symm
    base_b := fun _ => (toBaseLoop_liftLoop _ _ _ _ _ _ _).symm
    fay_a := fun _ => ⟨rfl, rfl⟩
    fay_b := fun _ => ⟨rfl, rfl⟩ }

/-! ### The bottom level -/

variable (d)

/-- **The Fay data of the bottom level** with the compatible marking and the explicit seeds
`seedFayQ` (no choice). -/
def torusFay : TowerFay (torusLevel d) where
  mB := towerTorusMarkingQ (towerB d) (towerB_pos d) d
  hε := towerTorusMarkingQ_spin (towerB d) (towerB_pos d) d
  base := (seedFayQ (oldSpec (towerB d) (towerB_pos d) d)).castΩ
    (towerTorusMarkingQ_periodMatrix (towerB d) (towerB_pos d) d).symm
  res k := (seedFayQ (resSpec (towerB d) (towerB_pos d) (towerB_le d) k)).castΩ
    (towerTorusMarkingQ_periodMatrix (towerB d) (towerB_pos d) d).symm

/-- **Compatibility of the bottom level** for the base pair. -/
def torusOldB : OldLoops (torusFay d).base.N (torusFay d).base.P (torusFay d).mB :=
  oldLoopsQ (oldSpec (towerB d) (towerB_pos d) d)

/-- **Compatibility of the bottom level** for every reserved pair. -/
def torusOldR (k : Fin d) : OldLoops ((torusFay d).res k).N ((torusFay d).res k).P (torusFay d).mB :=
  oldLoopsQ (resSpec (towerB d) (towerB_pos d) (towerB_le d) k)

theorem torusFay_compatible : (torusFay d).Compatible := ⟨torusOldB d⟩

/-- **Residual (arcs on the torus base).** Embedded C¹ crossing arcs for the old marked pair and
for every reserved pair of the bottom level, with the crossing periods of `crossingArcQ`, radial
junctions, spin evenness of all neck closures for `torusSpinR … true true`, and the avoidance and
cut-surface conditions w.r.t. the loops `Im W = b/8`, `Re W = 1/4` (the analogue, for every
marked pair `M`, of pair 0's `smoothArc` together with `b1Loop_spinQuadratic`). -/
def TorusArcResidual : Prop := Nonempty (ArcPackage (torusLevel d) (torusFay d))

/-- **The redesigned Fay data of the bottom level**, from the arc residual. -/
def torusFay2 (h : TorusArcResidual d) : TowerFay2 (torusLevel d) where
  toTowerFay := torusFay d
  oldB := torusOldB d
  oldR := torusOldR d
  arcs := Classical.choice h

end ArithCoh.Jorgenson.Degeneration.TowerFay2
