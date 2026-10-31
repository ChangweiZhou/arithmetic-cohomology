module

public import RequestProject.Jorgenson.Degeneration.PairZeroP1SeedDiff

/-!
# The normalized fixed seeds of the P¹ base `tateBase` (genus 0, `ι = Empty`)

Affine coordinate `z` on `P¹`, marked coordinates `z₁ = 2z` (`tateE1`) and `z₂ = 2/z = 4/z₁`
(`tateE2`), fixed exterior `1/8 < |z| < 8`, pole circle `|w| = 1/8`.

* the third-kind seed `p1Seed = (2πi)⁻¹ dz/z` (residue `+(2πi)⁻¹` in `z₁`, `-(2πi)⁻¹` in `z₂`,
  zero regular parts);
* the Cauchy kernels
  `p1Kernel 1 w = (z₁⁻¹ - (z₁ - w)⁻¹) dz₁ = (z⁻¹ - (z - w/2)⁻¹) dz` (pole in the first marked
  disk; in `z₂` it is `w/(4 - w z₂) dz₂`), and
  `p1Kernel 0 w = (z₂⁻¹ - (z₂ - w)⁻¹) dz₂ = w/(2 - w z) dz` (pole in the second marked disk;
  in `z₁` it is `w/(4 - w z₁) dz₁`); the regular-part matrix is
  `![![w/(4 - w z), 0], ![0, w/(4 - w z)]]`;
* `p1ScalarKernelData : FixedScalarKernelData tateBase tateP1Atlas tateE1 tateE2` — all
  joint-continuity, holomorphy, covector and principal-part fields proved;
* **`pairZeroN₀ : NormalizedSeedCollection (ι := Empty) tateBase tateP1Atlas tateE1 tateE2`**;
* `p1CrossingArc r`: the radial segment `z = 2/r → r/2` in the chart `chartN`;
* **`pairZeroP₀ r hr hr1 : FixedBPeriodData pairZeroN₀ r hr hr1`**.
-/

@[expose] public noncomputable section

open Set Topology Filter
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.Degeneration.Fay

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

/-! ### Elementary non-vanishing facts -/

theorem p1Ann_ne_zero {z : ℂ} (hz : z ∈ p1Ann) : z ≠ 0 := by
  intro h; have := hz.1; rw [h, norm_zero] at this; linarith

theorem sub_ne_zero_of_norm_lt {a b : ℂ} (h : ‖b‖ < ‖a‖) : a - b ≠ 0 := by
  intro h0; rw [sub_eq_zero] at h0; rw [h0] at h; exact lt_irrefl _ h

theorem const_sub_mul_ne {w z : ℂ} {c : ℂ} (h : ‖w * z‖ < ‖c‖) : c - w * z ≠ 0 :=
  sub_ne_zero_of_norm_lt h

theorem two_sub_ne {w z : ℂ} (hw : ‖w‖ ≤ 1 / 8) (hz : z ∈ p1Ann) : (2 : ℂ) - w * z ≠ 0 := by
  apply const_sub_mul_ne
  rw [norm_mul]
  have : ‖w‖ * ‖z‖ ≤ 1 / 8 * 8 := by
    have := hz.2.le
    exact mul_le_mul hw this (norm_nonneg _) (by norm_num)
  norm_num at this ⊢
  linarith

theorem sub_half_ne {w z : ℂ} (hw : ‖w‖ ≤ 1 / 8) (hz : z ∈ p1Ann) : z - 2⁻¹ * w ≠ 0 := by
  apply sub_ne_zero_of_norm_lt
  rw [norm_mul]
  norm_num
  linarith [hz.1]

theorem four_sub_ne {w z : ℂ} (hw : ‖w‖ ≤ 1 / 8) (hz : ‖z‖ < 2) : (4 : ℂ) - w * z ≠ 0 := by
  apply const_sub_mul_ne
  rw [norm_mul]
  have : ‖w‖ * ‖z‖ ≤ 1 / 8 * 2 :=
    mul_le_mul hw hz.le (norm_nonneg _) (by norm_num)
  norm_num at this ⊢
  linarith

theorem norm_le_of_sphere {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) (1 / 8)) : ‖w‖ ≤ 1 / 8 :=
  (mem_sphere_zero_iff_norm.mp hw).le

/-! ### The third-kind seed `(2πi)⁻¹ dz/z` -/

/-- `1/(2πi)`, in the exact form of `NormalizedSeedCollection.seedResidues`. -/
def p1Resid : ℂ := 1 / (((2 * Real.pi : ℝ) : ℂ) * Complex.I)

def p1SeedFun (z : ℂ) : ℂ := p1Resid * z⁻¹

theorem p1SeedFun_holo : DifferentiableOn ℂ p1SeedFun p1Ann := fun _ hz =>
  ((differentiableAt_inv (p1Ann_ne_zero hz)).const_mul _).differentiableWithinAt

/-- **The third-kind seed** `(2πi)⁻¹ dz/z` on the fixed exterior. -/
def p1Seed : Differential extP1 ℂ := p1Diff p1SeedFun p1SeedFun_holo

theorem p1Seed_e1 {u : ℂ} (hu : u ≠ 0) : coefficient p1Seed tateE1 u = p1Resid / u := by
  rw [p1Seed, coefficient_p1Diff_e1, p1SeedFun]
  field_simp

theorem p1Seed_e2 {u : ℂ} (hu : u ≠ 0) : coefficient p1Seed tateE2 u = -p1Resid / u := by
  rw [p1Seed, coefficient_p1Diff_e2 _ _ hu, p1SeedFun]
  field_simp

/-! ### The Cauchy kernels -/

/-- `k₀ w z = w/(2 - w z)` (i.e. `(z₂⁻¹ - (z₂ - w)⁻¹) dz₂`) and
`k₁ w z = z⁻¹ - (z - w/2)⁻¹` (i.e. `(z₁⁻¹ - (z₁ - w)⁻¹) dz₁`). -/
def p1KFun : Fin 2 → ℂ → ℂ → ℂ :=
  ![fun w z => w / (2 - w * z), fun w z => z⁻¹ - (z - 2⁻¹ * w)⁻¹]

theorem p1KFun_zero (w z : ℂ) : p1KFun 0 w z = w / (2 - w * z) := rfl
theorem p1KFun_one (w z : ℂ) : p1KFun 1 w z = z⁻¹ - (z - 2⁻¹ * w)⁻¹ := rfl

theorem p1KFun_holo (j : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ 1 / 8) :
    DifferentiableOn ℂ (p1KFun j w) p1Ann := by
  intro z hz
  fin_cases j
  · change DifferentiableWithinAt ℂ (fun z => w / (2 - w * z)) p1Ann z
    exact ((differentiableAt_const _).div ((differentiableAt_const _).sub
      ((differentiableAt_const _).mul differentiableAt_id)) (two_sub_ne hw hz)).differentiableWithinAt
  · change DifferentiableWithinAt ℂ (fun z => z⁻¹ - (z - 2⁻¹ * w)⁻¹) p1Ann z
    refine ((differentiableAt_inv (p1Ann_ne_zero hz)).sub ?_).differentiableWithinAt
    exact (differentiableAt_inv (sub_half_ne hw hz)).comp z
      (differentiableAt_id.sub (differentiableAt_const _))

/-- The joint domain `{(w, z) : |w| ≤ 1/8, z ∈ p1Ann}`. -/
def p1KDom : Set (ℂ × ℂ) := {q | ‖q.1‖ ≤ 1 / 8 ∧ q.2 ∈ p1Ann}

theorem p1KFun_joint (j : Fin 2) :
    ContinuousOn (fun q : ℂ × ℂ => p1KFun j q.1 q.2) p1KDom := by
  fin_cases j
  · change ContinuousOn (fun q : ℂ × ℂ => q.1 / (2 - q.1 * q.2)) p1KDom
    exact continuousOn_fst.div (continuousOn_const.sub (continuousOn_fst.mul continuousOn_snd))
      (fun q hq => two_sub_ne hq.1 hq.2)
  · change ContinuousOn (fun q : ℂ × ℂ => q.2⁻¹ - (q.2 - 2⁻¹ * q.1)⁻¹) p1KDom
    exact (continuousOn_snd.inv₀ (fun q hq => p1Ann_ne_zero hq.2)).sub
      ((continuousOn_snd.sub (continuousOn_const.mul continuousOn_fst)).inv₀
        (fun q hq => sub_half_ne hq.1 hq.2))

/-- The kernel coefficients in all charts of `tateP1Atlas`. -/
def p1KernelScalar (j : Fin 2) (i : tateP1Atlas.ι) (u w : ℂ) : ℂ :=
  deriv (p1Coord i) u * p1KFun j w (p1Coord i u)

/-- The kernel at a fixed pole `w` as an actual differential on the exterior. -/
def p1Kernel (j : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ 1 / 8) : Differential extP1 ℂ :=
  p1Diff (p1KFun j w) (p1KFun_holo j hw)

theorem coefficient_p1Kernel (j : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ 1 / 8) (i : tateP1Atlas.ι) (u : ℂ) :
    coefficient (p1Kernel j hw) i u = p1KernelScalar j i u w := rfl

theorem p1Kernel_joint (j : Fin 2) (i : tateP1Atlas.ι) :
    ContinuousOn (Function.uncurry (p1KernelScalar j i))
      ((extP1.chart i).target ×ˢ Metric.sphere 0 (1 / 8)) := by
  have hd : ContinuousOn (deriv (p1Coord i)) (extP1.chart i).target :=
    ((p1Coord_differentiableOn i).deriv (extP1.chart i).open_target).continuousOn
  have hc : ContinuousOn (p1Coord i) (extP1.chart i).target :=
    (p1Coord_differentiableOn i).continuousOn
  change ContinuousOn (fun p : ℂ × ℂ => deriv (p1Coord i) p.1 * p1KFun j p.2 (p1Coord i p.1)) _
  refine (hd.comp continuousOn_fst (fun p hp => hp.1)).mul ?_
  refine (p1KFun_joint j).comp (f := fun p : ℂ × ℂ => (p.2, p1Coord i p.1))
    (continuousOn_snd.prodMk (hc.comp continuousOn_fst (fun p hp => hp.1))) ?_
  intro p hp
  refine ⟨norm_le_of_sphere hp.2, ?_⟩
  change p1Coord i p.1 ∈ p1Ann
  rw [p1Coord_target hp.1]
  exact extCoord_mem_p1Ann _

/-! ### The regular parts -/

/-- `w/(4 - w z)`: the kernel `0` read in `z₁`, and the kernel `1` read in `z₂`. -/
def p1Reg (z w : ℂ) : ℂ := w / (4 - w * z)

def p1RegularScalar : Fin 2 → Fin 2 → ℂ → ℂ → ℂ := ![![p1Reg, 0], ![0, p1Reg]]

abbrev p1Ball2 : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩

theorem p1Reg_joint :
    ContinuousOn (Function.uncurry p1Reg) ((p1Ball2 : Set ℂ) ×ˢ Metric.sphere 0 (1 / 8)) := by
  change ContinuousOn (fun p : ℂ × ℂ => p.2 / (4 - p.2 * p.1)) _
  refine continuousOn_snd.div (continuousOn_const.sub (continuousOn_snd.mul continuousOn_fst)) ?_
  intro p hp
  exact four_sub_ne (norm_le_of_sphere hp.2) (by simpa using hp.1)

theorem p1Reg_holo {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) (1 / 8)) :
    DifferentiableOn ℂ (fun z => p1Reg z w) (p1Ball2 : Set ℂ) := by
  intro z hz
  exact ((differentiableAt_const _).div ((differentiableAt_const _).sub
    ((differentiableAt_const _).mul differentiableAt_id))
    (four_sub_ne (norm_le_of_sphere hw) (by simpa using hz))).differentiableWithinAt

theorem p1RegularScalar_joint (i j : Fin 2) :
    ContinuousOn (Function.uncurry (p1RegularScalar i j))
      ((p1Ball2 : Set ℂ) ×ˢ Metric.sphere 0 (1 / 8)) := by
  fin_cases i <;> fin_cases j
  · exact p1Reg_joint
  · exact continuousOn_const
  · exact continuousOn_const
  · exact p1Reg_joint

theorem p1RegularScalar_holo (i j : Fin 2) {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) (1 / 8)) :
    DifferentiableOn ℂ (fun z => p1RegularScalar i j z w) (p1Ball2 : Set ℂ) := by
  fin_cases i <;> fin_cases j
  · exact p1Reg_holo hw
  · exact differentiableOn_const 0
  · exact differentiableOn_const 0
  · exact p1Reg_holo hw

/-! ### The local identities in the marked charts -/

theorem kernel0_e1 {u w : ℂ} (hu : ‖u‖ < 1) (hw : ‖w‖ ≤ 1 / 8) :
    p1KernelScalar 0 tateE1 u w = p1Reg u w := by
  have h4 := four_sub_ne hw (by linarith : ‖u‖ < 2)
  rw [p1KernelScalar, deriv_p1Coord_e1, p1Coord_e1, p1KFun_zero, p1Reg,
    show (2 : ℂ) - w * (2⁻¹ * u) = (4 - w * u) / 2 by ring]
  field_simp

theorem kernel1_e2 {u w : ℂ} (hu0 : u ≠ 0) (hu : ‖u‖ < 1) (hw : ‖w‖ ≤ 1 / 8) :
    p1KernelScalar 1 tateE2 u w = p1Reg u w := by
  have h4 := four_sub_ne hw (by linarith : ‖u‖ < 2)
  have h4' : (4 : ℂ) - u * w ≠ 0 := by rwa [mul_comm]
  rw [p1KernelScalar, deriv_p1Coord_e2 hu0, p1Coord_e2, p1KFun_one, p1Reg,
    show (2 : ℂ) * u⁻¹ - 2⁻¹ * w = (4 - w * u) / (2 * u) by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hu0)]; field_simp; ring]
  field_simp
  ring

theorem kernel1_e1 {u w : ℂ} (hu0 : u ≠ 0) (huw : u - w ≠ 0) :
    (u - w)⁻¹ - u⁻¹ = 0 - p1KernelScalar 1 tateE1 u w := by
  rw [p1KernelScalar, deriv_p1Coord_e1, p1Coord_e1, p1KFun_one,
    show (2⁻¹ : ℂ) * u - 2⁻¹ * w = (u - w) / 2 by ring]
  field_simp
  ring

theorem kernel0_e2 {u w : ℂ} (hu0 : u ≠ 0) (huw : u - w ≠ 0) :
    (u - w)⁻¹ - u⁻¹ = 0 - p1KernelScalar 0 tateE2 u w := by
  rw [p1KernelScalar, deriv_p1Coord_e2 hu0, p1Coord_e2, p1KFun_zero,
    show (2 : ℂ) - w * (2 * u⁻¹) = 2 * (u - w) / u by field_simp]
  field_simp
  ring

theorem marked_facts {u w : ℂ} (hu : 1 / 4 < ‖u‖) (hw : w ∈ Metric.sphere (0 : ℂ) (1 / 8)) :
    u ≠ 0 ∧ u - w ≠ 0 := by
  have hw' := mem_sphere_zero_iff_norm.mp hw
  refine ⟨fun h => by rw [h, norm_zero] at hu; linarith, sub_ne_zero_of_norm_lt ?_⟩
  rw [hw']; linarith

/-! ### The fixed scalar kernel data -/

/-- **The fixed scalar kernel data of the P¹ base**, with the third-kind seed `(2πi)⁻¹ dz/z`. -/
def p1ScalarKernelData : FixedScalarKernelData tateBase tateP1Atlas tateE1 tateE2 where
  first_chart := tateP1_he₁
  second_chart := tateP1_he₂
  radius := 1 / 8
  radius_pos := by norm_num
  radius_lt_quarter := by norm_num
  regularOpen _ _ := p1Ball2
  closedDisk _ _ := Metric.closedBall_subset_ball (by norm_num)
  regularScalar := p1RegularScalar
  regular_joint := p1RegularScalar_joint
  regular_scalar_holomorphic i j w hw := p1RegularScalar_holo i j hw
  kernelScalar := p1KernelScalar
  kernel_joint := p1Kernel_joint
  kernel_scalar_holomorphic j i w hw :=
    coefficient_holomorphic (p1Kernel j (norm_le_of_sphere hw)) i
  kernel_covector j i i' z hz w hw :=
    coefficient_transform (p1Kernel j (norm_le_of_sphere hw)) i i' hz
  seedRegular _ _ := 0
  seedRegular_holomorphic _ := differentiableOn_const 0
  seed := p1Seed
  residue := p1Resid
  seed_first x hx _ := by
    have h := tateBase.exterior_norm_first x hx
    rw [add_zero]
    exact p1Seed_e1 (marked_facts h (w := 1 / 8) (by simp)).1
  seed_second x hx _ := by
    have h := tateBase.exterior_norm_second x hx
    rw [add_zero]
    exact p1Seed_e2 (marked_facts h (w := 1 / 8) (by simp)).1
  kernel_first_regular x hx hx1 w hw := kernel0_e1 hx1 (norm_le_of_sphere hw)
  kernel_second_regular x hx hx1 w hw := by
    have h := tateBase.exterior_norm_second x hx
    exact kernel1_e2 (marked_facts h hw).1 hx1 (norm_le_of_sphere hw)
  kernel_first_principal x hx _ w hw := by
    have h := tateBase.exterior_norm_first x hx
    obtain ⟨h0, h1⟩ := marked_facts h hw
    exact kernel1_e1 h0 h1
  kernel_second_principal x hx _ w hw := by
    have h := tateBase.exterior_norm_second x hx
    obtain ⟨h0, h1⟩ := marked_facts h hw
    exact kernel0_e2 h0 h1

/-! ### The normalized seed collection (`ι = Empty`) -/

/-- **The normalized fixed seeds of the P¹ base** (genus 0: only the third-kind seed and the
two Cauchy kernels; no A-cycles). -/
def pairZeroN₀ : NormalizedSeedCollection (ι := Empty) tateBase tateP1Atlas tateE1 tateE2 where
  data _ := p1ScalarKernelData
  oldSegments a := a.elim
  oldA a := a.elim
  oldA_closed a := a.elim
  seedAPeriods a := a.elim
  seedResidues j := by
    rcases j with e | u
    · exact e.elim
    · rw [if_pos rfl]; rfl
  kernelAPeriods a := a.elim

/-! ### The crossing arc: a radial segment in `chartN` -/

theorem extP1_N_target {c : ℂ} (h : 1 / 8 < ‖c‖ ∧ ‖c‖ < 8) :
    c ∈ (extP1.chart tateNref).target := by
  have hx : ((c : ℂ) : ProjLine) ∈ (tateBase.exterior : Set ProjLine) :=
    (coe_mem_tateExterior_iff c).mpr h
  have := chartN.map_subtype_source (s := tateBase.exterior) tateBase.exterior_nonempty
    (x := ⟨(c : ProjLine), hx⟩) (mem_chartN_source.mpr (OnePoint.coe_ne_infty c))
  simpa [chartN_coe] using this

theorem extP1_N_symm {c : ℂ} (h : 1 / 8 < ‖c‖ ∧ ‖c‖ < 8) :
    (((extP1.chart tateNref).symm c : tateBase.exterior) : ProjLine) = (c : ProjLine) :=
  chartN.subtypeRestr_symm_apply tateBase.exterior_nonempty (extP1_N_target h)

variable (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)

/-- The radial segment `t ↦ 2/r + t (r/2 - 2/r)` (real). -/
def radialSeg (t : ℝ) : ℂ := ((2 / r + t * (r / 2 - 2 / r) : ℝ) : ℂ)

theorem radialSeg_contDiff : ContDiff ℝ 1 (radialSeg r) := by
  unfold radialSeg
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_id.mul contDiff_const))

include hr hr1 in
theorem radialSeg_mem {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    1 / 8 < ‖radialSeg r t‖ ∧ ‖radialSeg r t‖ < 8 := by
  rw [uIcc_of_le zero_le_one] at ht
  obtain ⟨t0, t1⟩ := ht
  have hr0 : 0 < r := by linarith
  have h2r : 2 / r < 8 := by rw [div_lt_iff₀ hr0]; linarith
  have hr2 : r / 2 ≤ 2 / r := by
    rw [div_le_div_iff₀ (by norm_num) hr0]; nlinarith
  have hlo : r / 2 ≤ 2 / r + t * (r / 2 - 2 / r) := by nlinarith
  have hhi : 2 / r + t * (r / 2 - 2 / r) ≤ 2 / r := by nlinarith
  rw [radialSeg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  constructor <;> linarith

/-- The crossing chain: one segment in `chartN` from `z = 2/r` (`z₂ = r`) to `z = r/2`
(`z₁ = r`). -/
def p1CrossingChain : ChartChain extP1 0 where
  index _ := tateNref
  curve _ := radialSeg r
  smooth _ := radialSeg_contDiff r
  mem _ _ ht := extP1_N_target (radialSeg_mem r hr hr1 ht)
  join k := k.elim0

/-- **The crossing arc of the P¹ base.** -/
def p1CrossingArc : CrossingArc tateBase tateP1Atlas r hr hr1 where
  n := 0
  chain := p1CrossingChain r hr hr1
  start_eq := by
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by linarith)
    apply Subtype.ext
    change (((extP1.chart tateNref).symm (radialSeg r 0) : tateBase.exterior) : ProjLine) =
      tateBase.second.symm r
    rw [extP1_N_symm (radialSeg_mem r hr hr1 (by simp)), tateBase_second_symm_ne hr0]
    simp [radialSeg]
  finish_eq := by
    apply Subtype.ext
    change (((extP1.chart tateNref).symm (radialSeg r 1) : tateBase.exterior) : ProjLine) =
      tateBase.first.symm r
    rw [extP1_N_symm (radialSeg_mem r hr hr1 (by simp)), tateBase_first_symm]
    simp [radialSeg]

/-- **The fixed B-period data of the P¹ base** (no old B-cycles; the crossing arc is the radial
segment; the bilinear coupling is vacuous). -/
def pairZeroP₀ : FixedBPeriodData pairZeroN₀ r hr hr1 where
  oldSegments i := i.elim
  oldB i := i.elim
  oldB_closed i := i.elim
  crossing := p1CrossingArc r hr hr1
  bilinearCoupling i := i.elim

end ArithCoh.Jorgenson.Degeneration.PairZero
