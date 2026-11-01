module

public import RequestProject.Jorgenson.Degeneration.TowerTorusBaseFlat
public import RequestProject.Jorgenson.Degeneration.FayBaseTateKernels

/-!
# Normalized first- and third-kind kernels for a marked pair of the extended torus atlas

The analogue of `FayBaseTateKernels` for a marked pair `M : PairSpec b hb d` of the extended
torus atlas `torusAtlasR b hb d` (marked points `p₁ = 1/2 + ih`, `p₂ = 1 + ih`, A-line
`Im W = b/8`):

* `PoleOKQ M a`: `a` is never hit by an exterior point modulo `Λ`;
* `normFunQ κ a c = κ (twoPole a c - aConstQ a c)`, with vanishing `aChainQ`-period;
* `kernelFunQ M j w`: the normalized third-kind kernels with poles at `cⱼ` and `cⱼ + εw`
  (`c₀ = p₂`, `c₁ = p₁`);
* `scalarDataQ M seed …`: the complete `FixedScalarKernelData M.B (torusAtlasR b hb d) M.e₁ M.e₂`
  for any seed with the two local expansions.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex intervalIntegral
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FayBaseTate
open ArithCoh.Jorgenson.Degeneration.PairTower

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerTorusBase

variable {b : ℝ} {hb : 0 < b} {d : ℕ}
variable (M : PairSpec b hb d)

/-- `a` is never hit by an exterior point modulo the lattice. -/
def PoleOKQ (a : ℂ) : Prop := ∀ W, proj b hb W ∈ extQ M → W - a ∉ (lat b hb).lattice

theorem poleOK_firstQ {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) : PoleOKQ M (M.p₁ + eps b * u) :=
  fun _ hW => notMem_lat_firstQ M hW hu

theorem poleOK_secondQ {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) : PoleOKQ M (M.p₂ + eps b * u) :=
  fun _ hW => notMem_lat_secondQ M hW hu

theorem poleOK_p₁ : PoleOKQ M M.p₁ := by simpa using poleOK_firstQ M (u := 0) (by simp)
theorem poleOK_p₂ : PoleOKQ M M.p₂ := by simpa using poleOK_secondQ M (u := 0) (by simp)

theorem twoPole_differentiableOnQ {a c : ℂ} (ha : PoleOKQ M a) (hc : PoleOKQ M c) :
    DifferentiableOn ℂ (twoPole b hb a c) {W | proj b hb W ∈ extQ M} := by
  unfold twoPole
  apply DifferentiableOn.sub
  · exact (differentiableOn_zeta _).comp (by fun_prop) (fun W hW => ha W hW)
  · exact (differentiableOn_zeta _).comp (by fun_prop) (fun W hW => hc W hW)

theorem twoPole_periodicQ {a c : ℂ} (ha : PoleOKQ M a) (hc : PoleOKQ M c) :
    ∀ W l, proj b hb W ∈ extQ M → l ∈ (lat b hb).lattice →
      twoPole b hb a c (W + l) = twoPole b hb a c W := by
  intro W l hW hl
  obtain ⟨η, hη⟩ := zeta_add_lattice (lat b hb) ⟨l, hl⟩
  simp only at hη
  unfold twoPole Z
  rw [show W + l - a = (W - a) + l by ring, show W + l - c = (W - c) + l by ring,
    hη _ (ha W hW), hη _ (hc W hW)]
  ring

variable (b hb) in
/-- The A-period normalizing constant (A-line `Im W = b/8`). -/
def aConstQ (a c : ℂ) : ℂ :=
  ∫ x in (1 / 4 : ℝ)..(5 / 4), twoPole b hb a c (x + ((b / 8 : ℝ) : ℂ) * I)

variable (b hb) in
/-- A normalized flat function `κ (twoPole a c - aConstQ a c)`. -/
def normFunQ (κ a c : ℂ) (W : ℂ) : ℂ := κ * (twoPole b hb a c W - aConstQ b hb a c)

theorem normFunQ_differentiableOn {κ a c : ℂ} (ha : PoleOKQ M a) (hc : PoleOKQ M c) :
    DifferentiableOn ℂ (normFunQ b hb κ a c) {W | proj b hb W ∈ extQ M} :=
  ((twoPole_differentiableOnQ M ha hc).sub_const _).const_mul _

theorem normFunQ_periodic {κ a c : ℂ} (ha : PoleOKQ M a) (hc : PoleOKQ M c) :
    ∀ W l, proj b hb W ∈ extQ M → l ∈ (lat b hb).lattice →
      normFunQ b hb κ a c (W + l) = normFunQ b hb κ a c W := by
  intro W l hW hl
  unfold normFunQ
  rw [twoPole_periodicQ M ha hc W l hW hl]

/-- **Its A-period vanishes.** -/
theorem aChainQ_normFun {κ a c : ℂ} (ha : PoleOKQ M a) (hc : PoleOKQ M c) :
    (aChainQ M).integral (flatDifferentialR b hb d M.B.exterior_nonempty
      (normFunQ b hb κ a c) (normFunQ_differentiableOn M ha hc)
        (normFunQ_periodic M ha hc)) = 0 := by
  rw [aChainQ_integral]
  have hcont : ContinuousOn (fun x : ℝ => twoPole b hb a c (x + ((b / 8 : ℝ) : ℂ) * I))
      (uIcc (1 / 4) (5 / 4)) :=
    continuousOn_lineQ M (twoPole_differentiableOnQ M ha hc).continuousOn _ (by fun_prop) _
      (fun x _ => mem_extQ_aLine M (by simp))
  unfold normFunQ
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hcont.intervalIntegrable
    intervalIntegrable_const, intervalIntegral.integral_const]
  unfold aConstQ
  norm_num

/-! ### The kernel differentials -/

/-- The two kernel centres: `c 0 = p₂`, `c 1 = p₁`. -/
def kCenterQ : Fin 2 → ℂ := ![M.p₂, M.p₁]

theorem poleOK_kCenterQ (j : Fin 2) {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) :
    PoleOKQ M (kCenterQ M j + eps b * u) := by
  fin_cases j
  · exact poleOK_secondQ M hu
  · exact poleOK_firstQ M hu

theorem poleOK_kCenterQ₀ (j : Fin 2) : PoleOKQ M (kCenterQ M j) := by
  simpa using poleOK_kCenterQ M j (u := 0) (by simp)

theorem aConstQ_continuousOn (j : Fin 2) :
    ContinuousOn (fun w => aConstQ b hb (kCenterQ M j) (kCenterQ M j + eps b * w))
      (Metric.sphere 0 rad) := by
  apply continuousOn_param_integral (by norm_num)
  apply ContinuousOn.sub
  · refine (continuousOn_Z b hb).comp (by fun_prop) ?_
    intro p hp
    exact poleOK_kCenterQ₀ M j _ (mem_extQ_aLine M (by simp))
  · refine (continuousOn_Z b hb).comp (by fun_prop) ?_
    intro p hp
    exact poleOK_kCenterQ M j (by rw [norm_of_sphere hp.1]; norm_num) _
      (mem_extQ_aLine M (by simp))

/-- The normalized third-kind kernel function with poles at `cⱼ` (residue `+1`) and `cⱼ + εw`. -/
def kernelFunQ (j : Fin 2) (w : ℂ) : ℂ → ℂ :=
  normFunQ b hb 1 (kCenterQ M j) (kCenterQ M j + eps b * w)

def kernelScalarQ (j : Fin 2) (i : IdxR d) (z w : ℂ) : ℂ :=
  scaleR b d i * kernelFunQ M j w (flatR b d i z)

theorem kernel_holoQ (j : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    DifferentiableOn ℂ (kernelFunQ M j w) {W | proj b hb W ∈ extQ M} :=
  normFunQ_differentiableOn M (poleOK_kCenterQ₀ M j) (poleOK_kCenterQ M j hw)

theorem kernel_perQ (j : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    ∀ W l, proj b hb W ∈ extQ M → l ∈ (lat b hb).lattice →
      kernelFunQ M j w (W + l) = kernelFunQ M j w W :=
  normFunQ_periodic M (poleOK_kCenterQ₀ M j) (poleOK_kCenterQ M j hw)

/-- The kernel at a fixed pole as an actual differential. -/
def kernelDiffQ (j : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) : Differential (extAtlasQ M) ℂ :=
  flatDifferentialR b hb d M.B.exterior_nonempty (kernelFunQ M j w)
    (kernel_holoQ M j hw) (kernel_perQ M j hw)

theorem kernel_jointQ (j : Fin 2) (i : IdxR d) :
    ContinuousOn (Function.uncurry (kernelScalarQ M j i))
      (((extAtlasQ M).chart i).target ×ˢ Metric.sphere 0 rad) := by
  have hmem : ∀ p ∈ ((extAtlasQ M).chart i).target ×ˢ Metric.sphere (0 : ℂ) rad,
      proj b hb (flatR b d i p.1) ∈ extQ M := fun p hp =>
    (openAtlasR_target b hb d _ hp.1).2
  unfold kernelScalarQ kernelFunQ normFunQ twoPole
  simp only [Function.uncurry_def]
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.sub
  · apply ContinuousOn.sub
    · refine (continuousOn_Z b hb).comp (by unfold flatR; fun_prop) ?_
      intro p hp
      exact poleOK_kCenterQ₀ M j _ (hmem p hp)
    · refine (continuousOn_Z b hb).comp (by unfold flatR; fun_prop) ?_
      intro p hp
      exact poleOK_kCenterQ M j (le_quarter_of_sphere hp.2) _ (hmem p hp)
  · exact (aConstQ_continuousOn M j).comp continuous_snd.continuousOn (fun p hp => hp.2)

/-! ### Regular parts in the marked charts -/

/-- The regular part `ε(ζ₀(εz) - ζ₀(εz - εw) - A)` of the kernel at its own marked point. -/
def ownRegularQ (j : Fin 2) (z w : ℂ) : ℂ :=
  eps b * (ZE b hb (eps b * z) - ZE b hb (eps b * z - eps b * w) -
    aConstQ b hb (kCenterQ M j) (kCenterQ M j + eps b * w))

theorem ownRegularQ_joint (j : Fin 2) :
    ContinuousOn (Function.uncurry (ownRegularQ M j))
      ((ball2 : Set ℂ) ×ˢ Metric.sphere 0 rad) := by
  unfold ownRegularQ
  simp only [Function.uncurry_def]
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.sub
  · apply ContinuousOn.sub
    · refine (continuousOn_ZE b hb).comp (by fun_prop) ?_
      intro p hp
      exact notMem_diff_of_small b hb (small_z b hb (by simpa using hp.1))
    · refine (continuousOn_ZE b hb).comp (by fun_prop) ?_
      intro p hp
      exact notMem_diff_of_small b hb (small_zw b hb (by simpa using hp.1) (norm_of_sphere hp.2))
  · exact (aConstQ_continuousOn M j).comp continuous_snd.continuousOn (fun p hp => hp.2)

theorem ownRegularQ_holo (j : Fin 2) {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) rad) :
    DifferentiableOn ℂ (fun z => ownRegularQ M j z w) (ball2 : Set ℂ) := by
  unfold ownRegularQ
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.sub_const
  apply DifferentiableOn.sub
  · refine (differentiableOn_zetaExcept _ 0).comp (by fun_prop) ?_
    intro z hz
    exact notMem_diff_of_small b hb (small_z b hb (by simpa using hz))
  · refine (differentiableOn_zetaExcept _ 0).comp (by fun_prop) ?_
    intro z hz
    exact notMem_diff_of_small b hb (small_zw b hb (by simpa using hz) (norm_of_sphere hw))

/-- `p₁ - p₂ + small` and `p₂ - p₁ + small` avoid the lattice. -/
theorem cross_notMemQ {i j : Fin 2} (hij : i ≠ j) {v : ℂ} (hv : ‖v‖ < 1 / 4) :
    kCenterQ M i - kCenterQ M j + v ∉ (lat b hb).lattice := by
  have hre := (Complex.abs_re_le_norm v).trans_lt hv
  rw [abs_lt] at hre
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · apply notMem_lat_of_re b hb 0 <;> simp [kCenterQ] <;> linarith
  · apply notMem_lat_of_re b hb (-1) <;> simp [kCenterQ] <;> linarith
  · exact absurd rfl hij

/-- The kernel `j` read in the marked chart of the other centre (`c_{1-j}`). -/
def otherRegularQ (j : Fin 2) (z w : ℂ) : ℂ :=
  eps b * (1 * (twoPole b hb (kCenterQ M j) (kCenterQ M j + eps b * w)
    (kCenterQ M (1 - j) + eps b * z) - aConstQ b hb (kCenterQ M j) (kCenterQ M j + eps b * w)))

theorem otherRegularQ_args (j : Fin 2) (z w : ℂ) :
    (kCenterQ M (1 - j) + eps b * z - kCenterQ M j =
        kCenterQ M (1 - j) - kCenterQ M j + eps b * z) ∧
      (kCenterQ M (1 - j) + eps b * z - (kCenterQ M j + eps b * w) =
        kCenterQ M (1 - j) - kCenterQ M j + (eps b * z - eps b * w)) := by
  constructor <;> ring

theorem otherRegularQ_joint (j : Fin 2) :
    ContinuousOn (Function.uncurry (otherRegularQ M j))
      ((ball2 : Set ℂ) ×ˢ Metric.sphere 0 rad) := by
  unfold otherRegularQ twoPole
  simp only [Function.uncurry_def]
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.sub
  · apply ContinuousOn.sub
    · refine (continuousOn_Z b hb).comp (by fun_prop) ?_
      intro p hp
      beta_reduce
      rw [(otherRegularQ_args M j p.1 p.2).1]
      exact cross_notMemQ M (one_sub_ne j) (small_eps_z b hb (by simpa using hp.1))
    · refine (continuousOn_Z b hb).comp (by fun_prop) ?_
      intro p hp
      beta_reduce
      rw [(otherRegularQ_args M j p.1 p.2).2]
      exact cross_notMemQ M (one_sub_ne j)
        (small_eps_zw b hb (by simpa using hp.1) (norm_of_sphere hp.2))
  · exact (aConstQ_continuousOn M j).comp continuous_snd.continuousOn (fun p hp => hp.2)

theorem otherRegularQ_holo (j : Fin 2) {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) rad) :
    DifferentiableOn ℂ (fun z => otherRegularQ M j z w) (ball2 : Set ℂ) := by
  unfold otherRegularQ twoPole
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.sub_const
  apply DifferentiableOn.sub
  · refine (differentiableOn_zeta _).comp (by fun_prop) ?_
    intro z hz
    beta_reduce
    rw [(otherRegularQ_args M j z w).1]
    exact cross_notMemQ M (one_sub_ne j) (small_eps_z b hb (by simpa using hz))
  · refine (differentiableOn_zeta _).comp (by fun_prop) ?_
    intro z hz
    beta_reduce
    rw [(otherRegularQ_args M j z w).2]
    exact cross_notMemQ M (one_sub_ne j)
      (small_eps_zw b hb (by simpa using hz) (norm_of_sphere hw))

/-- The regular-part matrix (indices as in `FixedScalarKernelData`). -/
def regularScalarQ : Fin 2 → Fin 2 → ℂ → ℂ → ℂ :=
  ![![otherRegularQ M 0, ownRegularQ M 1], ![ownRegularQ M 0, otherRegularQ M 1]]

theorem marked_neQ {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) rad) {z : ℂ}
    (hz : 1 / 4 < ‖z‖) : z ≠ 0 ∧ z - w ≠ 0 := by
  have hw' := norm_of_sphere hw
  refine ⟨fun h => by rw [h, norm_zero] at hz; linarith, fun h => ?_⟩
  rw [sub_eq_zero] at h
  rw [h, hw'] at hz
  linarith

theorem coeff_first_flat (f : ℂ → ℂ) (z : ℂ) :
    scaleR b d M.e₁ * f (flatR b d M.e₁ z) = eps b * f (M.p₁ + eps b * z) := by
  rw [M.scale₁, M.flat₁]

theorem coeff_second_flat (f : ℂ → ℂ) (z : ℂ) :
    scaleR b d M.e₂ * f (flatR b d M.e₂ z) = eps b * f (M.p₂ + eps b * z) := by
  rw [M.scale₂, M.flat₂]

/-- **The fixed scalar kernel data of a marked pair**, for any seed with the two local
expansions. All kernel and regular-part fields are proved. -/
def scalarDataQ (seed : Differential (extAtlasQ M) ℂ) (residue : ℂ)
    (seedRegular : Fin 2 → ℂ → ℂ)
    (hsr : ∀ i, DifferentiableOn ℂ (seedRegular i) (Metric.closedBall 0 1))
    (hfirst : ∀ x : M.B.exterior, (x : FlatTorus) ∈ M.B.first.source →
      ‖M.B.first x‖ < 1 →
        coefficient seed M.e₁ (M.B.first x) = residue / M.B.first x + seedRegular 0 (M.B.first x))
    (hsecond : ∀ x : M.B.exterior, (x : FlatTorus) ∈ M.B.second.source →
      ‖M.B.second x‖ < 1 →
        coefficient seed M.e₂ (M.B.second x) =
          -residue / M.B.second x + seedRegular 1 (M.B.second x)) :
    FixedScalarKernelData M.B (torusAtlasR b hb d) M.e₁ M.e₂ where
  first_chart := M.first_eq.symm
  second_chart := M.second_eq.symm
  radius := rad
  radius_pos := by norm_num [rad]
  radius_lt_quarter := by norm_num [rad]
  regularOpen _ _ := ball2
  closedDisk _ _ := Metric.closedBall_subset_ball (by norm_num)
  regularScalar := regularScalarQ M
  regular_joint i j := by
    fin_cases i <;> fin_cases j
    · exact otherRegularQ_joint M 0
    · exact ownRegularQ_joint M 1
    · exact ownRegularQ_joint M 0
    · exact otherRegularQ_joint M 1
  regular_scalar_holomorphic i j w hw := by
    fin_cases i <;> fin_cases j
    · exact otherRegularQ_holo M 0 hw
    · exact ownRegularQ_holo M 1 hw
    · exact ownRegularQ_holo M 0 hw
    · exact otherRegularQ_holo M 1 hw
  kernelScalar := kernelScalarQ M
  kernel_joint := kernel_jointQ M
  kernel_scalar_holomorphic j i w hw :=
    coefficient_holomorphic (kernelDiffQ M j (le_quarter_of_sphere hw)) i
  kernel_covector j i i' z hz w hw :=
    coefficient_transform (kernelDiffQ M j (le_quarter_of_sphere hw)) i i' hz
  seedRegular := seedRegular
  seedRegular_holomorphic := hsr
  seed := seed
  residue := residue
  seed_first := hfirst
  seed_second := hsecond
  kernel_first_regular x hx hx1 w hw := by
    change scaleR b d M.e₁ * kernelFunQ M 0 w (flatR b d M.e₁ (M.B.first x)) =
      otherRegularQ M 0 (M.B.first x) w
    rw [coeff_first_flat]
    rfl
  kernel_second_regular x hx hx1 w hw := by
    change scaleR b d M.e₂ * kernelFunQ M 1 w (flatR b d M.e₂ (M.B.second x)) =
      otherRegularQ M 1 (M.B.second x) w
    rw [coeff_second_flat]
    rfl
  kernel_first_principal x hx hx1 w hw := by
    obtain ⟨hz, hzw⟩ := marked_neQ hw (M.B.exterior_norm_first x hx)
    change _ = ownRegularQ M 1 (M.B.first x) w -
      scaleR b d M.e₁ * kernelFunQ M 1 w (flatR b d M.e₁ (M.B.first x))
    rw [coeff_first_flat]
    exact own_principal b hb (c := M.p₁) hz hzw
  kernel_second_principal x hx hx1 w hw := by
    obtain ⟨hz, hzw⟩ := marked_neQ hw (M.B.exterior_norm_second x hx)
    change _ = ownRegularQ M 0 (M.B.second x) w -
      scaleR b d M.e₂ * kernelFunQ M 0 w (flatR b d M.e₂ (M.B.second x))
    rw [coeff_second_flat]
    exact own_principal b hb (c := M.p₂) hz hzw

end ArithCoh.Jorgenson.Degeneration.TowerTorusBase
