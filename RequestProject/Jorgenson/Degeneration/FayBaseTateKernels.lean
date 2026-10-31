module

public import RequestProject.Jorgenson.Degeneration.FayBaseTateChains
public import RequestProject.Jorgenson.Degeneration.FayNormalizedSeedCollection

/-!
# Normalized first- and third-kind kernels on the marked flat torus

With `Z = ζ_Λ` (Weierstrass ζ of `Λ = ℤ + ibℤ`, `FayBaseTateZeta`):

* `twoPole a c W = Z(W - a) - Z(W - c)`: Λ-periodic, holomorphic off `(a + Λ) ∪ (c + Λ)`;
* `aConst a c`: its A-period (the bottom-edge integral);
* `kernelFun j w = twoPole cⱼ (cⱼ + εw) - aConst …` with `c₀ = p₂`, `c₁ = p₁`: the normalized
  third-kind kernels with simple poles at the marked point and at the pole-circle point `εw`;
* `thirdKindFun`: `(2πi)⁻¹ (twoPole p₁ p₂ - aConst p₁ p₂)`, the normalized third-kind seed;
* `scalarData seed …`: the complete `FixedScalarKernelData` (all fields proved), for any seed
  satisfying the two local expansions; `firstKindData`, `thirdKindData`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex intervalIntegral
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Fay

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.FayBaseTate

variable (b : ℝ) (hb : 0 < b)

/-! ### Lattice avoidance -/

theorem notMem_lat_of_re {v : ℂ} (k : ℤ) (h1 : (k : ℝ) < v.re) (h2 : v.re < k + 1) :
    v ∉ (lat b hb).lattice := by
  intro hv
  obtain ⟨m, n, hm, -⟩ := lat_re_im b hb hv
  rw [hm] at h1 h2
  have a1 : k < m := by exact_mod_cast h1
  have a2 : m < k + 1 := by exact_mod_cast h2
  omega

theorem notMem_diff_of_small {v : ℂ} (h : ‖v‖ < min 1 b) : v ∉ ((lat b hb).lattice \ {0} : Set ℂ) := by
  rintro ⟨hv, h0⟩
  exact absurd (norm_ge_of_mem_lat b hb hv h0) (not_le.mpr h)

/-- `a` is never hit by an exterior point modulo the lattice. -/
def PoleOK (a : ℂ) : Prop := ∀ W, proj b hb W ∈ ext b hb → W - a ∉ (lat b hb).lattice

theorem poleOK_first {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) : PoleOK b hb (pt₁ b + eps b * u) :=
  fun _ hW => notMem_lat_first b hb hW hu

theorem poleOK_second {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) : PoleOK b hb (pt₂ b + eps b * u) :=
  fun _ hW => notMem_lat_second b hb hW hu

/-! ### The two-pole function -/

abbrev Z : ℂ → ℂ := zeta (lat b hb)
abbrev ZE : ℂ → ℂ := zetaExcept (lat b hb) 0

def twoPole (a c W : ℂ) : ℂ := Z b hb (W - a) - Z b hb (W - c)

theorem continuousOn_Z : ContinuousOn (Z b hb) (lat b hb).latticeᶜ :=
  (differentiableOn_zeta _).continuousOn

theorem twoPole_differentiableOn {a c : ℂ} (ha : PoleOK b hb a) (hc : PoleOK b hb c) :
    DifferentiableOn ℂ (twoPole b hb a c) {W | proj b hb W ∈ ext b hb} := by
  unfold twoPole
  apply DifferentiableOn.sub
  · exact (differentiableOn_zeta _).comp (by fun_prop) (fun W hW => ha W hW)
  · exact (differentiableOn_zeta _).comp (by fun_prop) (fun W hW => hc W hW)

theorem twoPole_periodic {a c : ℂ} (ha : PoleOK b hb a) (hc : PoleOK b hb c) :
    ∀ W l, proj b hb W ∈ ext b hb → l ∈ (lat b hb).lattice →
      twoPole b hb a c (W + l) = twoPole b hb a c W := by
  intro W l hW hl
  obtain ⟨η, hη⟩ := zeta_add_lattice (lat b hb) ⟨l, hl⟩
  simp only at hη
  unfold twoPole Z
  rw [show W + l - a = (W - a) + l by ring, show W + l - c = (W - c) + l by ring,
    hη _ (ha W hW), hη _ (hc W hW)]
  ring

/-- The A-period normalizing constant. -/
def aConst (a c : ℂ) : ℂ := ∫ x in (1 / 4 : ℝ)..(5 / 4), twoPole b hb a c (x + ((b / 4 : ℝ) : ℂ) * I)

/-- A normalized flat function `κ (twoPole a c - aConst a c)`. -/
def normFun (κ a c : ℂ) (W : ℂ) : ℂ := κ * (twoPole b hb a c W - aConst b hb a c)

theorem normFun_differentiableOn {κ a c : ℂ} (ha : PoleOK b hb a) (hc : PoleOK b hb c) :
    DifferentiableOn ℂ (normFun b hb κ a c) {W | proj b hb W ∈ ext b hb} :=
  ((twoPole_differentiableOn b hb ha hc).sub_const _).const_mul _

theorem normFun_periodic {κ a c : ℂ} (ha : PoleOK b hb a) (hc : PoleOK b hb c) :
    ∀ W l, proj b hb W ∈ ext b hb → l ∈ (lat b hb).lattice →
      normFun b hb κ a c (W + l) = normFun b hb κ a c W := by
  intro W l hW hl
  unfold normFun
  rw [twoPole_periodic b hb ha hc W l hW hl]

/-- **Its A-period vanishes.** -/
theorem aChain_normFun {κ a c : ℂ} (ha : PoleOK b hb a) (hc : PoleOK b hb c) :
    (aChain b hb).integral (flatDifferential b hb (torusBase b hb).exterior_nonempty
      (normFun b hb κ a c) (normFun_differentiableOn b hb ha hc)
        (normFun_periodic b hb ha hc)) = 0 := by
  rw [aChain_integral]
  have hcont : ContinuousOn (fun x : ℝ => twoPole b hb a c (x + ((b / 4 : ℝ) : ℂ) * I))
      (uIcc (1 / 4) (5 / 4)) :=
    continuousOn_line b hb (twoPole_differentiableOn b hb ha hc).continuousOn _ (by fun_prop) _
      (fun x _ => mem_ext_aLine b hb (by simp))
  unfold normFun
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hcont.intervalIntegrable
    intervalIntegrable_const, intervalIntegral.integral_const]
  unfold aConst
  norm_num

/-! ### Continuity of the normalizing constant along the pole circle -/

theorem continuousOn_param_integral {S : Set ℂ} {F : ℂ → ℝ → ℂ} {α β : ℝ} (hαβ : α ≤ β)
    (hF : ContinuousOn (Function.uncurry F) (S ×ˢ Icc α β)) :
    ContinuousOn (fun w => ∫ x in α..β, F w x) S := by
  rw [continuousOn_iff_continuous_restrict]
  let G : S → ℝ → ℂ := fun w x => F w (projIcc α β hαβ x)
  have hG : Continuous (Function.uncurry G) := by
    have : Continuous (fun p : S × ℝ => ((p.1 : ℂ), (projIcc α β hαβ p.2 : ℝ))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
    refine hF.comp_continuous this ?_
    intro p
    exact ⟨p.1.2, (projIcc α β hαβ p.2).2⟩
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hG α β
  refine h.congr ?_
  intro w
  apply integral_congr
  intro x hx
  rw [uIcc_of_le hαβ] at hx
  simp only [G, projIcc_of_mem hαβ hx]

/-- The pole-circle radius. -/
def rad : ℝ := 1 / 8

theorem norm_of_sphere {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) rad) : ‖w‖ = 1 / 8 := by
  simpa [rad] using hw

/-- The two kernel centres: `c 0 = p₂`, `c 1 = p₁`. -/
def kCenter : Fin 2 → ℂ := ![pt₂ b, pt₁ b]

theorem poleOK_kCenter (j : Fin 2) {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) :
    PoleOK b hb (kCenter b j + eps b * u) := by
  fin_cases j
  · exact poleOK_second b hb hu
  · exact poleOK_first b hb hu

theorem poleOK_kCenter₀ (j : Fin 2) : PoleOK b hb (kCenter b j) := by
  simpa using poleOK_kCenter b hb j (u := 0) (by simp)

theorem aConst_continuousOn (j : Fin 2) :
    ContinuousOn (fun w => aConst b hb (kCenter b j) (kCenter b j + eps b * w))
      (Metric.sphere 0 rad) := by
  apply continuousOn_param_integral (by norm_num)
  apply ContinuousOn.sub
  · refine (continuousOn_Z b hb).comp (by fun_prop) ?_
    intro p hp
    exact poleOK_kCenter₀ b hb j _ (mem_ext_aLine b hb (by simp))
  · refine (continuousOn_Z b hb).comp (by fun_prop) ?_
    intro p hp
    exact poleOK_kCenter b hb j (by rw [norm_of_sphere hp.1]; norm_num) _
      (mem_ext_aLine b hb (by simp))

/-! ### The kernel differentials -/

/-- The normalized third-kind kernel function with poles at `cⱼ` (residue `+1`) and `cⱼ + εw`. -/
def kernelFun (j : Fin 2) (w : ℂ) : ℂ → ℂ :=
  normFun b hb 1 (kCenter b j) (kCenter b j + eps b * w)

def kernelScalar (j : Fin 2) (i : Idx) (z w : ℂ) : ℂ := flatCoeff b (kernelFun b hb j w) i z

theorem kernel_holo (j : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    DifferentiableOn ℂ (kernelFun b hb j w) {W | proj b hb W ∈ ext b hb} :=
  normFun_differentiableOn b hb (poleOK_kCenter₀ b hb j) (poleOK_kCenter b hb j hw)

theorem kernel_per (j : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) :
    ∀ W l, proj b hb W ∈ ext b hb → l ∈ (lat b hb).lattice →
      kernelFun b hb j w (W + l) = kernelFun b hb j w W :=
  normFun_periodic b hb (poleOK_kCenter₀ b hb j) (poleOK_kCenter b hb j hw)

/-- The kernel at a fixed pole as an actual differential. -/
def kernelDiff (j : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) : Differential (extAtlas b hb) ℂ :=
  flatDifferential b hb (torusBase b hb).exterior_nonempty (kernelFun b hb j w)
    (kernel_holo b hb j hw) (kernel_per b hb j hw)

theorem le_quarter_of_sphere {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) rad) : ‖w‖ ≤ 1 / 4 := by
  rw [norm_of_sphere hw]; norm_num

theorem kernel_joint (j : Fin 2) (i : Idx) :
    ContinuousOn (Function.uncurry (kernelScalar b hb j i))
      (((extAtlas b hb).chart i).target ×ˢ Metric.sphere 0 rad) := by
  have hmem : ∀ p ∈ ((extAtlas b hb).chart i).target ×ˢ Metric.sphere (0 : ℂ) rad,
      proj b hb (flat b i p.1) ∈ ext b hb := fun p hp => (openAtlas_target b hb _ hp.1).2
  unfold kernelScalar flatCoeff kernelFun normFun twoPole
  simp only [Function.uncurry_def]
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.sub
  · apply ContinuousOn.sub
    · refine (continuousOn_Z b hb).comp (by unfold flat; fun_prop) ?_
      intro p hp
      exact poleOK_kCenter₀ b hb j _ (hmem p hp)
    · refine (continuousOn_Z b hb).comp (by unfold flat; fun_prop) ?_
      intro p hp
      exact poleOK_kCenter b hb j (le_quarter_of_sphere hp.2) _ (hmem p hp)
  · exact (aConst_continuousOn b hb j).comp continuous_snd.continuousOn (fun p hp => hp.2)

/-! ### Regular parts in the marked charts -/

include hb in
theorem norm_eps_mul {z : ℂ} : ‖(eps b : ℂ) * z‖ = eps b * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (eps_pos b hb)]

include hb in
theorem small_z {z : ℂ} (hz : ‖z‖ < 2) : ‖(eps b : ℂ) * z‖ < min 1 b := by
  rw [norm_eps_mul b hb]
  have := sixteen_eps_le_min b
  have := eps_pos b hb
  nlinarith

include hb in
theorem small_zw {z w : ℂ} (hz : ‖z‖ < 2) (hw : ‖w‖ = 1 / 8) :
    ‖(eps b : ℂ) * z - (eps b : ℂ) * w‖ < min 1 b := by
  rw [← mul_sub, norm_eps_mul b hb]
  have := sixteen_eps_le_min b
  have := eps_pos b hb
  have : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
  nlinarith

abbrev ball2 : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩

theorem continuousOn_ZE : ContinuousOn (ZE b hb) ((lat b hb).lattice \ {0})ᶜ :=
  (differentiableOn_zetaExcept _ 0).continuousOn

/-- The regular part `ε(ζ₀(εz) - ζ₀(εz - εw) - A)` of the kernel at its own marked point. -/
def ownRegular (j : Fin 2) (z w : ℂ) : ℂ :=
  eps b * (ZE b hb (eps b * z) - ZE b hb (eps b * z - eps b * w) -
    aConst b hb (kCenter b j) (kCenter b j + eps b * w))

theorem ownRegular_joint (j : Fin 2) :
    ContinuousOn (Function.uncurry (ownRegular b hb j))
      ((ball2 : Set ℂ) ×ˢ Metric.sphere 0 rad) := by
  unfold ownRegular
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
  · exact (aConst_continuousOn b hb j).comp continuous_snd.continuousOn (fun p hp => hp.2)

theorem ownRegular_holo (j : Fin 2) {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) rad) :
    DifferentiableOn ℂ (fun z => ownRegular b hb j z w) (ball2 : Set ℂ) := by
  unfold ownRegular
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
theorem cross_notMem {i j : Fin 2} (hij : i ≠ j) {v : ℂ} (hv : ‖v‖ < 1 / 4) :
    kCenter b i - kCenter b j + v ∉ (lat b hb).lattice := by
  have hre := (Complex.abs_re_le_norm v).trans_lt hv
  rw [abs_lt] at hre
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · apply notMem_lat_of_re b hb 0 <;> simp [kCenter] <;> linarith
  · apply notMem_lat_of_re b hb (-1) <;> simp [kCenter] <;> linarith
  · exact absurd rfl hij

/-- The kernel `j` read in the marked chart of the other centre (`c_{1-j}`), where it is
regular: `ε (Z(c' + εz - c) - Z(c' + εz - c - εw) - A)`. -/
def otherRegular (j : Fin 2) (z w : ℂ) : ℂ :=
  eps b * (1 * (twoPole b hb (kCenter b j) (kCenter b j + eps b * w)
    (kCenter b (1 - j) + eps b * z) - aConst b hb (kCenter b j) (kCenter b j + eps b * w)))

include hb in
theorem small_eps_z {z : ℂ} (hz : ‖z‖ < 2) : ‖(eps b : ℂ) * z‖ < 1 / 4 := by
  rw [norm_eps_mul b hb]
  have := eps_le_one b
  have := eps_pos b hb
  nlinarith [norm_nonneg z]

include hb in
theorem small_eps_zw {z w : ℂ} (hz : ‖z‖ < 2) (hw : ‖w‖ = 1 / 8) :
    ‖(eps b : ℂ) * z - (eps b : ℂ) * w‖ < 1 / 4 := by
  have h := small_zw b hb hz hw
  have := min_le_left 1 b
  have : (1 : ℝ) ≤ 1 := le_rfl
  have h16 := sixteen_eps_le_min b
  rw [← mul_sub, norm_eps_mul b hb] at h ⊢
  have := eps_pos b hb
  have : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
  nlinarith

theorem otherRegular_args (j : Fin 2) (z w : ℂ) :
    (kCenter b (1 - j) + eps b * z - kCenter b j =
        kCenter b (1 - j) - kCenter b j + eps b * z) ∧
      (kCenter b (1 - j) + eps b * z - (kCenter b j + eps b * w) =
        kCenter b (1 - j) - kCenter b j + (eps b * z - eps b * w)) := by
  constructor <;> ring

theorem one_sub_ne (j : Fin 2) : 1 - j ≠ j := by fin_cases j <;> decide

theorem otherRegular_joint (j : Fin 2) :
    ContinuousOn (Function.uncurry (otherRegular b hb j))
      ((ball2 : Set ℂ) ×ˢ Metric.sphere 0 rad) := by
  unfold otherRegular twoPole
  simp only [Function.uncurry_def]
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.sub
  · apply ContinuousOn.sub
    · refine (continuousOn_Z b hb).comp (by fun_prop) ?_
      intro p hp
      beta_reduce
      rw [(otherRegular_args b j p.1 p.2).1]
      exact cross_notMem b hb (one_sub_ne j) (small_eps_z b hb (by simpa using hp.1))
    · refine (continuousOn_Z b hb).comp (by fun_prop) ?_
      intro p hp
      beta_reduce
      rw [(otherRegular_args b j p.1 p.2).2]
      exact cross_notMem b hb (one_sub_ne j)
        (small_eps_zw b hb (by simpa using hp.1) (norm_of_sphere hp.2))
  · exact (aConst_continuousOn b hb j).comp continuous_snd.continuousOn (fun p hp => hp.2)

theorem otherRegular_holo (j : Fin 2) {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) rad) :
    DifferentiableOn ℂ (fun z => otherRegular b hb j z w) (ball2 : Set ℂ) := by
  unfold otherRegular twoPole
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.sub_const
  apply DifferentiableOn.sub
  · refine (differentiableOn_zeta _).comp (by fun_prop) ?_
    intro z hz
    beta_reduce
    rw [(otherRegular_args b j z w).1]
    exact cross_notMem b hb (one_sub_ne j) (small_eps_z b hb (by simpa using hz))
  · refine (differentiableOn_zeta _).comp (by fun_prop) ?_
    intro z hz
    beta_reduce
    rw [(otherRegular_args b j z w).2]
    exact cross_notMem b hb (one_sub_ne j)
      (small_eps_zw b hb (by simpa using hz) (norm_of_sphere hw))

/-- The regular-part matrix: `(i, i)` is the kernel `i` in chart `i`'s own regular situation …
indices follow `FixedScalarKernelData`: `regularScalar 0 0 = kernel 0 in chart e₁`,
`regularScalar 1 1 = kernel 1 in chart e₂`, `regularScalar 0 1`, `1 0` the principal-part
remainders. -/
def regularScalar : Fin 2 → Fin 2 → ℂ → ℂ → ℂ :=
  ![![otherRegular b hb 0, ownRegular b hb 1], ![ownRegular b hb 0, otherRegular b hb 1]]

theorem flat_first (z : ℂ) : flat b markedFirst z = pt₁ b + eps b * z := rfl
theorem flat_second (z : ℂ) : flat b markedSecond z = pt₂ b + eps b * z := rfl

theorem kCenter_zero : kCenter b 0 = pt₂ b := rfl
theorem kCenter_one : kCenter b 1 = pt₁ b := rfl

theorem marked_ne {x : ext b hb} {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) rad) {z : ℂ}
    (hz : 1 / 4 < ‖z‖) : z ≠ 0 ∧ z - w ≠ 0 := by
  have hw' := norm_of_sphere hw
  refine ⟨fun h => by rw [h, norm_zero] at hz; linarith, fun h => ?_⟩
  rw [sub_eq_zero] at h
  rw [h, hw'] at hz
  linarith

/-- The principal-part identity at the kernel's own marked point. -/
theorem own_principal {c : ℂ} {A : ℂ} {z w : ℂ} (hz : z ≠ 0) (hzw : z - w ≠ 0) :
    (z - w)⁻¹ - z⁻¹ =
      eps b * (ZE b hb (eps b * z) - ZE b hb (eps b * z - eps b * w) - A) -
        eps b * (1 * (Z b hb (c + eps b * z - c) - Z b hb (c + eps b * z - (c + eps b * w)) - A)) := by
  have he := eps_ne_zero b hb
  rw [show c + eps b * z - c = eps b * z by ring,
    show c + eps b * z - (c + eps b * w) = eps b * z - eps b * w by ring,
    Z, zeta_eq_inv_add, zeta_eq_inv_add]
  have h1 : (eps b : ℂ) * z ≠ 0 := mul_ne_zero he hz
  have h2 : (eps b : ℂ) * z - eps b * w ≠ 0 := by rw [← mul_sub]; exact mul_ne_zero he hzw
  field_simp
  ring

/-- **The fixed scalar kernel data of the marked flat torus**, for any seed with the two local
expansions. All kernel and regular-part fields are proved. -/
def scalarData (seed : Differential (extAtlas b hb) ℂ) (residue : ℂ) (seedRegular : Fin 2 → ℂ → ℂ)
    (hsr : ∀ i, DifferentiableOn ℂ (seedRegular i) (Metric.closedBall 0 1))
    (hfirst : ∀ x : (torusBase b hb).exterior, (x : FlatTorus) ∈ (torusBase b hb).first.source →
      ‖(torusBase b hb).first x‖ < 1 →
        coefficient seed markedFirst ((torusBase b hb).first x) =
          residue / (torusBase b hb).first x + seedRegular 0 ((torusBase b hb).first x))
    (hsecond : ∀ x : (torusBase b hb).exterior, (x : FlatTorus) ∈ (torusBase b hb).second.source →
      ‖(torusBase b hb).second x‖ < 1 →
        coefficient seed markedSecond ((torusBase b hb).second x) =
          -residue / (torusBase b hb).second x + seedRegular 1 ((torusBase b hb).second x)) :
    FixedScalarKernelData (torusBase b hb) (torusBaseAtlas b hb) markedFirst markedSecond where
  first_chart := rfl
  second_chart := rfl
  radius := rad
  radius_pos := by norm_num [rad]
  radius_lt_quarter := by norm_num [rad]
  regularOpen _ _ := ball2
  closedDisk _ _ := Metric.closedBall_subset_ball (by norm_num)
  regularScalar := regularScalar b hb
  regular_joint i j := by
    fin_cases i <;> fin_cases j
    · exact otherRegular_joint b hb 0
    · exact ownRegular_joint b hb 1
    · exact ownRegular_joint b hb 0
    · exact otherRegular_joint b hb 1
  regular_scalar_holomorphic i j w hw := by
    fin_cases i <;> fin_cases j
    · exact otherRegular_holo b hb 0 hw
    · exact ownRegular_holo b hb 1 hw
    · exact ownRegular_holo b hb 0 hw
    · exact otherRegular_holo b hb 1 hw
  kernelScalar := kernelScalar b hb
  kernel_joint := kernel_joint b hb
  kernel_scalar_holomorphic j i w hw :=
    coefficient_holomorphic (kernelDiff b hb j (le_quarter_of_sphere hw)) i
  kernel_covector j i i' z hz w hw :=
    coefficient_transform (kernelDiff b hb j (le_quarter_of_sphere hw)) i i' hz
  seedRegular := seedRegular
  seedRegular_holomorphic := hsr
  seed := seed
  residue := residue
  seed_first := hfirst
  seed_second := hsecond
  kernel_first_regular x hx hx1 w hw := rfl
  kernel_second_regular x hx hx1 w hw := rfl
  kernel_first_principal x hx hx1 w hw := by
    obtain ⟨hz, hzw⟩ := marked_ne b hb (x := x) hw ((torusBase b hb).exterior_norm_first x hx)
    exact own_principal b hb (c := pt₁ b) hz hzw
  kernel_second_principal x hx hx1 w hw := by
    obtain ⟨hz, hzw⟩ := marked_ne b hb (x := x) hw ((torusBase b hb).exterior_norm_second x hx)
    exact own_principal b hb (c := pt₂ b) hz hzw

end ArithCoh.Jorgenson.Degeneration.FayBaseTate
