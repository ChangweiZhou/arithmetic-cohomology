module

public import RequestProject.Jorgenson.Degeneration.PlumbingACycles
public import RequestProject.Jorgenson.Degeneration.PlumbingCoreGeodesic
public import RequestProject.Theta.Core.Statements

/-!
# The new A-cycle `A_{g+1}`: the neck core circle as an embedded C¹ loop, and its NS value

* `coreLoop`: Codex's core chain `coreChartChain` (one segment `t ↦ corePoint τ t` in the neck
  chart `Sum.inr ()`) is an `EmbeddedLoop` of the fibre atlas: regular, C¹ across the seam (the
  self-transition has derivative `1`, `corePoint` is `1`-periodic) and injective on `[0, 1)`.
  Its chain is *literally* `N.aCycles n (Sum.inr ())`.
* `coreLoop_spinQuadraticOf_one`: for **every** line cocycle `c` of the fibre atlas, the
  square-root lift of the velocity of the core circle w.r.t. the constant isomorphism `h ≡ 1`
  is anti-periodic: `spinQuadraticOf _ c (fun _ _ => 1) coreLoop = 0` (Neveu–Schwarz).
  (Only `c.coeff_self` is used at the seam: the loop lives in a single chart.)
-/

@[expose] public noncomputable section

open Set Topology
open scoped ComplexOrder

namespace ArithCoh.Jorgenson.Degeneration.FibreMarking

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing

universe u

theorem corePoint_deriv (τ : Parameter) (t : ℝ) :
    deriv (corePoint τ) t = corePoint τ t * ((2 * Real.pi : ℝ) * Complex.I) :=
  (corePoint_hasDerivAt τ t).deriv

theorem corePoint_deriv_ne_zero (τ : Parameter) (t : ℝ) : deriv (corePoint τ) t ≠ 0 := by
  rw [corePoint_deriv]
  refine mul_ne_zero (corePoint_ne_zero τ t) (mul_ne_zero ?_ Complex.I_ne_zero)
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)

/-- `corePoint τ t = R · exp(2π i t)`. -/
theorem corePoint_eq (τ : Parameter) (t : ℝ) :
    corePoint τ t = (τ.coreRadius : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  simp only [corePoint, Cylinder.angularMode, Cylinder.frequency]
  push_cast
  ring_nf

theorem corePoint_injOn (τ : Parameter) {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (h : corePoint τ s = corePoint τ t) : s = t := by
  rw [corePoint_eq, corePoint_eq] at h
  have hR : (τ.coreRadius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.coreRadius_pos.ne'
  have he := mul_left_cancel₀ hR h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hk' : (2 * Real.pi * s : ℝ) = 2 * Real.pi * t + k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa using this
  have hst : s = t + k := by
    have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    apply mul_left_cancel₀ hpi
    linarith
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h2 : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  rw [hst, hk0]
  simp

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

/-- **`A_{g+1}`**: the neck core circle as an embedded C¹ loop of the fibre atlas; its chain is
Codex's `coreChartChain`. -/
def coreLoop : ArithCoh.Theta.EmbeddedLoop (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) where
  len := 0
  chain := coreChartChain B τ S hcharts hfirst hsecond
  closed := coreChartChain_closed B τ S hcharts hfirst hsecond
  regular _ t _ := corePoint_deriv_ne_zero τ t
  velocity_join k := k.elim0
  velocity_seam := by
    have hmem : corePoint τ 1 ∈
        ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inr ())).target :=
      (coreChartChain B τ S hcharts hfirst hsecond).mem 0 (by simp)
    change deriv (transition (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart
        (Sum.inr ()) (Sum.inr ())) (corePoint τ 1) * deriv (corePoint τ) 1 = deriv (corePoint τ) 0
    rw [transition_deriv_self _ _ hmem, one_mul, corePoint_deriv, corePoint_deriv,
      show (1 : ℝ) = 0 + 1 by norm_num, corePoint_periodic]
  injective k l s t hs ht h := by
    have hk : k = l := Subsingleton.elim (α := Fin 1) k l
    refine ⟨hk, ?_⟩
    have hms : corePoint τ s ∈
        ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inr ())).target :=
      (coreChartChain B τ S hcharts hfirst hsecond).mem 0
        (by rw [uIcc_of_le zero_le_one]; exact Ico_subset_Icc_self hs)
    have hmt : corePoint τ t ∈
        ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inr ())).target :=
      (coreChartChain B τ S hcharts hfirst hsecond).mem 0
        (by rw [uIcc_of_le zero_le_one]; exact Ico_subset_Icc_self ht)
    change ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inr ())).symm
        (corePoint τ s) =
      ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inr ())).symm
        (corePoint τ t) at h
    have h' := congrArg ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart
      (Sum.inr ())) h
    rw [OpenPartialHomeomorph.right_inv _ hms, OpenPartialHomeomorph.right_inv _ hmt] at h'
    exact corePoint_injOn τ hs ht h'

@[simp] theorem coreLoop_chain :
    (coreLoop B τ S hcharts hfirst hsecond).chain = coreChartChain B τ S hcharts hfirst hsecond :=
  rfl

/-! ### The NS value along the core -/

theorem re_ne_zero_of_pos_I_mul_sq {v : ℂ} (h : 0 < Complex.I * v ^ 2) : v.re ≠ 0 := by
  intro h0
  have h1 := (Complex.lt_def.mp h).1
  simp [pow_two, h0] at h1

theorem pos_of_ofReal_mul_pos {r : ℝ} (hr : 0 < r) {z : ℂ} (h : 0 < (r : ℂ) * z) : 0 < z := by
  have hr' : (0 : ℂ) < ((r⁻¹ : ℝ) : ℂ) := Complex.zero_lt_real.mpr (inv_pos.mpr hr)
  have := mul_pos hr' h
  rwa [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one,
    one_mul] at this

/-- The half-angle factor `exp(π i t)`, whose square is the angular factor of `corePoint`. -/
def halfTurn (t : ℝ) : ℂ := Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)

theorem halfTurn_sq (t : ℝ) :
    halfTurn t ^ 2 = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  rw [halfTurn, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem halfTurn_continuous : Continuous halfTurn := by
  unfold halfTurn
  fun_prop

theorem halfTurn_zero : halfTurn 0 = 1 := by simp [halfTurn]

theorem halfTurn_one : halfTurn 1 = -1 := by
  simp [halfTurn, Complex.exp_pi_mul_I]

section Spin

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

/-- **NS along the vanishing cycle.** For every line cocycle of the fibre atlas, the
square-root lift of the velocity of the core circle w.r.t. `h ≡ 1` is anti-periodic. -/
theorem coreLoop_spinQuadraticOf_one
    (c : ArithCoh.Theta.LineCocycle (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)) :
    ArithCoh.Theta.spinQuadraticOf _ c (fun _ _ => 1)
      (coreLoop B τ S hcharts hfirst hsecond).toImmersedLoop = 0 := by
  classical
  unfold ArithCoh.Theta.spinQuadraticOf
  rw [if_neg]
  rintro ⟨u, hu, hpos, -, hseam⟩
  have hmem : corePoint τ 1 ∈
      ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inr ())).target :=
    (coreChartChain B τ S hcharts hfirst hsecond).mem 0 (by simp)
  have hseam' : u 0 1 = u 0 0 := by
    have h1 : u 0 1 = c.coeff (Sum.inr ()) (Sum.inr ()) (corePoint τ 1) * u 0 0 := hseam
    rwa [c.coeff_self _ _ hmem, one_mul] at h1
  have hpos' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 * u 0 t ^ 2 * deriv (corePoint τ) t := fun t ht =>
    hpos 0 t ht
  let v : ℝ → ℂ := fun t => u 0 t * halfTurn t
  have hR : 0 < τ.coreRadius * (2 * Real.pi) := mul_pos τ.coreRadius_pos (by positivity)
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Complex.I * v t ^ 2 := by
    intro t ht
    have h := hpos' t ht
    have e : 1 * u 0 t ^ 2 * deriv (corePoint τ) t =
        ((τ.coreRadius * (2 * Real.pi) : ℝ) : ℂ) * (Complex.I * v t ^ 2) := by
      rw [corePoint_deriv, corePoint_eq]
      simp only [v, mul_pow, halfTurn_sq]
      push_cast
      ring
    rw [e] at h
    exact pos_of_ofReal_mul_pos hR h
  let g : ℝ → ℝ := fun t => (v t).re
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn
      ((hu 0).mul halfTurn_continuous.continuousOn)
  have hg0 : g 0 ≠ 0 := re_ne_zero_of_pos_I_mul_sq (hv 0 ⟨le_refl _, zero_le_one⟩)
  have hg1 : g 1 = -g 0 := by
    simp only [g, v, halfTurn_one, halfTurn_zero, hseam', mul_one, mul_neg, Complex.neg_re]
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0 := fun t ht => re_ne_zero_of_pos_I_mul_sq (hv t ht)
  rcases lt_or_gt_of_ne hg0 with hneg | hposg
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc zero_le_one hg
      (show (0 : ℝ) ∈ Icc (g 0) (g 1) by constructor <;> linarith)
    exact hzero t ht h0
  · obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' zero_le_one hg
      (show (0 : ℝ) ∈ Icc (g 1) (g 0) by constructor <;> linarith)
    exact hzero t ht h0

end Spin

end ArithCoh.Jorgenson.Degeneration.FibreMarking
