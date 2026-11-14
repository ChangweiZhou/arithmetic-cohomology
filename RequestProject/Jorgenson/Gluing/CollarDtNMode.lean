module

public import RequestProject.Jorgenson.Gluing.NSCylinderDtN
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The flat-collar annulus DtN in one Fourier mode, variationally (gluing route, B4b/B6)

One angular mode `e^{iνθ}` on the flat annulus `[0, L] × S¹` of the collar
(`ν ∈ ½ + ℤ` for the NS spin line in the cylinder frame `(dζ)^{1/2}`, `ν ∈ ℤ` for the scalar
line; see `CollarDtNFlatLink`). The quadratic form of the explicit block `annulusDtN κ L` of
`NSCylinderDtN` is the **minimal energy** of a profile with prescribed boundary values:

* `mode_energy_eq_dtn`: for a solution `u'' = κ² u`,
  `∫₀ᴸ u'² + κ² u² = (u 0, u L) · annulusDtN κ L (u 0, u L)`;
* `mode_energy_le`: for any `C¹` profile `g` with the same boundary values,
  `∫₀ᴸ u'² + κ² u² ≤ ∫₀ᴸ g'² + κ² g²` (Dirichlet principle in one mode).

**The ∂̄-energy of the collar.** In the cylinder frame (`CollarDtNFlatLink`) the AtlasPort
energy at spectral parameter `μ` of a mode profile `g` on the annulus is
`¼ ∫ (g' − ν g)² + μ ∫ g²` (`modeDbarEnergy` of `KreinAtlasCircle` restricted to `[0, L]`).
Since `(g' − ν g)² = g'² + ν² g² − ν (g²)'` this is
`¼ ∫ (g'² + κ² g²) − (ν/4) (g(L)² − g(0)²)`, `κ = √(ν² + 4μ)` (`spin_mode_energy_eq`):
the normalization `¼` and `λ = 4μ` of `NSCylinderDtN`, plus a **boundary twist term**
`(ν/4) diag(1, −1)`, which cancels between the two sides of each cut circle in the closed
surface and is therefore part of `N_ann` in this split (`spinAnnulusBlock`). Hence
(`spin_mode_energy_ge`, `spin_mode_energy_eq_block`) the per-mode ∂̄-DtN block of the collar
annulus is `spinAnnulusBlock ν μ L = ¼ annulusDtN κ L + (ν/4) diag(1, −1)`.

Complex profiles (the actual modes) split into real and imaginary parts:
`mode_energy_le_complex`, `spin_mode_energy_ge_complex`.

All profiles are on `[0, L]`; a collar annulus `{e^{a} ≤ |z| ≤ e^{a+L}}` is reached by the
translation `s ↦ s - a`.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-- The quadratic form `x · M x` of a `2 × 2` block at `x = (x₀, x₁)`. -/
def quad (M : Matrix (Fin 2) (Fin 2) ℝ) (x₀ x₁ : ℝ) : ℝ :=
  x₀ * (M 0 0 * x₀ + M 0 1 * x₁) + x₁ * (M 1 0 * x₀ + M 1 1 * x₁)

open Matrix in
theorem quad_eq_dotProduct (M : Matrix (Fin 2) (Fin 2) ℝ) (x₀ x₁ : ℝ) :
    quad M x₀ x₁ = ![x₀, x₁] ⬝ᵥ (M *ᵥ ![x₀, x₁]) := by
  rw [mulVec_fin_two]; simp [quad, _root_.dotProduct, Fin.sum_univ_two]

theorem quad_add (M N : Matrix (Fin 2) (Fin 2) ℝ) (x₀ x₁ : ℝ) :
    quad (M + N) x₀ x₁ = quad M x₀ x₁ + quad N x₀ x₁ := by
  simp only [quad, Matrix.add_apply]; ring

theorem quad_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (x₀ x₁ : ℝ) :
    quad (c • M) x₀ x₁ = c * quad M x₀ x₁ := by
  simp only [quad, Matrix.smul_apply, smul_eq_mul]; ring

variable {κ L : ℝ} {u u' : ℝ → ℝ}

/-- Continuity on `[0, L]` from a derivative there. -/
theorem continuousOn_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ t ∈ Icc 0 L, HasDerivAt f (f' t) t) :
    ContinuousOn f (Icc 0 L) := fun t ht => (hf t ht).continuousAt.continuousWithinAt

theorem uIcc_of_le' (hL : 0 ≤ L) : uIcc 0 L = Icc 0 L := uIcc_of_le hL

/-- **The energy of a mode solution is the DtN quadratic form.** -/
theorem mode_energy_eq_dtn (hκ : 0 < κ) (hL : 0 < L)
    (hu : ∀ t ∈ Icc 0 L, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc 0 L, HasDerivAt u' (κ ^ 2 * u t) t) :
    ∫ t in (0 : ℝ)..L, (u' t ^ 2 + κ ^ 2 * u t ^ 2) = quad (annulusDtN κ L) (u 0) (u L) := by
  have hD := annulusDtN_mulVec_of_ode hκ hL hu hu'
  rw [mulVec_fin_two] at hD
  have h0 := congrFun hD 0
  have h1 := congrFun hD 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hc : ContinuousOn (fun t => u' t ^ 2 + κ ^ 2 * u t ^ 2) (Icc 0 L) :=
    ((continuousOn_of_hasDerivAt hu').pow 2).add
      (continuousOn_const.mul ((continuousOn_of_hasDerivAt hu).pow 2))
  rw [integral_eq_sub_of_hasDerivAt (f := fun t => u t * u' t)
    (fun t ht => by
      rw [uIcc_of_le' hL.le] at ht
      convert (hu t ht).mul (hu' t ht) using 1; ring)
    (hc.intervalIntegrable_of_Icc hL.le)]
  simp only [quad, h0, h1]
  ring

/-- **Dirichlet principle in one mode.** Any `C¹` profile with the boundary values of the
solution has at least its energy. -/
theorem mode_energy_le (hL : 0 < L)
    (hu : ∀ t ∈ Icc 0 L, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc 0 L, HasDerivAt u' (κ ^ 2 * u t) t)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc 0 L))
    (h0 : g 0 = u 0) (h1 : g L = u L) :
    ∫ t in (0 : ℝ)..L, (u' t ^ 2 + κ ^ 2 * u t ^ 2) ≤
      ∫ t in (0 : ℝ)..L, (g' t ^ 2 + κ ^ 2 * g t ^ 2) := by
  have huc := continuousOn_of_hasDerivAt hu
  have hu'c := continuousOn_of_hasDerivAt hu'
  have hgc := continuousOn_of_hasDerivAt hg
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 L) → IntervalIntegrable f volume 0 L :=
    fun hf => hf.intervalIntegrable_of_Icc hL.le
  -- the cross term vanishes
  have hcross : ∫ t in (0 : ℝ)..L, (u' t * (g' t - u' t) + κ ^ 2 * u t * (g t - u t)) = 0 := by
    have hd : ∀ t ∈ uIcc 0 L, HasDerivAt (fun t => u' t * (g t - u t))
        (u' t * (g' t - u' t) + κ ^ 2 * u t * (g t - u t)) t := by
      intro t ht
      rw [uIcc_of_le' hL.le] at ht
      have := (hu' t ht).mul ((hg t ht).sub (hu t ht))
      convert this using 1
      simp only [Pi.sub_apply]; ring
    rw [integral_eq_sub_of_hasDerivAt hd
      (ii ((hu'c.mul (hg'.sub hu'c)).add ((continuousOn_const.mul huc).mul (hgc.sub huc))))]
    simp [h0, h1]
  have hexp : ∀ t, g' t ^ 2 + κ ^ 2 * g t ^ 2 =
      (u' t ^ 2 + κ ^ 2 * u t ^ 2) +
        2 * (u' t * (g' t - u' t) + κ ^ 2 * u t * (g t - u t)) +
        ((g' t - u' t) ^ 2 + κ ^ 2 * (g t - u t) ^ 2) := fun t => by ring
  have i1 : IntervalIntegrable (fun t => u' t ^ 2 + κ ^ 2 * u t ^ 2) volume 0 L :=
    ii ((hu'c.pow 2).add (continuousOn_const.mul (huc.pow 2)))
  have i2 : IntervalIntegrable
      (fun t => 2 * (u' t * (g' t - u' t) + κ ^ 2 * u t * (g t - u t))) volume 0 L :=
    ii (continuousOn_const.mul ((hu'c.mul (hg'.sub hu'c)).add
      ((continuousOn_const.mul huc).mul (hgc.sub huc))))
  have i3 : IntervalIntegrable
      (fun t => (g' t - u' t) ^ 2 + κ ^ 2 * (g t - u t) ^ 2) volume 0 L :=
    ii (((hg'.sub hu'c).pow 2).add (continuousOn_const.mul ((hgc.sub huc).pow 2)))
  simp_rw [hexp]
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
    hcross, mul_zero, add_zero]
  have : 0 ≤ ∫ t in (0 : ℝ)..L, ((g' t - u' t) ^ 2 + κ ^ 2 * (g t - u t) ^ 2) :=
    integral_nonneg hL.le fun t _ => by positivity
  linarith

/-- **The DtN block is the minimal mode energy**: for a `C¹` profile `g`,
`(g 0, g L) · annulusDtN κ L (g 0, g L) ≤ ∫₀ᴸ g'² + κ² g²`, with equality for the solution of
`u'' = κ² u` (`mode_energy_eq_dtn`). The solution with the boundary values of `g` is explicit. -/
theorem quad_annulusDtN_le (hκ : 0 < κ) (hL : 0 < L)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc 0 L)) :
    quad (annulusDtN κ L) (g 0) (g L) ≤ ∫ t in (0 : ℝ)..L, (g' t ^ 2 + κ ^ 2 * g t ^ 2) := by
  -- the explicit solution `A e^{κt} + B e^{-κt}` with the boundary values of `g`
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (κ * L) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(κ * L)) := ⟨_, rfl⟩
  have hXE : X * E = 1 := by rw [hX, hE, ← Real.exp_add]; simp
  have hden : X - E ≠ 0 := by
    have h1 : 1 < X := hX ▸ Real.one_lt_exp_iff.mpr (mul_pos hκ hL)
    have h2 : E < 1 := hE ▸ exp_neg_lt_one (mul_pos hκ hL)
    linarith
  obtain ⟨A, hA⟩ : ∃ A, A = (g L - g 0 * E) / (X - E) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (g 0 * X - g L) / (X - E) := ⟨_, rfl⟩
  let u : ℝ → ℝ := fun t => A * Real.exp (κ * t) + B * Real.exp (-(κ * t))
  let u' : ℝ → ℝ := fun t => κ * (A * Real.exp (κ * t) - B * Real.exp (-(κ * t)))
  have hp : ∀ t, HasDerivAt (fun y => Real.exp (κ * y)) (Real.exp (κ * t) * κ) t := fun t => by
    have : HasDerivAt (fun y : ℝ => κ * y) κ t := by simpa using (hasDerivAt_id t).const_mul κ
    exact this.exp
  have hm : ∀ t, HasDerivAt (fun y => Real.exp (-(κ * y))) (Real.exp (-(κ * t)) * (-κ)) t :=
    fun t => by
      have : HasDerivAt (fun y : ℝ => -(κ * y)) (-κ) t := by
        simpa using ((hasDerivAt_id t).const_mul κ).neg
      exact this.exp
  have hu : ∀ t ∈ Icc 0 L, HasDerivAt u (u' t) t := fun t _ => by
    convert ((hp t).const_mul A).add ((hm t).const_mul B) using 1
    simp only [u']; ring
  have hu' : ∀ t ∈ Icc 0 L, HasDerivAt u' (κ ^ 2 * u t) t := fun t _ => by
    convert (((hp t).const_mul A).sub ((hm t).const_mul B)).const_mul κ using 1
    simp only [u]; ring
  have hu0 : u 0 = g 0 := by
    simp only [u, mul_zero, neg_zero, Real.exp_zero, mul_one, hA, hB]
    rw [← add_div, div_eq_iff hden]; ring
  have huL : u L = g L := by
    simp only [u]
    rw [← hX, ← hE, hA, hB, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hden]
    linear_combination (-(g 0 * 1) + g 0 * 1) * hXE
  have := mode_energy_le hL hu hu' hg hg' hu0.symm huL.symm
  rw [mode_energy_eq_dtn hκ hL hu hu', hu0, huL] at this
  exact this

/-! ### Complex profiles -/

/-- **Dirichlet principle for complex profiles**: real and imaginary parts separately. -/
theorem quad_annulusDtN_le_complex (hκ : 0 < κ) (hL : 0 < L)
    {g g' : ℝ → ℂ} (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc 0 L)) :
    quad (annulusDtN κ L) (g 0).re (g L).re + quad (annulusDtN κ L) (g 0).im (g L).im ≤
      ∫ t in (0 : ℝ)..L, (‖g' t‖ ^ 2 + κ ^ 2 * ‖g t‖ ^ 2) := by
  have hre : ∀ t ∈ Icc 0 L, HasDerivAt (fun t => (g t).re) (g' t).re t := fun t ht =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg t ht))
  have him : ∀ t ∈ Icc 0 L, HasDerivAt (fun t => (g t).im) (g' t).im t := fun t ht =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hg t ht))
  have h1 := quad_annulusDtN_le hκ hL hre (Complex.continuous_re.comp_continuousOn hg')
  have h2 := quad_annulusDtN_le hκ hL him (Complex.continuous_im.comp_continuousOn hg')
  have hgc : ContinuousOn g (Icc 0 L) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 L) → IntervalIntegrable f volume 0 L :=
    fun hf => hf.intervalIntegrable_of_Icc hL.le
  have hsplit : ∀ t, ‖g' t‖ ^ 2 + κ ^ 2 * ‖g t‖ ^ 2 =
      ((g' t).re ^ 2 + κ ^ 2 * (g t).re ^ 2) + ((g' t).im ^ 2 + κ ^ 2 * (g t).im ^ 2) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]; ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add]
  · linarith
  · exact ii (((Complex.continuous_re.comp_continuousOn hg').pow 2).add
      (continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn hgc).pow 2)))
  · exact ii (((Complex.continuous_im.comp_continuousOn hg').pow 2).add
      (continuousOn_const.mul ((Complex.continuous_im.comp_continuousOn hgc).pow 2)))

/-! ### The ∂̄-energy of a collar mode: normalization `¼`, `λ = 4μ`, and the twist term -/

/-- `κ = √(ν² + 4μ)`: the flat-Laplacian parameter `λ = 4μ` for `S + μ` (`nsKappa ν (4μ)`
with `ν ∈ ½ + ℤ` written as an integer index). -/
def collarKappa (ν μ : ℝ) : ℝ := Real.sqrt (ν ^ 2 + 4 * μ)

theorem collarKappa_sq (ν : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) : collarKappa ν μ ^ 2 = ν ^ 2 + 4 * μ :=
  Real.sq_sqrt (by positivity)

theorem collarKappa_pos (ν : ℝ) {μ : ℝ} (hμ : 0 < μ) : 0 < collarKappa ν μ :=
  Real.sqrt_pos.mpr (by positivity)

theorem nsKappa_eq_collarKappa (n : ℤ) (μ : ℝ) :
    nsKappa n (4 * μ) = collarKappa ((n : ℝ) + 1 / 2) μ := rfl

/-- **The per-mode ∂̄-DtN block of the collar annulus**:
`¼ annulusDtN κ L + (ν/4) diag(1, −1)`, `κ = √(ν² + 4μ)`. -/
def spinAnnulusBlock (ν μ L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 4 : ℝ) • annulusDtN (collarKappa ν μ) L + (ν / 4) • !![1, 0; 0, -1]

theorem quad_spinAnnulusBlock (ν μ L x₀ x₁ : ℝ) :
    quad (spinAnnulusBlock ν μ L) x₀ x₁ =
      1 / 4 * quad (annulusDtN (collarKappa ν μ) L) x₀ x₁ + ν / 4 * (x₀ ^ 2 - x₁ ^ 2) := by
  have hd : quad !![1, 0; 0, -1] x₀ x₁ = x₀ ^ 2 - x₁ ^ 2 := by
    simp only [quad, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  rw [spinAnnulusBlock, quad_add, quad_smul, quad_smul, hd]

/-- **The collar ∂̄-energy of a mode** `¼ ∫ (g' − νg)² + μ ∫ g²` equals
`¼ ∫ (g'² + κ² g²) − (ν/4)(g(L)² − g(0)²)`. -/
theorem spin_mode_energy_eq (hL : 0 ≤ L) (ν : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc 0 L)) :
    1 / 4 * (∫ t in (0 : ℝ)..L, (g' t - ν * g t) ^ 2) + μ * ∫ t in (0 : ℝ)..L, g t ^ 2 =
      1 / 4 * (∫ t in (0 : ℝ)..L, (g' t ^ 2 + collarKappa ν μ ^ 2 * g t ^ 2)) -
        ν / 4 * (g L ^ 2 - g 0 ^ 2) := by
  have hgc : ContinuousOn g (Icc 0 L) := continuousOn_of_hasDerivAt hg
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 L) → IntervalIntegrable f volume 0 L :=
    fun hf => hf.intervalIntegrable_of_Icc hL
  have hbi : IntervalIntegrable (fun t => 2 * g t * g' t) volume 0 L :=
    ii ((continuousOn_const.mul hgc).mul hg')
  have hbdd : ∀ t ∈ uIcc 0 L, HasDerivAt (fun t => g t ^ 2) (2 * g t * g' t) t := by
    intro t ht
    rw [uIcc_of_le' hL] at ht
    convert (hg t ht).pow 2 using 1; push_cast; ring
  have hbd : ∫ t in (0 : ℝ)..L, 2 * g t * g' t = g L ^ 2 - g 0 ^ 2 :=
    integral_eq_sub_of_hasDerivAt hbdd hbi
  rw [collarKappa_sq ν hμ]
  have e1 : ∀ t, (g' t - ν * g t) ^ 2 =
      (g' t ^ 2 + (ν ^ 2 + 4 * μ) * g t ^ 2) - 4 * μ * g t ^ 2 - ν * (2 * g t * g' t) :=
    fun t => by ring
  simp_rw [e1]
  have i1 : IntervalIntegrable (fun t => g' t ^ 2 + (ν ^ 2 + 4 * μ) * g t ^ 2) volume 0 L :=
    ii ((hg'.pow 2).add (continuousOn_const.mul (hgc.pow 2)))
  have i2 : IntervalIntegrable (fun t => 4 * μ * g t ^ 2) volume 0 L :=
    ii (continuousOn_const.mul (hgc.pow 2))
  have i3 : IntervalIntegrable (fun t => ν * (2 * g t * g' t)) volume 0 L :=
    ii (continuousOn_const.mul ((continuousOn_const.mul hgc).mul hg'))
  rw [intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hbd]
  ring

/-- **Collar Dirichlet principle (∂̄-energy, one real mode)**: the block `spinAnnulusBlock`
bounds the collar ∂̄-energy of every `C¹` profile from below. -/
theorem spin_mode_energy_ge (hL : 0 < L) (ν : ℝ) {μ : ℝ} (hμ : 0 < μ)
    {g g' : ℝ → ℝ} (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc 0 L)) :
    quad (spinAnnulusBlock ν μ L) (g 0) (g L) ≤
      1 / 4 * (∫ t in (0 : ℝ)..L, (g' t - ν * g t) ^ 2) + μ * ∫ t in (0 : ℝ)..L, g t ^ 2 := by
  rw [spin_mode_energy_eq hL.le ν hμ.le hg hg', quad_spinAnnulusBlock]
  have := quad_annulusDtN_le (collarKappa_pos ν hμ) hL hg hg'
  linarith

/-- **Equality for the mode solution**: the minimum is attained by the solution of
`u'' = κ² u`; i.e. `spinAnnulusBlock ν μ L` *is* the collar annulus ∂̄-DtN block in mode `ν`. -/
theorem spin_mode_energy_eq_block (hL : 0 < L) (ν : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hu : ∀ t ∈ Icc 0 L, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc 0 L, HasDerivAt u' (collarKappa ν μ ^ 2 * u t) t) :
    1 / 4 * (∫ t in (0 : ℝ)..L, (u' t - ν * u t) ^ 2) + μ * ∫ t in (0 : ℝ)..L, u t ^ 2 =
      quad (spinAnnulusBlock ν μ L) (u 0) (u L) := by
  have hu'c : ContinuousOn u' (Icc 0 L) := continuousOn_of_hasDerivAt hu'
  rw [spin_mode_energy_eq hL.le ν hμ.le hu hu'c, quad_spinAnnulusBlock,
    mode_energy_eq_dtn (collarKappa_pos ν hμ) hL hu hu']
  ring

/-- **Collar Dirichlet principle for complex mode profiles** (the actual Fourier modes):
`Re`/`Im` parts separately, `|g' − νg|² = (Re g' − ν Re g)² + (Im g' − ν Im g)²`. -/
theorem spin_mode_energy_ge_complex (hL : 0 < L) (ν : ℝ) {μ : ℝ} (hμ : 0 < μ)
    {g g' : ℝ → ℂ} (hg : ∀ t ∈ Icc 0 L, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Icc 0 L)) :
    quad (spinAnnulusBlock ν μ L) (g 0).re (g L).re + quad (spinAnnulusBlock ν μ L) (g 0).im (g L).im
      ≤ 1 / 4 * (∫ t in (0 : ℝ)..L, ‖g' t - (ν : ℂ) * g t‖ ^ 2) +
        μ * ∫ t in (0 : ℝ)..L, ‖g t‖ ^ 2 := by
  have hre : ∀ t ∈ Icc 0 L, HasDerivAt (fun t => (g t).re) (g' t).re t := fun t ht =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg t ht))
  have him : ∀ t ∈ Icc 0 L, HasDerivAt (fun t => (g t).im) (g' t).im t := fun t ht =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hg t ht))
  have hrec := Complex.continuous_re.comp_continuousOn hg'
  have himc := Complex.continuous_im.comp_continuousOn hg'
  have h1 := spin_mode_energy_ge hL ν hμ hre hrec
  have h2 := spin_mode_energy_ge hL ν hμ him himc
  have hgc : ContinuousOn g (Icc 0 L) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have greC := Complex.continuous_re.comp_continuousOn hgc
  have gimC := Complex.continuous_im.comp_continuousOn hgc
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 L) → IntervalIntegrable f volume 0 L :=
    fun hf => hf.intervalIntegrable_of_Icc hL.le
  have hs1 : ∀ t, ‖g' t - (ν : ℂ) * g t‖ ^ 2 =
      ((g' t).re - ν * (g t).re) ^ 2 + ((g' t).im - ν * (g t).im) ^ 2 := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  have hs2 : ∀ t, ‖g t‖ ^ 2 = (g t).re ^ 2 + (g t).im ^ 2 := by
    intro t; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp_rw [hs1, hs2]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp only [Function.comp_def] at h1 h2
    linarith
  · exact ii (greC.pow 2)
  · exact ii (gimC.pow 2)
  · exact ii ((hrec.sub (continuousOn_const.mul greC)).pow 2)
  · exact ii ((himc.sub (continuousOn_const.mul gimC)).pow 2)

end ArithCoh.Jorgenson.Gluing.CollarDtN
