module

public import RequestProject.Jorgenson.Degeneration.FayBaseTateData
public import RequestProject.Jorgenson.Degeneration.ThetaCharDegeneration
public import RequestProject.Jorgenson.Degeneration.TatePlumbingTorus
public import RequestProject.Theta.Surface.ChartedSpace

/-!
# Theorem 2.4 inputs for the genus-one (Tate) base

For the marked rectangular flat torus `torusBase b hb` (the Tate fibre model with a real
parameter: `tateA τ = 0`, `b = tateB τ`):

* `torusChartedSpace`: the charted space of `torusBaseAtlas`; `torusBaseAtlas_mem`: every chart
  is in the maximal atlas;
* `torus_hpos`, `torus_htheta`: positivity of `Im (ib) = b` and `‖θ‖²(0, (ib)) > 0`
  (`θ(0, ib) = ∑ e^{-π b n²} > 0`);
* `torus_htheta_char_beta_zero`, `torus_htheta_char_half`: `‖θ[α, 0]‖² > 0` for every `α`
  (in particular `[0,0]`, `[1/2,0]`) and `‖θ[0, 1/2]‖² > 0` (via Jacobi's functional equation);
* `tateBase_thm24_inputs`: the package needed by the D6 producers;
* `tateBase_actual_theta_norm_limit`, `tateBase_actual_thetaChar_norm_limit`: Codex's Theorem 2.4
  on the actual plumbing fibres over this base, with **no hypotheses**.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex
open scoped ContDiff Manifold
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Fay

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.FayBaseTate

variable (b : ℝ) (hb : 0 < b)

/-! ### Complex structure -/

/-- The charted space structure of the marked flat atlas. -/
def torusChartedSpace : ChartedSpace ℂ FlatTorus := ArithCoh.Theta.atlasChartedSpace (torusBaseAtlas b hb)

theorem torusBaseAtlas_mem (i : Idx) :
    letI := torusChartedSpace b hb
    (torusBaseAtlas b hb).chart i ∈ complexGroupoid.maximalAtlas FlatTorus := by
  letI := torusChartedSpace b hb
  rw [mem_maximalAtlas_iff]
  rintro _ ⟨j, rfl⟩
  exact ⟨(torusBaseAtlas b hb).holo i j, (torusBaseAtlas b hb).holo j i⟩

theorem torusIsManifold :
    letI := torusChartedSpace b hb
    IsManifold complexModel ∞ FlatTorus := by
  letI := torusChartedSpace b hb
  have := ArithCoh.Theta.atlasIsManifold (torusBaseAtlas b hb)
  exact IsManifold.of_le (n := ω) le_top

example : CompactSpace FlatTorus := inferInstance
example : T2Space FlatTorus := inferInstance

/-! ### The period matrix -/

abbrev Ωt : Matrix Unit Unit ℂ := fun _ _ => (b : ℂ) * I

theorem imMat_Ωt : Theta.imMat (Ωt b) = fun _ _ => b := by
  funext i j; simp [Theta.imMat]

/-- **`hpos`.** -/
theorem torus_hpos (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    ∀ x : Unit → ℝ, x ≠ 0 →
      0 < Theta.quad (Theta.imMat (torusBPeriods b hb r hr hr1).oldPeriodMatrix) x := by
  intro x hx
  rw [oldPeriodMatrix_eq, imMat_Ωt]
  have h0 : x () ≠ 0 := fun h => hx (funext fun u => by cases u; exact h)
  simp only [Theta.quad, Finset.univ_unique, Finset.sum_singleton]
  have : 0 < x () * x () := mul_self_pos.mpr h0
  nlinarith

/-- `θ` in genus one is Mathlib's `jacobiTheta₂`. -/
theorem riemannThetaChar_unit_zero (τ : ℂ) (β : Unit → ℝ) :
    Theta.riemannThetaChar (fun _ _ : Unit => τ) 0 β = jacobiTheta₂ (β ()) τ := by
  unfold Theta.riemannThetaChar jacobiTheta₂
  rw [← (Equiv.funUnique Unit ℤ).symm.tsum_eq]
  congr 1
  funext k
  simp only [Theta.thetaCharTerm, jacobiTheta₂_term, Fintype.sum_unique, Equiv.funUnique_symm_apply,
    Pi.zero_apply, Complex.ofReal_zero, add_zero]
  congr 1
  simp [uniqueElim_const]
  ring

theorem riemannTheta_unit (τ : ℂ) :
    Theta.riemannTheta (fun _ _ : Unit => τ) = jacobiTheta₂ 0 τ := by
  unfold Theta.riemannTheta jacobiTheta₂
  rw [← (Equiv.funUnique Unit ℤ).symm.tsum_eq]
  congr 1
  funext k
  simp only [Theta.thetaTerm, jacobiTheta₂_term, Fintype.sum_unique, Equiv.funUnique_symm_apply,
    mul_zero, zero_add]
  congr 1
  simp [uniqueElim_const]
  ring

theorem jacobiTheta₂_term_bI (n : ℤ) :
    jacobiTheta₂_term n 0 ((b : ℂ) * I) = ((Real.exp (-(Real.pi * b * n ^ 2)) : ℝ) : ℂ) := by
  rw [jacobiTheta₂_term, Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [I_sq]
  ring

include hb in
theorem jacobiTheta₂_zero_bI_re_pos : 0 < (jacobiTheta₂ 0 ((b : ℂ) * I)).re := by
  have hs := (summable_jacobiTheta₂_term_iff 0 ((b : ℂ) * I)).mpr (by simpa using hb)
  have h := hs.hasSum.mapL Complex.reCLM
  simp only [Complex.reCLM_apply] at h
  have h0 := le_hasSum h 0 (fun j _ => by
    rw [jacobiTheta₂_term_bI, Complex.ofReal_re]; exact (Real.exp_pos _).le)
  rw [jacobiTheta₂_term_bI] at h0
  simp at h0
  unfold jacobiTheta₂
  linarith

/-- **`htheta`** (zero characteristic). -/
theorem torus_htheta (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    0 < Theta.thetaNormSq (torusBPeriods b hb r hr hr1).oldPeriodMatrix := by
  rw [oldPeriodMatrix_eq]
  unfold Theta.thetaNormSq
  rw [riemannTheta_unit, imMat_Ωt, Matrix.det_unique]
  apply mul_pos (Real.sqrt_pos.mpr hb)
  apply pow_pos
  rw [norm_pos_iff]
  intro h
  have := jacobiTheta₂_zero_bI_re_pos b hb
  rw [h] at this
  simp at this

/-! ### Even characteristics -/

theorem ne_zero_of_hasSum_pos {f : ℤ → ℂ} {θ : ℂ} (h : HasSum f θ) (g : ℤ → ℝ)
    (hfg : ∀ n, f n = g n) (hg : ∀ n, 0 < g n) : θ ≠ 0 := by
  have hr := h.mapL Complex.reCLM
  simp only [Complex.reCLM_apply] at hr
  have h0 := le_hasSum hr 0 (fun j _ => by rw [hfg, Complex.ofReal_re]; exact (hg j).le)
  rw [hfg, Complex.ofReal_re] at h0
  intro hθ
  rw [hθ, Complex.zero_re] at h0
  linarith [hg 0]

include hb in
theorem thetaCharNormSq_Ωt_pos {α β : Unit → ℝ}
    (hθ : Theta.riemannThetaChar (Ωt b) α β ≠ 0) : 0 < Theta.thetaCharNormSq (Ωt b) α β := by
  unfold Theta.thetaCharNormSq
  rw [imMat_Ωt, Matrix.det_unique]
  exact mul_pos (Real.sqrt_pos.mpr hb) (pow_pos (norm_pos_iff.mpr hθ) 2)

include hb in
/-- `θ[α, 0](0, ib) = ∑ e^{-π b (n+α)²} > 0` for every `α`; in particular the even
characteristics `[0, 0]` and `[1/2, 0]`. -/
theorem riemannThetaChar_beta_zero_ne (α : Unit → ℝ) :
    Theta.riemannThetaChar (Ωt b) α 0 ≠ 0 := by
  set a := α ()
  let g : ℤ → ℝ := fun n => Real.exp (-(Real.pi * b * (n + a) ^ 2))
  have hg : ∀ n, 0 < g n := fun n => Real.exp_pos _
  have hgs : Summable g := by
    have hs := ((summable_jacobiTheta₂_term_iff ((a * b : ℝ) * I) ((b : ℂ) * I)).mpr
      (by simpa using hb)).norm.mul_left (Real.exp (-(Real.pi * b * a ^ 2)))
    refine hs.congr fun n => ?_
    rw [norm_jacobiTheta₂_term, ← Real.exp_add]
    congr 1
    simp
    ring
  have hterm : ∀ n : ℤ, Theta.thetaCharTerm (Ωt b) α 0 ((Equiv.funUnique Unit ℤ).symm n) = g n := by
    intro n
    simp only [Theta.thetaCharTerm, Fintype.sum_unique, Equiv.funUnique_symm_apply,
      Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero, g, Complex.ofReal_exp]
    congr 1
    simp only [uniqueElim_const]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hsum : HasSum (fun n : ℤ => Theta.thetaCharTerm (Ωt b) α 0 ((Equiv.funUnique Unit ℤ).symm n))
      (Theta.riemannThetaChar (Ωt b) α 0) := by
    have hc : Summable (fun n : ℤ => Theta.thetaCharTerm (Ωt b) α 0 ((Equiv.funUnique Unit ℤ).symm n)) :=
      Summable.of_norm (by
        refine hgs.congr fun n => ?_
        rw [hterm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hg n)])
    have := hc.hasSum
    unfold Theta.riemannThetaChar
    rwa [← (Equiv.funUnique Unit ℤ).symm.tsum_eq]
  exact ne_zero_of_hasSum_pos hsum g hterm hg

/-- **`htheta` for `[α, 0]`** (e.g. the even characteristics `[0,0]`, `[1/2,0]`). -/
theorem torus_htheta_char_beta_zero (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) (α : Unit → ℝ) :
    0 < Theta.thetaCharNormSq (torusBPeriods b hb r hr hr1).oldPeriodMatrix α 0 := by
  rw [oldPeriodMatrix_eq]
  exact thetaCharNormSq_Ωt_pos b hb (riemannThetaChar_beta_zero_ne b hb α)

include hb in
/-- `θ[0, 1/2](0, ib) = θ₄(ib) ≠ 0`, by Jacobi's functional equation. -/
theorem riemannThetaChar_half_ne :
    Theta.riemannThetaChar (Ωt b) 0 (fun _ => 1 / 2) ≠ 0 := by
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [riemannThetaChar_unit_zero, jacobiTheta₂_functional_equation]
  refine mul_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) ?_
  · rw [show -I * ((b : ℂ) * I) = (b : ℂ) by ring_nf; rw [I_sq]; ring]
    refine one_div_ne_zero ?_
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hb0 h.1
  · let g : ℤ → ℝ := fun n => Real.exp (Real.pi * n / b - Real.pi * n ^ 2 / b)
    have hs := (summable_jacobiTheta₂_term_iff ((((1 / 2 : ℝ)) : ℂ) / ((b : ℂ) * I))
      (-1 / ((b : ℂ) * I))).mpr (by
        rw [show -1 / ((b : ℂ) * I) = ((1 / b : ℝ) : ℂ) * I by
          push_cast; field_simp; ring_nf; rw [I_sq]]
        simpa using hb)
    refine ne_zero_of_hasSum_pos hs.hasSum g (fun n => ?_) (fun n => Real.exp_pos _)
    rw [jacobiTheta₂_term, Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp
    ring_nf
    try rw [I_sq]
    try ring

/-- **`htheta` for the even characteristic `[0, 1/2]`.** -/
theorem torus_htheta_char_half (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    0 < Theta.thetaCharNormSq (torusBPeriods b hb r hr hr1).oldPeriodMatrix 0 (fun _ => 1 / 2) := by
  rw [oldPeriodMatrix_eq]
  exact thetaCharNormSq_Ωt_pos b hb (riemannThetaChar_half_ne b hb)

/-! ### The package -/

/-- **Everything Codex's Theorem 2.4 (`actual_theta_norm_limit`) and the D6 producers need of a
base, constructed for the marked flat (Tate) torus.** -/
theorem tateBase_thm24_inputs (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    letI := torusChartedSpace b hb
    (∀ i, (torusBaseAtlas b hb).chart i ∈ complexGroupoid.maximalAtlas FlatTorus) ∧
      (torusBase b hb).first ∈ complexGroupoid.maximalAtlas FlatTorus ∧
      (torusBase b hb).second ∈ complexGroupoid.maximalAtlas FlatTorus ∧
      (torusBaseAtlas b hb).chart markedFirst = (torusBase b hb).first ∧
      (torusBaseAtlas b hb).chart markedSecond = (torusBase b hb).second ∧
      (torusBPeriods b hb r hr hr1).oldPeriodMatrix = Ωt b ∧
      (∀ x : Unit → ℝ, x ≠ 0 →
        0 < Theta.quad (Theta.imMat (torusBPeriods b hb r hr hr1).oldPeriodMatrix) x) ∧
      0 < Theta.thetaNormSq (torusBPeriods b hb r hr hr1).oldPeriodMatrix :=
  ⟨torusBaseAtlas_mem b hb, torusBaseAtlas_mem b hb markedFirst,
    torusBaseAtlas_mem b hb markedSecond, rfl, rfl, oldPeriodMatrix_eq b hb r hr hr1,
    torus_hpos b hb r hr hr1, torus_htheta b hb r hr hr1⟩

/-- **Theorem 2.4 on the actual one-node plumbing fibres over the marked flat (Tate) torus**,
unconditionally: every input is constructed. -/
theorem tateBase_actual_theta_norm_limit (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    letI := torusChartedSpace b hb
    Tendsto (fun n => -Real.log (Theta.thetaNormSq
        ((torusSeeds b hb).bPeriodMatrix (torusBPeriods b hb r hr hr1) (torusBaseAtlas_mem b hb)
          (torusBaseAtlas_mem b hb markedFirst) (torusBaseAtlas_mem b hb markedSecond) n)) -
      (Real.log (2 * Real.pi / -Real.log (‖((torusSeeds b hb).parameter n).value‖ ^ 2)) / 2 +
        Real.log 2 / 2 -
        Real.log (Theta.thetaNormSq (torusBPeriods b hb r hr hr1).oldPeriodMatrix))) atTop (𝓝 0) :=
  letI := torusChartedSpace b hb
  (torusSeeds b hb).actual_theta_norm_limit (torusBPeriods b hb r hr hr1)
    (torusBaseAtlas_mem b hb) (torusBaseAtlas_mem b hb markedFirst)
    (torusBaseAtlas_mem b hb markedSecond) (torus_hpos b hb r hr hr1) (torus_htheta b hb r hr hr1)

/-! ### Relation with the Tate fibre -/

/-- For a real positive Tate parameter, the Tate fibre's flat torus model
`torusAtlas (tateA τ) (tateB τ)` is the rectangular one used here, with `b = tateB τ`. -/
theorem tateA_eq_zero (τ : Parameter) (hre : 0 < τ.value.re) (him : τ.value.im = 0) :
    TatePlumbing.tateA τ = 0 := by
  unfold TatePlumbing.tateA
  have : τ.value = ((τ.value.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [this, Complex.arg_ofReal_of_nonneg hre.le]
  simp

/-- **Theorem 2.4 with characteristic** on the actual fibres over the marked flat (Tate) torus,
for a fibre characteristic whose base part is `[α, 0]` (any `α`) and node A-component `0`. -/
theorem tateBase_actual_thetaChar_norm_limit (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)
    (α β : Unit ⊕ Unit → ℝ) (hα : α (.inr ()) = 0) (hβ : ∀ i, β (.inl i) = 0) :
    letI := torusChartedSpace b hb
    Tendsto (fun n => -Real.log (Theta.thetaCharNormSq
        ((torusSeeds b hb).bPeriodMatrix (torusBPeriods b hb r hr hr1) (torusBaseAtlas_mem b hb)
          (torusBaseAtlas_mem b hb markedFirst) (torusBaseAtlas_mem b hb markedSecond) n) α β) -
      (Real.log (2 * Real.pi / -Real.log (‖((torusSeeds b hb).parameter n).value‖ ^ 2)) / 2 +
        Real.log 2 / 2 -
        Real.log (Theta.thetaCharNormSq (torusBPeriods b hb r hr hr1).oldPeriodMatrix
          (fun i => α (.inl i)) (fun i => β (.inl i))))) atTop (𝓝 0) := by
  letI := torusChartedSpace b hb
  have hβ' : (fun i => β (.inl i)) = 0 := funext hβ
  refine (torusSeeds b hb).actual_thetaChar_norm_limit (torusBPeriods b hb r hr hr1)
    (torusBaseAtlas_mem b hb) (torusBaseAtlas_mem b hb markedFirst)
    (torusBaseAtlas_mem b hb markedSecond) (torus_hpos b hb r hr hr1) α β hα ?_
  rw [hβ']
  exact torus_htheta_char_beta_zero b hb r hr hr1 _

end ArithCoh.Jorgenson.Degeneration.FayBaseTate
