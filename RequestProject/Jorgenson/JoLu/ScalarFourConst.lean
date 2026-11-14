module

public import RequestProject.Jorgenson.JoLu.ScalarConst
public import RequestProject.Jorgenson.JoLu.ScalarFourFrame
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# R3e, 4-mode constant block: small-`λ` asymptotics of `det s(λ)`

The trace spaces are realified complex spaces: `ker q` is spanned by `u₀ = 1` and `u₁ = i·1`,
and the constants on the two cut circles span a 4-dimensional real space. For a frame
`e : Fin 4 → B` (intended: real constants on circles 1, 2, then imaginary constants on
circles 1, 2) let `s(λ)` be the 4×4 Schur complement of `R(λ)` on `span e`
(`ScalarFour.frameSchurDet`).

**Zero-mode data** (`ZeroModeData4 F e`): two zero-energy vectors `u₀, u₁`, mass orthogonal,
with boundary values `aᵢ = ⟪eᵢ, γ u₀⟫` supported on `{0, 1}` (not both zero) and
`bᵢ = ⟪eᵢ, γ u₁⟫` supported on `{2, 3}` (not both zero); further zero-energy vectors `Z`
invisible in `C`; a spectral gap on the mass-orthogonal complement of `u₀, u₁, Z`.

The `1/λ` singular part of `⟪eᵢ, R(λ)⁻¹ eⱼ⟫` has rank 2 (one pole per zero mode), so
`det s(λ)` has a **double** zero at `λ = 0`:

* `schurMat_mul_ntdMat4`, `frameSchurDet_mul_det_ntdMat4`: `det s(λ) · det ⟪eᵢ, R(λ)⁻¹ eⱼ⟫ = 1`
  (any finite frame);
* `gram_eq`: in the adapted basis `φ = T f` (`fᵢ = γ* eᵢ`, `T` block rotation-scaling, `det T =
  |a|²|b|²`), `T ⟪f, R⁻¹ f⟫ Tᵀ = N(λ) + λ⁻¹ diag(|a|⁴/m₀, 0, |b|⁴/m₁, 0)` with `N` uniformly
  bounded (regular part, from the gap);
* `det_add_diagonal`: `det(N + diag(x, 0, y, 0)) = det N + x X₀ + y X₂ + x y (N₁₁N₃₃ − N₁₃N₃₁)`;
* **`ZeroModeData4.tendsto_frameSchurDet_div_sq`**: `det s(λ)/λ² → c₄ = m₀ m₁ / Δ(0⁺)` where
  `Δ(0⁺) = D_g D_h − D_{gh}²` is the Gram determinant of `g = a₀f₁ − a₁f₀`, `h = b₂f₃ − b₃f₂`
  in the limiting Neumann form, `c₄ > 0` (`constLimit4_pos`);
* `log_constLimit4`: `log c₄ = log m₀ + log m₁ − log Δ(0⁺)`. For the scalar Laplacian
  `m₀ = m₁ = area`, so the log-area enters with coefficient `2` (coefficient `1` after the
  `½` of the Krein formula), as the BFK formula predicts.
-/

@[expose] public noncomputable section

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarFour

open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.JoLu.ScalarSchurOp
open ArithCoh.Jorgenson.JoLu.ScalarPerp
open ArithCoh.Jorgenson.JoLu.ScalarConst ArithCoh.Jorgenson.JoLu.ScalarConst.ClosedFormAux
open ContinuousLinearMap

variable {V B W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-! ### `det s · det (P R⁻¹ P) = 1` for any finite frame -/

section Det

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix `⟪eᵢ, R(λ)⁻¹ eⱼ⟫` (Neumann-to-Dirichlet on `C`). -/
def ntdMat4 (F : ClosedForm V B W) (e : ι → B) {lam : ℝ} (hlam : 0 < lam) : Matrix ι ι ℝ :=
  opMat e (F.toFormData lam hlam).dtnInv

variable (F : ClosedForm V B W) {e : ι → B} (he : Orthonormal ℝ e)

include he in
theorem schurMat_mul_ntdMat4 {lam : ℝ} (hlam : 0 < lam) :
    schurMat e F.R lam * ntdMat4 F e hlam = 1 := by
  have hP := proj_mul_proj he
  have hM := isUnit_bordered_of_pos F he hlam
  have hNM := Ring.inverse_mul_cancel _ hM
  have hMN := Ring.mul_inverse_cancel _ hM
  set Rinv := (F.toFormData lam hlam).dtnInv
  have h1 : Rinv * F.R lam = 1 := by
    ext φ
    rw [ContinuousLinearMap.mul_apply, F.R_of_pos hlam, ContinuousLinearMap.one_apply]
    exact (F.toFormData lam hlam).dtnInv_dtn φ
  have h2 : F.R lam * Rinv = 1 := by
    ext φ
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
    exact F.R_dtnInv hlam φ
  have hsS := schur_mul_blockInv hP hNM hMN h1 h2
  have hPS : proj e * (proj e * Rinv * proj e) = proj e * Rinv * proj e := by
    rw [← mul_assoc, ← mul_assoc, hP]
  have hmat : schurMat e F.R lam * opMat e (proj e * Rinv * proj e) = 1 := by
    rw [schurMat, ← opMat_mul _ _ hPS]
    exact (congrArg (opMat e) hsS).trans (opMat_proj he)
  have hS : opMat e (proj e * Rinv * proj e) = ntdMat4 F e hlam := by
    ext i j
    simp only [ntdMat4, opMat, Matrix.of_apply, ContinuousLinearMap.mul_apply, proj_e he,
      inner_e_proj he]
    rfl
  rw [← hS]
  exact hmat

include he in
theorem frameSchurDet_mul_det_ntdMat4 {lam : ℝ} (hlam : 0 < lam) :
    frameSchurDet F e lam * (ntdMat4 F e hlam).det = 1 := by
  rw [frameSchurDet, ← Matrix.det_mul, schurMat_mul_ntdMat4 F he, Matrix.det_one]

theorem ntdMat4_apply {lam : ℝ} (hlam : 0 < lam) (i j : ι) :
    ntdMat4 F e hlam i j =
      ⟪adjoint F.γ (e i), sol F hlam (adjoint F.γ (e j))⟫ := by
  rw [ntdMat4, opMat, Matrix.of_apply, dtnInv_eq_γ_sol, adjoint_inner_left]

end Det

/-! ### A 4×4 determinant expansion -/

/-- `det(N + diag(x, 0, y, 0)) = det N + x X₀ + y X₂ + x y (N₁₁N₃₃ − N₁₃N₃₁)`. -/
theorem det_add_diagonal (N : Matrix (Fin 4) (Fin 4) ℝ) (x y : ℝ) :
    (N + Matrix.diagonal ![x, 0, y, 0]).det = N.det + x * (N.updateRow 0 (Pi.single 0 1)).det +
      y * (N.updateRow 2 (Pi.single 2 1)).det + x * y * (N 1 1 * N 3 3 - N 1 3 * N 3 1) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.updateRow_apply, Pi.single_apply,
    Matrix.diagonal, Fin.succAbove]
  ring

theorem abs_det_le_of_entries {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {K : ℝ} (h : ∀ i j, |A i j| ≤ K) :
    |A.det| ≤ (Fintype.card n).factorial * K ^ Fintype.card n := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) h
  simpa [nsmul_eq_mul] using this

theorem abs_updateRow_single_le {n : Type*} [DecidableEq n] {A : Matrix n n ℝ} {K : ℝ}
    (h : ∀ i j, |A i j| ≤ K) (k : n) (i j : n) :
    |A.updateRow k (Pi.single k 1) i j| ≤ max K 1 := by
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · exact (h i j).trans (le_max_left _ _)

/-! ### Zero-mode data -/

/-- **Zero-mode data of a closed form relative to a 4-frame `e`** (R3e, constant modes; for
the realified scalar Laplacian `u₀ = 1`, `u₁ = i·1`). -/
structure ZeroModeData4 (F : ClosedForm V B W) (e : Fin 4 → B) where
  u₀ : V
  u₁ : V
  hq₀ : F.q u₀ u₀ = 0
  hq₁ : F.q u₁ u₁ = 0
  h01 : ⟪F.ι u₁, F.ι u₀⟫ = 0
  ha : ⟪e 0, F.γ u₀⟫ ≠ 0 ∨ ⟪e 1, F.γ u₀⟫ ≠ 0
  ha₂ : ⟪e 2, F.γ u₀⟫ = 0
  ha₃ : ⟪e 3, F.γ u₀⟫ = 0
  hb : ⟪e 2, F.γ u₁⟫ ≠ 0 ∨ ⟪e 3, F.γ u₁⟫ ≠ 0
  hb₀ : ⟪e 0, F.γ u₁⟫ = 0
  hb₁ : ⟪e 1, F.γ u₁⟫ = 0
  Z : Set V
  hZq : ∀ z ∈ Z, F.q z z = 0
  hZu₀ : ∀ z ∈ Z, ⟪F.ι z, F.ι u₀⟫ = 0
  hZu₁ : ∀ z ∈ Z, ⟪F.ι z, F.ι u₁⟫ = 0
  hZe : ∀ z ∈ Z, ∀ i, ⟪e i, F.γ z⟫ = 0
  κ : ℝ
  hκ : 0 < κ
  gap : ∀ u, ⟪F.ι u, F.ι u₀⟫ = 0 → ⟪F.ι u, F.ι u₁⟫ = 0 → (∀ z ∈ Z, ⟪F.ι u, F.ι z⟫ = 0) →
    κ * ‖F.ι u‖ ^ 2 ≤ F.q u u

namespace ZeroModeData4

variable {F : ClosedForm V B W} {e : Fin 4 → B} (Y : ZeroModeData4 F e)

/-- Boundary values `aᵢ = ⟪eᵢ, γ u₀⟫`, `bᵢ = ⟪eᵢ, γ u₁⟫`. -/
def a (i : Fin 4) : ℝ := ⟪e i, F.γ Y.u₀⟫
def b (i : Fin 4) : ℝ := ⟪e i, F.γ Y.u₁⟫

/-- The masses `mₖ = ‖ι uₖ‖²` (both the area, for `u₀ = 1`, `u₁ = i·1`). -/
def mass₀ : ℝ := ‖F.ι Y.u₀‖ ^ 2
def mass₁ : ℝ := ‖F.ι Y.u₁‖ ^ 2

/-- `ρₖ = ι* ι uₖ`. -/
def ρ₀ : V := adjoint F.ι (F.ι Y.u₀)
def ρ₁ : V := adjoint F.ι (F.ι Y.u₁)

/-- `fᵢ = γ* eᵢ`. -/
def fv (_Y : ZeroModeData4 F e) (i : Fin 4) : V := adjoint F.γ (e i)

theorem a₂ : Y.a 2 = 0 := Y.ha₂
theorem a₃ : Y.a 3 = 0 := Y.ha₃
theorem b₀ : Y.b 0 = 0 := Y.hb₀
theorem b₁ : Y.b 1 = 0 := Y.hb₁

include Y in
theorem mass_pos_aux {u : V} (hq : F.q u u = 0) (h : ∃ i, ⟪e i, F.γ u⟫ ≠ 0) :
    0 < ‖F.ι u‖ ^ 2 := by
  rcases (norm_nonneg (F.ι u)).eq_or_lt with h0 | h0
  · exfalso
    have hb := F.closed_bound u
    rw [hq, ← h0] at hb
    have : ‖u‖ ^ 2 ≤ 0 := by
      have := F.cst_pos; nlinarith [sq_nonneg ‖u‖]
    have hu : u = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg u])
    obtain ⟨i, hi⟩ := h
    exact hi (by rw [hu, map_zero, inner_zero_right])
  · exact pow_pos h0 2

theorem mass₀_pos : 0 < Y.mass₀ :=
  Y.mass_pos_aux Y.hq₀ (Y.ha.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩))

theorem mass₁_pos : 0 < Y.mass₁ :=
  Y.mass_pos_aux Y.hq₁ (Y.hb.elim (fun h => ⟨2, h⟩) (fun h => ⟨3, h⟩))

theorem inner_ρ₀ (v : V) : ⟪Y.ρ₀, v⟫ = ⟪F.ι Y.u₀, F.ι v⟫ := by rw [ρ₀, adjoint_inner_left]
theorem inner_ρ₁ (v : V) : ⟪Y.ρ₁, v⟫ = ⟪F.ι Y.u₁, F.ι v⟫ := by rw [ρ₁, adjoint_inner_left]
theorem inner_fv (i : Fin 4) (v : V) : ⟪Y.fv i, v⟫ = ⟪e i, F.γ v⟫ := by
  rw [fv, adjoint_inner_left]

theorem inner_ρ₀_u₀ : ⟪Y.ρ₀, Y.u₀⟫ = Y.mass₀ := by
  rw [inner_ρ₀, real_inner_self_eq_norm_sq]; rfl
theorem inner_ρ₁_u₁ : ⟪Y.ρ₁, Y.u₁⟫ = Y.mass₁ := by
  rw [inner_ρ₁, real_inner_self_eq_norm_sq]; rfl
theorem inner_ρ₀_u₁ : ⟪Y.ρ₀, Y.u₁⟫ = 0 := by rw [inner_ρ₀, real_inner_comm, Y.h01]
theorem inner_ρ₁_u₀ : ⟪Y.ρ₁, Y.u₀⟫ = 0 := by rw [inner_ρ₁, Y.h01]
theorem inner_ρ₀_z {z : V} (hz : z ∈ Y.Z) : ⟪Y.ρ₀, z⟫ = 0 := by
  rw [inner_ρ₀, real_inner_comm, Y.hZu₀ z hz]
theorem inner_ρ₁_z {z : V} (hz : z ∈ Y.Z) : ⟪Y.ρ₁, z⟫ = 0 := by
  rw [inner_ρ₁, real_inner_comm, Y.hZu₁ z hz]

include Y in
/-- `Sol_λ ρ₀ = λ⁻¹ u₀`, `Sol_λ ρ₁ = λ⁻¹ u₁`. -/
theorem sol_ρ_aux {u ρ : V} (hq : F.q u u = 0) (hρ : ∀ v, ⟪ρ, v⟫ = ⟪F.ι u, F.ι v⟫)
    {lam : ℝ} (hlam : 0 < lam) : sol F hlam ρ = lam⁻¹ • u := by
  symm
  refine eq_sol F hlam fun v => ?_
  rw [F.qt_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ScalarConst.ClosedFormAux.q_eq_zero_of_self F hq, map_smul, inner_smul_left, hρ,
    RCLike.conj_to_real]
  field_simp
  ring

theorem sol_ρ₀ {lam : ℝ} (hlam : 0 < lam) : sol F hlam Y.ρ₀ = lam⁻¹ • Y.u₀ :=
  Y.sol_ρ_aux Y.hq₀ Y.inner_ρ₀ hlam
theorem sol_ρ₁ {lam : ℝ} (hlam : 0 < lam) : sol F hlam Y.ρ₁ = lam⁻¹ • Y.u₁ :=
  Y.sol_ρ_aux Y.hq₁ Y.inner_ρ₁ hlam

include Y in
/-- Solutions with sources annihilating a zero-energy `u` are mass-orthogonal to `u`. -/
theorem inner_ι_sol {lam : ℝ} (hlam : 0 < lam) {h u : V} (hu : F.q u u = 0)
    (hh : ⟪h, u⟫ = 0) : ⟪F.ι (sol F hlam h), F.ι u⟫ = 0 := by
  have e1 := qt_sol F hlam h u
  rw [F.qt_apply, F.symm, ScalarConst.ClosedFormAux.q_eq_zero_of_self F hu, hh, zero_add] at e1
  rcases mul_eq_zero.1 e1 with h0 | h0
  · exact absurd h0 hlam.ne'
  · exact h0

/-! #### Regular sources -/

/-- A source is regular if it annihilates `u₀`, `u₁` and `Z`. -/
def Reg (w : V) : Prop := ⟪w, Y.u₀⟫ = 0 ∧ ⟪w, Y.u₁⟫ = 0 ∧ ∀ z ∈ Y.Z, ⟪w, z⟫ = 0

theorem Reg.add {v w : V} (hv : Y.Reg v) (hw : Y.Reg w) : Y.Reg (v + w) :=
  ⟨by rw [inner_add_left, hv.1, hw.1, add_zero], by rw [inner_add_left, hv.2.1, hw.2.1, add_zero],
    fun z hz => by rw [inner_add_left, hv.2.2 z hz, hw.2.2 z hz, add_zero]⟩

theorem Reg.smul {w : V} (hw : Y.Reg w) (c : ℝ) : Y.Reg (c • w) :=
  ⟨by rw [real_inner_smul_left, hw.1, mul_zero], by rw [real_inner_smul_left, hw.2.1, mul_zero],
    fun z hz => by rw [real_inner_smul_left, hw.2.2 z hz, mul_zero]⟩

/-- The coercivity constant on the mass-orthogonal complement. -/
def cW : ℝ := F.cst * Y.κ / (1 + Y.κ)

theorem cW_pos : 0 < Y.cW := by
  have := F.cst_pos; have := Y.hκ; unfold cW; positivity

theorem cW_le {u : V} (h0 : ⟪F.ι u, F.ι Y.u₀⟫ = 0) (h1 : ⟪F.ι u, F.ι Y.u₁⟫ = 0)
    (hZ : ∀ z ∈ Y.Z, ⟪F.ι u, F.ι z⟫ = 0) : Y.cW * ‖u‖ ^ 2 ≤ F.q u u := by
  have hg := Y.gap u h0 h1 hZ
  have hb := F.closed_bound u
  have hκ := Y.hκ
  have hq := F.nonneg u
  unfold cW
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [F.cst_pos]

/-- Regular sources have solutions bounded uniformly in `λ`. -/
theorem norm_sol_le {lam : ℝ} (hlam : 0 < lam) {h : V} (hh : Y.Reg h) :
    ‖sol F hlam h‖ ≤ ‖h‖ / Y.cW := by
  set w := sol F hlam h
  have hc := Y.cW_pos
  have h1 := Y.cW_le (Y.inner_ι_sol hlam Y.hq₀ hh.1) (Y.inner_ι_sol hlam Y.hq₁ hh.2.1)
    (fun z hz => Y.inner_ι_sol hlam (Y.hZq z hz) (hh.2.2 z hz))
  have h2 : F.q w w ≤ ⟪h, w⟫ := by
    rw [← qt_sol F hlam h w, F.qt_apply]
    have := real_inner_self_nonneg (x := F.ι w)
    nlinarith
  have h3 := real_inner_le_norm h w
  rw [le_div_iff₀ hc]
  rcases (norm_nonneg w).eq_or_lt with hw | hw
  · rw [← hw]; simp
  · have : Y.cW * ‖w‖ ^ 2 ≤ ‖h‖ * ‖w‖ := by linarith
    nlinarith

theorem abs_inner_sol_le {lam : ℝ} (hlam : 0 < lam) {v w : V} (hw : Y.Reg w) :
    |⟪v, sol F hlam w⟫| ≤ ‖v‖ * (‖w‖ / Y.cW) :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (Y.norm_sol_le hlam hw) (norm_nonneg _))

/-! #### The Neumann energy `D_w(λ) = ⟪w, Sol_λ w⟫` -/

/-- `D_w(λ) = ⟪w, Sol_λ w⟫` (`0` for `λ ≤ 0`). -/
def Dv (_Y : ZeroModeData4 F e) (w : V) (lam : ℝ) : ℝ := if h : 0 < lam then ⟪w, sol F h w⟫ else 0

include Y in
theorem Dv_of_pos (w : V) {lam : ℝ} (hlam : 0 < lam) : Y.Dv w lam = ⟪w, sol F hlam w⟫ :=
  dif_pos hlam

include Y in
theorem variational (w : V) {lam : ℝ} (hlam : 0 < lam) (v : V) :
    2 * ⟪w, v⟫ - F.qt lam v v ≤ Y.Dv w lam := by
  rw [Y.Dv_of_pos w hlam]
  set u := sol F hlam w
  have h := (mul_nonneg (mul_nonneg (le_min zero_le_one hlam.le) F.cst_pos.le)
    (sq_nonneg ‖v - u‖)).trans (F.qt_lower hlam (v - u))
  have hqu : F.qt lam u u = ⟪w, u⟫ := qt_sol F hlam w u
  have hqv : F.qt lam u v = ⟪w, v⟫ := qt_sol F hlam w v
  have hsym : F.qt lam v u = F.qt lam u v := by
    rw [F.qt_apply, F.qt_apply, F.symm, real_inner_comm]
  simp only [map_sub, ContinuousLinearMap.sub_apply] at h
  linarith

include Y in
theorem Dv_eq_qt (w : V) {lam : ℝ} (hlam : 0 < lam) :
    Y.Dv w lam = F.qt lam (sol F hlam w) (sol F hlam w) := by
  rw [Y.Dv_of_pos w hlam, qt_sol F]

include Y in
theorem antitoneOn_Dv (w : V) : AntitoneOn (Y.Dv w) (Ioi 0) := by
  intro lam hlam mu hmu hle
  have hlam' : (0 : ℝ) < lam := hlam
  have hmu' : (0 : ℝ) < mu := hmu
  have h1 := Y.variational w hlam' (sol F hmu' w)
  have h2 : Y.Dv w mu = 2 * ⟪w, sol F hmu' w⟫ - F.qt mu (sol F hmu' w) (sol F hmu' w) := by
    rw [Y.Dv_eq_qt w hmu', ← qt_sol F hmu' w (sol F hmu' w)]; ring
  have h3 : F.qt lam (sol F hmu' w) (sol F hmu' w) ≤ F.qt mu (sol F hmu' w) (sol F hmu' w) := by
    rw [F.qt_apply, F.qt_apply]
    have := real_inner_self_nonneg (x := F.ι (sol F hmu' w))
    nlinarith
  linarith

theorem bddAbove_Dv {w : V} (hw : Y.Reg w) : BddAbove (Y.Dv w '' Ioi 0) :=
  ⟨‖w‖ * (‖w‖ / Y.cW), by
    rintro _ ⟨lam, hlam, rfl⟩
    rw [Y.Dv_of_pos w hlam]
    exact (le_abs_self _).trans (Y.abs_inner_sol_le hlam hw)⟩

/-- `D_w(0⁺) = sup_{λ > 0} D_w(λ)`. -/
def D0v (w : V) : ℝ := sSup (Y.Dv w '' Ioi 0)

theorem tendsto_Dv {w : V} (hw : Y.Reg w) : Tendsto (Y.Dv w) (𝓝[>] 0) (𝓝 (Y.D0v w)) :=
  (Y.antitoneOn_Dv w).tendsto_nhdsGT (Y.bddAbove_Dv hw)

theorem Dv_one_le {w : V} (hw : Y.Reg w) : Y.Dv w 1 ≤ Y.D0v w :=
  le_csSup (Y.bddAbove_Dv hw) (mem_image_of_mem _ (Set.mem_Ioi.2 one_pos))

include Y in
theorem Dv_one_pos {w : V} (hw0 : w ≠ 0) : 0 < Y.Dv w 1 := by
  rw [Y.Dv_eq_qt w one_pos]
  set u := sol F one_pos w
  have hl := F.qt_lower one_pos u
  have hu : u ≠ 0 := by
    intro hu
    apply hw0
    refine ext_inner_right ℝ fun v => ?_
    rw [← qt_sol F one_pos w v, show sol F one_pos w = u from rfl, hu, map_zero,
      ContinuousLinearMap.zero_apply, inner_zero_left]
  have := F.cst_pos
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have : 0 < min 1 (1 : ℝ) * F.cst * ‖u‖ ^ 2 := by simp; positivity
  linarith

/-! #### The adapted basis -/

/-- `|a|² = a₀² + a₁²`, `|b|² = b₂² + b₃²`. -/
def A2 : ℝ := Y.a 0 ^ 2 + Y.a 1 ^ 2
def B2 : ℝ := Y.b 2 ^ 2 + Y.b 3 ^ 2

theorem A2_pos : 0 < Y.A2 := by
  rcases Y.ha with h | h
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; unfold A2 a; positivity
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; unfold A2 a; positivity

theorem B2_pos : 0 < Y.B2 := by
  rcases Y.hb with h | h
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; unfold B2 b; positivity
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; unfold B2 b; positivity

/-- The change of basis `T` (two rotation-scalings): `φ = T f`. -/
def T : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Y.a 0, Y.a 1, 0, 0; -Y.a 1, Y.a 0, 0, 0; 0, 0, Y.b 2, Y.b 3; 0, 0, -Y.b 3, Y.b 2]

theorem det_T : Y.T.det = Y.A2 * Y.B2 := by
  simp [T, A2, B2, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem det_T_ne_zero : Y.T.det ≠ 0 := by
  rw [det_T]; exact (mul_pos Y.A2_pos Y.B2_pos).ne'

/-- The adapted sources `φₖ = Σᵢ Tₖᵢ fᵢ`. -/
def φ (k : Fin 4) : V := ∑ i, Y.T k i • Y.fv i

/-- The pole coefficients: `φ₀ ∼ (|a|²/m₀) ρ₀`, `φ₂ ∼ (|b|²/m₁) ρ₁`. -/
def α : Fin 4 → ℝ := ![Y.A2 / Y.mass₀, 0, 0, 0]
def β : Fin 4 → ℝ := ![0, 0, Y.B2 / Y.mass₁, 0]

/-- The regular parts `ψₖ = φₖ − αₖ ρ₀ − βₖ ρ₁`. -/
def ψ (k : Fin 4) : V := Y.φ k - Y.α k • Y.ρ₀ - Y.β k • Y.ρ₁

theorem inner_φ (k : Fin 4) (v : V) : ⟪Y.φ k, v⟫ = ∑ i, Y.T k i * ⟪e i, F.γ v⟫ := by
  rw [φ, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, inner_fv]

theorem inner_φ_u₀ (k : Fin 4) : ⟪Y.φ k, Y.u₀⟫ = Y.α k * Y.mass₀ := by
  have hm := Y.mass₀_pos
  have h2 := Y.a₂
  have h3 := Y.a₃
  rw [inner_φ]
  change ∑ i, Y.T k i * Y.a i = _
  fin_cases k <;> simp [Fin.sum_univ_four, T, α, A2, h2, h3] <;> field_simp <;> ring

theorem inner_φ_u₁ (k : Fin 4) : ⟪Y.φ k, Y.u₁⟫ = Y.β k * Y.mass₁ := by
  have hm := Y.mass₁_pos
  have h0 := Y.b₀
  have h1 := Y.b₁
  rw [inner_φ]
  change ∑ i, Y.T k i * Y.b i = _
  fin_cases k <;> simp [Fin.sum_univ_four, T, β, B2, h0, h1] <;> field_simp <;> ring

theorem reg_ψ (k : Fin 4) : Y.Reg (Y.ψ k) := by
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · rw [ψ, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_φ_u₀, inner_ρ₀_u₀, inner_ρ₁_u₀]; ring
  · rw [ψ, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_φ_u₁, inner_ρ₀_u₁, inner_ρ₁_u₁]; ring
  · rw [ψ, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_φ, Y.inner_ρ₀_z hz, Y.inner_ρ₁_z hz]
    simp [Y.hZe z hz]

/-- The regular part `N(λ)ₖₗ = ⟪ψₖ, Sol_λ ψₗ⟫` (uniformly bounded). -/
def N {lam : ℝ} (hlam : 0 < lam) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun k l => ⟪Y.ψ k, sol F hlam (Y.ψ l)⟫

/-- The pole weights `d₀ = |a|⁴/m₀`, `d₂ = |b|⁴/m₁`. -/
def d₀ : ℝ := Y.A2 ^ 2 / Y.mass₀
def d₂ : ℝ := Y.B2 ^ 2 / Y.mass₁

theorem inner_φ_sol_φ {lam : ℝ} (hlam : 0 < lam) (k l : Fin 4) :
    ⟪Y.φ k, sol F hlam (Y.φ l)⟫ = Y.N hlam k l +
      lam⁻¹ * (Y.α k * Y.α l * Y.mass₀ + Y.β k * Y.β l * Y.mass₁) := by
  have hφ : ∀ j, Y.φ j = Y.ψ j + Y.α j • Y.ρ₀ + Y.β j • Y.ρ₁ := fun j => by rw [ψ]; abel
  have hsol : sol F hlam (Y.φ l) =
      sol F hlam (Y.ψ l) + Y.α l • (lam⁻¹ • Y.u₀) + Y.β l • (lam⁻¹ • Y.u₁) := by
    rw [hφ l, map_add, map_add, map_smul, map_smul, Y.sol_ρ₀ hlam, Y.sol_ρ₁ hlam]
  have r := Y.reg_ψ
  have s₀ : ⟪Y.ρ₀, sol F hlam (Y.ψ l)⟫ = 0 := by
    rw [inner_ρ₀, real_inner_comm]; exact Y.inner_ι_sol hlam Y.hq₀ (r l).1
  have s₁ : ⟪Y.ρ₁, sol F hlam (Y.ψ l)⟫ = 0 := by
    rw [inner_ρ₁, real_inner_comm]; exact Y.inner_ι_sol hlam Y.hq₁ (r l).2.1
  rw [hsol, hφ k]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [(r k).1, (r k).2.1, s₀, s₁, inner_ρ₀_u₀, inner_ρ₀_u₁, inner_ρ₁_u₀, inner_ρ₁_u₁, N,
    Matrix.of_apply]
  ring

theorem pole_matrix (lam : ℝ) :
    (Matrix.of fun k l => lam⁻¹ * (Y.α k * Y.α l * Y.mass₀ + Y.β k * Y.β l * Y.mass₁)) =
      Matrix.diagonal ![lam⁻¹ * Y.d₀, 0, lam⁻¹ * Y.d₂, 0] := by
  have h0 := Y.mass₀_pos
  have h1 := Y.mass₁_pos
  ext k l
  fin_cases k <;> fin_cases l <;> simp [α, β, d₀, d₂, Matrix.diagonal] <;> field_simp <;> simp

/-- **The adapted Gram matrix**: `T ⟪f, R⁻¹ f⟫ Tᵀ = N(λ) + λ⁻¹ diag(d₀, 0, d₂, 0)`. -/
theorem gram_eq {lam : ℝ} (hlam : 0 < lam) :
    Y.T * ntdMat4 F e hlam * Matrix.transpose Y.T =
      Y.N hlam + Matrix.diagonal ![lam⁻¹ * Y.d₀, 0, lam⁻¹ * Y.d₂, 0] := by
  rw [← Y.pole_matrix lam]
  ext k l
  rw [Matrix.add_apply, Matrix.of_apply, ← Y.inner_φ_sol_φ hlam k l]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ntdMat4_apply]
  rw [φ, φ, map_sum, sum_inner]
  simp_rw [inner_sum, map_smul, real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [fv, fv]
  ring

theorem det_gram {lam : ℝ} (hlam : 0 < lam) :
    (Y.N hlam + Matrix.diagonal ![lam⁻¹ * Y.d₀, 0, lam⁻¹ * Y.d₂, 0]).det =
      Y.T.det ^ 2 * (ntdMat4 F e hlam).det := by
  rw [← Y.gram_eq hlam, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-! #### Bounds and limits -/

/-- The uniform bound on `N(λ)`. -/
def Kn : ℝ := (∑ k, ‖Y.ψ k‖) * ((∑ k, ‖Y.ψ k‖) / Y.cW)

theorem abs_N_le {lam : ℝ} (hlam : 0 < lam) (k l : Fin 4) : |Y.N hlam k l| ≤ Y.Kn := by
  have hc := Y.cW_pos
  have hk : ‖Y.ψ k‖ ≤ ∑ j, ‖Y.ψ j‖ :=
    Finset.single_le_sum (f := fun j => ‖Y.ψ j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have hl : ‖Y.ψ l‖ ≤ ∑ j, ‖Y.ψ j‖ :=
    Finset.single_le_sum (f := fun j => ‖Y.ψ j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  refine (Y.abs_inner_sol_le hlam (Y.reg_ψ l)).trans ?_
  exact mul_le_mul hk (div_le_div_of_nonneg_right hl hc.le) (by positivity)
    ((norm_nonneg _).trans hk)

/-- `Δ(λ) = N₁₁N₃₃ − N₁₃N₃₁`, the Gram determinant of `g = ψ₁`, `h = ψ₃`. -/
def Δ (lam : ℝ) : ℝ :=
  if h : 0 < lam then Y.N h 1 1 * Y.N h 3 3 - Y.N h 1 3 * Y.N h 3 1 else 0

/-- `c(0⁺)`: the limit of the mixed entry `⟪g, Sol_λ h⟫`. -/
def c0 : ℝ := (Y.D0v (Y.ψ 1 + Y.ψ 3) - Y.D0v (Y.ψ 1) - Y.D0v (Y.ψ 3)) / 2

/-- `Δ(0⁺) = D_g(0⁺) D_h(0⁺) − c(0⁺)²`. -/
def Δ0 : ℝ := Y.D0v (Y.ψ 1) * Y.D0v (Y.ψ 3) - Y.c0 ^ 2

theorem N_symm {lam : ℝ} (hlam : 0 < lam) (k l : Fin 4) : Y.N hlam l k = Y.N hlam k l := by
  simp only [N, Matrix.of_apply]
  exact inner_sol_comm F hlam _ _

theorem N_mixed {lam : ℝ} (hlam : 0 < lam) :
    Y.N hlam 1 3 = (Y.Dv (Y.ψ 1 + Y.ψ 3) lam - Y.Dv (Y.ψ 1) lam - Y.Dv (Y.ψ 3) lam) / 2 := by
  rw [Y.Dv_of_pos _ hlam, Y.Dv_of_pos _ hlam, Y.Dv_of_pos _ hlam, map_add]
  have h := Y.N_symm hlam 1 3
  simp only [N, Matrix.of_apply] at h ⊢
  rw [inner_add_left, inner_add_right, inner_add_right, h]
  ring

theorem tendsto_N_mixed : Tendsto (fun lam => (Y.Dv (Y.ψ 1 + Y.ψ 3) lam - Y.Dv (Y.ψ 1) lam -
    Y.Dv (Y.ψ 3) lam) / 2) (𝓝[>] 0) (𝓝 Y.c0) :=
  (((Y.tendsto_Dv ((Y.reg_ψ 1).add Y (Y.reg_ψ 3))).sub (Y.tendsto_Dv (Y.reg_ψ 1))).sub
    (Y.tendsto_Dv (Y.reg_ψ 3))).div_const 2

theorem tendsto_Δ : Tendsto Y.Δ (𝓝[>] 0) (𝓝 Y.Δ0) := by
  have h := ((Y.tendsto_Dv (Y.reg_ψ 1)).mul (Y.tendsto_Dv (Y.reg_ψ 3))).sub
    (Y.tendsto_N_mixed.pow 2)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [Δ, dif_pos hlam, Y.N_symm hlam 1 3, Y.N_mixed hlam, Y.Dv_of_pos _ hlam,
    Y.Dv_of_pos _ hlam]
  simp only [N, Matrix.of_apply]
  ring

/-- The quadratic form `D_{x g + y h}(λ) = x² D_g + 2 x y c + y² D_h`. -/
theorem Dv_comb {lam : ℝ} (hlam : 0 < lam) (x y : ℝ) :
    Y.Dv (x • Y.ψ 1 + y • Y.ψ 3) lam = x ^ 2 * Y.Dv (Y.ψ 1) lam +
      2 * x * y * ((Y.Dv (Y.ψ 1 + Y.ψ 3) lam - Y.Dv (Y.ψ 1) lam - Y.Dv (Y.ψ 3) lam) / 2) +
      y ^ 2 * Y.Dv (Y.ψ 3) lam := by
  rw [← Y.N_mixed hlam, Y.Dv_of_pos _ hlam, Y.Dv_of_pos _ hlam, Y.Dv_of_pos _ hlam]
  have h := Y.N_symm hlam 1 3
  simp only [N, Matrix.of_apply] at h ⊢
  rw [map_add, map_smul, map_smul]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [h]
  ring

theorem D0v_comb (x y : ℝ) :
    Y.D0v (x • Y.ψ 1 + y • Y.ψ 3) =
      x ^ 2 * Y.D0v (Y.ψ 1) + 2 * x * y * Y.c0 + y ^ 2 * Y.D0v (Y.ψ 3) := by
  have hreg : Y.Reg (x • Y.ψ 1 + y • Y.ψ 3) := ((Y.reg_ψ 1).smul Y x).add Y ((Y.reg_ψ 3).smul Y y)
  have h1 := Y.tendsto_Dv hreg
  have h2 : Tendsto (Y.Dv (x • Y.ψ 1 + y • Y.ψ 3)) (𝓝[>] 0)
      (𝓝 (x ^ 2 * Y.D0v (Y.ψ 1) + 2 * x * y * Y.c0 + y ^ 2 * Y.D0v (Y.ψ 3))) := by
    have h := (((Y.tendsto_Dv (Y.reg_ψ 1)).const_mul (x ^ 2)).add
      (Y.tendsto_N_mixed.const_mul (2 * x * y))).add
      ((Y.tendsto_Dv (Y.reg_ψ 3)).const_mul (y ^ 2))
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [Y.Dv_comb hlam]
  exact tendsto_nhds_unique h1 h2

theorem ψ₁₃_comb (x y : ℝ) :
    x • Y.ψ 1 + y • Y.ψ 3 = adjoint F.γ (∑ i, (x * Y.T 1 i + y * Y.T 3 i) • e i) := by
  simp only [ψ, α, β, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
    Matrix.cons_val, zero_smul, sub_zero, φ, fv, map_sum, map_smul, Finset.smul_sum, smul_smul,
    ← Finset.sum_add_distrib, add_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul]

theorem comb_ne_zero (he : Orthonormal ℝ e) {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    x • Y.ψ 1 + y • Y.ψ 3 ≠ 0 := by
  rw [Y.ψ₁₃_comb]
  set c : Fin 4 → ℝ := fun i => x * Y.T 1 i + y * Y.T 3 i
  set χ := ∑ i, c i • e i
  intro h0
  obtain ⟨v, hv⟩ := F.surj χ
  have h := congrArg (fun w => ⟪w, v⟫) h0
  simp only [adjoint_inner_left, hv, inner_zero_left] at h
  have hχ : χ = 0 := inner_self_eq_zero.1 h
  have hc : ∀ i, c i = 0 := fun i => by
    have := he.inner_right_fintype c i
    rw [← show χ = ∑ i, c i • e i from rfl, hχ, inner_zero_right] at this
    exact this.symm
  have c0 := hc 0
  have c1 := hc 1
  have c2 := hc 2
  have c3 := hc 3
  simp only [c, T, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] at c0 c1 c2 c3
  simp at c0 c1 c2 c3
  have ha := Y.ha
  have hb := Y.hb
  change Y.a 0 ≠ 0 ∨ Y.a 1 ≠ 0 at ha
  change Y.b 2 ≠ 0 ∨ Y.b 3 ≠ 0 at hb
  rcases hxy with hx | hy
  · rcases ha with h | h
    · rcases c1 with h' | h' <;> [exact hx h'; exact h h']
    · rcases c0 with h' | h' <;> [exact hx h'; exact h h']
  · rcases hb with h | h
    · rcases c3 with h' | h' <;> [exact hy h'; exact h h']
    · rcases c2 with h' | h' <;> [exact hy h'; exact h h']

theorem Q_pos (he : Orthonormal ℝ e) {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 * Y.D0v (Y.ψ 1) + 2 * x * y * Y.c0 + y ^ 2 * Y.D0v (Y.ψ 3) := by
  rw [← Y.D0v_comb]
  have hreg : Y.Reg (x • Y.ψ 1 + y • Y.ψ 3) := ((Y.reg_ψ 1).smul Y x).add Y ((Y.reg_ψ 3).smul Y y)
  exact (Y.Dv_one_pos (Y.comb_ne_zero he hxy)).trans_le (Y.Dv_one_le hreg)

theorem D0v_ψ₁_pos (he : Orthonormal ℝ e) : 0 < Y.D0v (Y.ψ 1) := by
  have := Y.Q_pos he (x := 1) (y := 0) (Or.inl one_ne_zero)
  simpa using this

/-- **`Δ(0⁺) > 0`**: the limiting Neumann form is positive definite on `span(g, h)`. -/
theorem Δ0_pos (he : Orthonormal ℝ e) : 0 < Y.Δ0 := by
  have hD := Y.D0v_ψ₁_pos he
  have h := Y.Q_pos he (x := -Y.c0) (y := Y.D0v (Y.ψ 1)) (Or.inr hD.ne')
  have e1 : (-Y.c0) ^ 2 * Y.D0v (Y.ψ 1) + 2 * -Y.c0 * Y.D0v (Y.ψ 1) * Y.c0 +
      Y.D0v (Y.ψ 1) ^ 2 * Y.D0v (Y.ψ 3) = Y.D0v (Y.ψ 1) * Y.Δ0 := by rw [Δ0]; ring
  rw [e1] at h
  exact pos_of_mul_pos_right h hD.le

/-- **The 4-mode constant residue** `c₄ = m₀ m₁ / Δ(0⁺)`. -/
def constLimit4 : ℝ := Y.mass₀ * Y.mass₁ / Y.Δ0

theorem constLimit4_pos (he : Orthonormal ℝ e) : 0 < Y.constLimit4 :=
  div_pos (mul_pos Y.mass₀_pos Y.mass₁_pos) (Y.Δ0_pos he)

theorem log_constLimit4 (he : Orthonormal ℝ e) :
    Real.log Y.constLimit4 = Real.log Y.mass₀ + Real.log Y.mass₁ - Real.log Y.Δ0 := by
  rw [constLimit4, Real.log_div (mul_pos Y.mass₀_pos Y.mass₁_pos).ne' (Y.Δ0_pos he).ne',
    Real.log_mul Y.mass₀_pos.ne' Y.mass₁_pos.ne']

/-- `λ² det(gram) = λ² det N + λ d₀ X₀ + λ d₂ X₂ + d₀ d₂ Δ(λ)`; the first three terms vanish. -/
def rem (lam : ℝ) : ℝ := if h : 0 < lam then
  lam ^ 2 * (Y.N h).det + lam * Y.d₀ * ((Y.N h).updateRow 0 (Pi.single 0 1)).det +
    lam * Y.d₂ * ((Y.N h).updateRow 2 (Pi.single 2 1)).det else 0

theorem lam_sq_det_gram {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 * (Y.N hlam + Matrix.diagonal ![lam⁻¹ * Y.d₀, 0, lam⁻¹ * Y.d₂, 0]).det =
      Y.rem lam + Y.d₀ * Y.d₂ * Y.Δ lam := by
  rw [det_add_diagonal, rem, dif_pos hlam, Δ, dif_pos hlam]
  field_simp

theorem tendsto_rem : Tendsto Y.rem (𝓝[>] 0) (𝓝 0) := by
  set K := max Y.Kn 1
  set C := ((4 : ℕ).factorial : ℝ) * K ^ 4
  have hK : 0 ≤ K := le_trans zero_le_one (le_max_right _ _)
  have hb : ∀ lam (h : 0 < lam), |(Y.N h).det| ≤ C ∧
      |((Y.N h).updateRow 0 (Pi.single 0 1)).det| ≤ C ∧
      |((Y.N h).updateRow 2 (Pi.single 2 1)).det| ≤ C := by
    intro lam h
    have hN : ∀ k l, |Y.N h k l| ≤ Y.Kn := Y.abs_N_le h
    have hN' : ∀ k l, |Y.N h k l| ≤ K := fun k l => (hN k l).trans (le_max_left _ _)
    refine ⟨?_, ?_, ?_⟩
    · have := abs_det_le_of_entries hN'
      simpa [C] using this
    · have := abs_det_le_of_entries (abs_updateRow_single_le hN 0)
      simpa [C, K] using this
    · have := abs_det_le_of_entries (abs_updateRow_single_le hN 2)
      simpa [C, K] using this
  set M := C + |Y.d₀| * C + |Y.d₂| * C
  have hlim : Tendsto (fun lam : ℝ => lam * M) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun lam : ℝ => lam * M) (𝓝 0) (𝓝 (0 * M)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  filter_upwards [hI] with lam ⟨hlam, hlam1⟩
  rw [rem, dif_pos hlam, Real.norm_eq_abs]
  obtain ⟨b1, b2, b3⟩ := hb lam hlam
  have hl2 : lam ^ 2 ≤ lam := by nlinarith
  have hC : 0 ≤ C := (abs_nonneg _).trans b1
  calc |lam ^ 2 * (Y.N hlam).det + lam * Y.d₀ * ((Y.N hlam).updateRow 0 (Pi.single 0 1)).det +
        lam * Y.d₂ * ((Y.N hlam).updateRow 2 (Pi.single 2 1)).det|
      ≤ |lam ^ 2 * (Y.N hlam).det| + |lam * Y.d₀ * ((Y.N hlam).updateRow 0 (Pi.single 0 1)).det|
        + |lam * Y.d₂ * ((Y.N hlam).updateRow 2 (Pi.single 2 1)).det| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ lam * C + lam * (|Y.d₀| * C) + lam * (|Y.d₂| * C) := by
        simp only [abs_mul, abs_of_pos hlam, abs_of_pos (pow_pos hlam 2)]
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact (mul_le_mul_of_nonneg_left b1 (pow_pos hlam 2).le).trans
            (mul_le_mul_of_nonneg_right hl2 hC)
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left b2 (abs_nonneg _)) hlam.le
        · rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left b3 (abs_nonneg _)) hlam.le
    _ = lam * M := by ring

/-- **Small-`λ` asymptotics of the 4-mode constant Schur block**: `det s(λ)/λ² → m₀ m₁/Δ(0⁺)`. -/
theorem tendsto_frameSchurDet_div_sq (he : Orthonormal ℝ e) :
    Tendsto (fun x => frameSchurDet F e x / x ^ 2) (𝓝[>] 0) (𝓝 Y.constLimit4) := by
  have hm₀ := Y.mass₀_pos
  have hm₁ := Y.mass₁_pos
  have hΔ := Y.Δ0_pos he
  have hA := Y.A2_pos
  have hB := Y.B2_pos
  have hd : Y.d₀ * Y.d₂ * Y.Δ0 ≠ 0 := by
    unfold d₀ d₂; positivity
  have hL : Tendsto (fun lam => Y.rem lam + Y.d₀ * Y.d₂ * Y.Δ lam) (𝓝[>] 0)
      (𝓝 (0 + Y.d₀ * Y.d₂ * Y.Δ0)) :=
    Y.tendsto_rem.add (Y.tendsto_Δ.const_mul _)
  rw [zero_add] at hL
  have hinv := (hL.inv₀ hd).const_mul (Y.T.det ^ 2)
  have e1 : Y.T.det ^ 2 * (Y.d₀ * Y.d₂ * Y.Δ0)⁻¹ = Y.constLimit4 := by
    rw [det_T, constLimit4, d₀, d₂]
    field_simp
  rw [e1] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [← Y.lam_sq_det_gram hlam, Y.det_gram hlam]
  have h1 := frameSchurDet_mul_det_ntdMat4 F he hlam
  have hT := Y.det_T_ne_zero
  rw [show frameSchurDet F e lam = ((ntdMat4 F e hlam).det)⁻¹ from eq_inv_of_mul_eq_one_left h1]
  have hn : (ntdMat4 F e hlam).det ≠ 0 := right_ne_zero_of_mul_eq_one h1
  field_simp

end ZeroModeData4

end ArithCoh.Jorgenson.JoLu.ScalarFour
