module

public import RequestProject.Jorgenson.JoLu.ScalarSchurOpGate

/-!
# R3e, constant-mode block: small-`λ` asymptotics of `det s(λ)`

Let `F` be a closed form (`q`, `ι`, `γ`) and `e : Fin 2 → B` an orthonormal pair in its trace
space, `s(λ)` the 2×2 Schur complement of the DtN operator `R(λ)` on `C = span e`
(`ScalarSchurOpGate.ConstModeFrame.schurDet`).

**Zero-mode data** (`ZeroModeData F e`): a zero-energy vector `u₀` (`q u₀ u₀ = 0`; for the
scalar Laplacian the constant function `1`) whose boundary values `aᵢ = ⟪eᵢ, γ u₀⟫` do not both
vanish; a set `Z` of further zero-energy vectors, mass-orthogonal to `u₀` and with
`⟪eᵢ, γ z⟫ = 0` (for the realified scalar Laplacian, `Z = {i·1}`); and a **spectral gap**
(Poincaré inequality) `κ ‖ι u‖² ≤ q u u` on the mass-orthogonal complement of `u₀` and `Z`.

Main results:

* `dtnInv_eq_γ_sol`: `R(λ)⁻¹ φ = γ u`, `u` the Neumann solution of `q_λ(u, ·) = ⟪φ, γ ·⟫`;
* `schurDet_mul_det_opMat_dtnInv`: `det s(λ) · det (⟪eᵢ, R(λ)⁻¹ eⱼ⟫) = 1`;
* `lam_mul_det_eq`: `λ · det(⟪eᵢ, R(λ)⁻¹ eⱼ⟫) = D(λ)/m + λ det N(λ)`, where `m = ‖ι u₀‖²` (the
  area), `N(λ)` is the regular part (uniformly bounded under the gap) and
  `D(λ) = ⟪g, Sol_λ g⟫`, `g = γ*(a₀ e₁ − a₁ e₀)`;
* `antitoneOn_D`, `bddAbove_D`, `D_one_pos`: `D` is antitone, bounded and positive;
* **`ZeroModeData.tendsto_schurDet_div`**: `det s(λ)/λ → c = m / D(0⁺)` as `λ → 0⁺`, `c > 0`
  (`ZeroModeData.constLimit_pos`).

So `log c = log ‖ι u₀‖² − log D(0⁺)`: the log-area term of the R3e residue appears here.
-/

@[expose] public noncomputable section

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarConst

open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.JoLu.ScalarSchurOp
open ArithCoh.Jorgenson.JoLu.ScalarSchurOpGate ContinuousLinearMap

variable {V B W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

namespace ClosedFormAux

variable (F : ClosedForm V B W)

/-- A zero-energy vector is `q`-orthogonal to everything. -/
theorem q_eq_zero_of_self {u : V} (hq : F.q u u = 0) (v : V) : F.q u v = 0 := by
  set b := F.q u v
  set c := F.q v v
  have hc : 0 ≤ c := F.nonneg v
  have key : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * c := fun t => by
    have h := F.nonneg (u + t • v)
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hq, F.symm v u] at h
    change 0 ≤ 0 + t * b + t * (b + t * c) at h
    nlinarith
  have hc1 : 0 < c + 1 := by linarith
  set t := -b / (c + 1)
  have ht : t * (c + 1) = -b := by simp only [t]; field_simp
  have h4 : 0 ≤ (2 * t * b + t ^ 2 * c) * (c + 1) ^ 2 := mul_nonneg (key t) (sq_nonneg _)
  have h5 : (2 * t * b + t ^ 2 * c) * (c + 1) ^ 2 = -(b ^ 2 * (c + 2)) := by
    rw [show (2 * t * b + t ^ 2 * c) * (c + 1) ^ 2 =
      2 * b * (t * (c + 1)) * (c + 1) + (t * (c + 1)) ^ 2 * c by ring, ht]
    ring
  rw [h5] at h4
  have : b ^ 2 ≤ 0 := by nlinarith [sq_nonneg b]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg b))

/-- The Neumann solution `Sol_λ f`: `q_λ(Sol_λ f, v) = ⟪f, v⟫` for all `v`. -/
def sol {lam : ℝ} (hlam : 0 < lam) : V →L[ℝ] V :=
  ((F.toFormData lam hlam).Q.symm : V →L[ℝ] V)

theorem qt_sol {lam : ℝ} (hlam : 0 < lam) (f v : V) : F.qt lam (sol F hlam f) v = ⟪f, v⟫ := by
  have h := (F.toFormData lam hlam).inner_Q (sol F hlam f) v
  rw [sol, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem eq_sol {lam : ℝ} (hlam : 0 < lam) {f u : V} (hu : ∀ v, F.qt lam u v = ⟪f, v⟫) :
    u = sol F hlam f := by
  have hQ : (F.toFormData lam hlam).Q u = f := by
    refine ext_inner_right ℝ fun v => ?_
    rw [(F.toFormData lam hlam).inner_Q]
    exact hu v
  rw [sol, ContinuousLinearEquiv.coe_coe, ← hQ, ContinuousLinearEquiv.symm_apply_apply]

/-- `⟪f, Sol_λ g⟫ = ⟪g, Sol_λ f⟫`. -/
theorem inner_sol_comm {lam : ℝ} (hlam : 0 < lam) (f g : V) :
    ⟪f, sol F hlam g⟫ = ⟪g, sol F hlam f⟫ := by
  rw [← qt_sol F hlam f, ← qt_sol F hlam g, F.qt_apply, F.qt_apply, F.symm, real_inner_comm]

/-- **`R(λ)⁻¹ φ = γ Sol_λ (γ* φ)`.** -/
theorem dtnInv_eq_γ_sol {lam : ℝ} (hlam : 0 < lam) (φ : B) :
    (F.toFormData lam hlam).dtnInv φ = F.γ (sol F hlam (adjoint F.γ φ)) := by
  set S := F.toFormData lam hlam
  set u := sol F hlam (adjoint F.γ φ)
  have hharm : ∀ v ∈ S.V₀, S.a u v = 0 := fun v hv => by
    change F.qt lam u v = 0
    rw [qt_sol F, adjoint_inner_left]
    rw [show F.γ v = 0 from hv, inner_zero_right]
  have hu : u = S.ext (S.γ u) := S.eq_ext_of_harmonic hharm
  have hdtn : S.dtn (F.γ u) = φ := by
    refine ext_inner_right ℝ fun ψ => ?_
    rw [S.inner_dtn]
    change F.qt lam (S.ext (F.γ u)) (S.ext ψ) = _
    rw [← show u = S.ext (F.γ u) from hu, qt_sol F, adjoint_inner_left]
    congr 1
    exact S.γ_ext ψ
  rw [← hdtn, S.dtnInv_dtn]

end ClosedFormAux

/-! ### `det s · det (P R⁻¹ P) = 1` -/

section Det

variable {F : ClosedForm V B W} (E : ConstModeFrame F)

/-- The matrix `⟪eᵢ, R(λ)⁻¹ eⱼ⟫` (Neumann-to-Dirichlet on `C`). -/
def ntdMat {lam : ℝ} (hlam : 0 < lam) : Matrix (Fin 2) (Fin 2) ℝ :=
  opMat E.e (F.toFormData lam hlam).dtnInv

theorem schurMat_mul_ntdMat {lam : ℝ} (hlam : 0 < lam) :
    schurMat E.e F.R lam * ntdMat E hlam = 1 := by
  have he := E.orthonormal
  have hP := proj_mul_proj he
  have hM := E.isUnit_bordered hlam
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
  have hPS : proj E.e * (proj E.e * Rinv * proj E.e) = proj E.e * Rinv * proj E.e := by
    rw [← mul_assoc, ← mul_assoc, hP]
  have hmat : schurMat E.e F.R lam * opMat E.e (proj E.e * Rinv * proj E.e) = 1 := by
    rw [schurMat, ← opMat_mul _ _ hPS]
    exact (congrArg (opMat E.e) hsS).trans (opMat_proj he)
  have hS : opMat E.e (proj E.e * Rinv * proj E.e) = ntdMat E hlam := by
    ext i j
    simp only [ntdMat, opMat, Matrix.of_apply, ContinuousLinearMap.mul_apply, proj_e he,
      inner_e_proj he]
    rfl
  rw [← hS]
  exact hmat

theorem schurDet_mul_det_ntdMat {lam : ℝ} (hlam : 0 < lam) :
    E.schurDet lam * (ntdMat E hlam).det = 1 := by
  rw [ConstModeFrame.schurDet, ← Matrix.det_mul, schurMat_mul_ntdMat, Matrix.det_one]

theorem ntdMat_apply {lam : ℝ} (hlam : 0 < lam) (i j : Fin 2) :
    ntdMat E hlam i j =
      ⟪adjoint F.γ (E.e i), ClosedFormAux.sol F hlam (adjoint F.γ (E.e j))⟫ := by
  rw [ntdMat, opMat, Matrix.of_apply, ClosedFormAux.dtnInv_eq_γ_sol, adjoint_inner_left]

end Det

/-! ### Zero-mode data and the small-`λ` limit -/

/-- **Zero-mode data of a closed form relative to a frame `e`** (R3e, constant mode): a zero
energy vector `u₀` with nonzero boundary values in `C`, further zero-energy vectors `Z` (mass
orthogonal to `u₀`, boundary values orthogonal to `C`), and a spectral gap on the mass-orthogonal
complement of `u₀` and `Z`. -/
structure ZeroModeData (F : ClosedForm V B W) (e : Fin 2 → B) where
  u₀ : V
  hq : F.q u₀ u₀ = 0
  ha : ⟪e 0, F.γ u₀⟫ ≠ 0 ∨ ⟪e 1, F.γ u₀⟫ ≠ 0
  Z : Set V
  hZq : ∀ z ∈ Z, F.q z z = 0
  hZu : ∀ z ∈ Z, ⟪F.ι z, F.ι u₀⟫ = 0
  hZe : ∀ z ∈ Z, ∀ i, ⟪e i, F.γ z⟫ = 0
  κ : ℝ
  hκ : 0 < κ
  gap : ∀ u, ⟪F.ι u, F.ι u₀⟫ = 0 → (∀ z ∈ Z, ⟪F.ι u, F.ι z⟫ = 0) → κ * ‖F.ι u‖ ^ 2 ≤ F.q u u

namespace ZeroModeData

variable {F : ClosedForm V B W} {e : Fin 2 → B} (Y : ZeroModeData F e)

open ClosedFormAux

/-- The boundary values `aᵢ = ⟪eᵢ, γ u₀⟫`. -/
def a (i : Fin 2) : ℝ := ⟪e i, F.γ Y.u₀⟫

/-- The mass `m = ‖ι u₀‖²` (the area, for `u₀ = 1`). -/
def mass : ℝ := ‖F.ι Y.u₀‖ ^ 2

/-- `ρ = ι* ι u₀`: `⟪ρ, v⟫ = ⟪ι u₀, ι v⟫`. -/
def ρ : V := adjoint F.ι (F.ι Y.u₀)

/-- `fᵢ = γ* eᵢ`. -/
def fv (F : ClosedForm V B W) (e : Fin 2 → B) (i : Fin 2) : V := adjoint F.γ (e i)

/-- The regular parts `f'ᵢ = fᵢ − (aᵢ/m) ρ`. -/
def f' (i : Fin 2) : V := fv F e i - (Y.a i / Y.mass) • Y.ρ

/-- `g = a₀ f'₁ − a₁ f'₀`. -/
def g : V := Y.a 0 • Y.f' 1 - Y.a 1 • Y.f' 0

/-- The coercivity constant on the mass-orthogonal complement. -/
def cW : ℝ := F.cst * Y.κ / (1 + Y.κ)

theorem cW_pos : 0 < Y.cW := by
  have := F.cst_pos; have := Y.hκ; unfold cW; positivity

theorem mass_pos : 0 < Y.mass := by
  rcases (norm_nonneg (F.ι Y.u₀)).eq_or_lt with h | h
  · exfalso
    have hb := F.closed_bound Y.u₀
    rw [Y.hq, ← h] at hb
    have : ‖Y.u₀‖ ^ 2 ≤ 0 := by
      have := F.cst_pos; nlinarith [sq_nonneg ‖Y.u₀‖]
    have hu : Y.u₀ = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg Y.u₀])
    rcases Y.ha with h0 | h0 <;> exact h0 (by rw [hu, map_zero, inner_zero_right])
  · exact pow_pos h 2

theorem inner_ρ (v : V) : ⟪Y.ρ, v⟫ = ⟪F.ι Y.u₀, F.ι v⟫ := by
  rw [ρ, adjoint_inner_left]

theorem inner_f (i : Fin 2) (v : V) : ⟪fv F e i, v⟫ = ⟪e i, F.γ v⟫ := by
  rw [fv, adjoint_inner_left]

theorem inner_ρ_u₀ : ⟪Y.ρ, Y.u₀⟫ = Y.mass := by
  rw [inner_ρ, real_inner_self_eq_norm_sq]; rfl

theorem inner_f_u₀ (i : Fin 2) : ⟪fv F e i, Y.u₀⟫ = Y.a i := by rw [inner_f]; rfl

theorem inner_f'_u₀ (i : Fin 2) : ⟪Y.f' i, Y.u₀⟫ = 0 := by
  have := Y.mass_pos
  rw [f', inner_sub_left, real_inner_smul_left, inner_f_u₀, inner_ρ_u₀]
  field_simp; ring

theorem inner_f'_z (i : Fin 2) {z : V} (hz : z ∈ Y.Z) : ⟪Y.f' i, z⟫ = 0 := by
  rw [f', inner_sub_left, real_inner_smul_left, inner_f, inner_ρ, Y.hZe z hz,
    real_inner_comm, Y.hZu z hz, mul_zero, sub_zero]

/-- `Sol_λ ρ = λ⁻¹ u₀`. -/
theorem sol_ρ {lam : ℝ} (hlam : 0 < lam) : sol F hlam Y.ρ = lam⁻¹ • Y.u₀ := by
  symm
  refine eq_sol F hlam fun v => ?_
  rw [F.qt_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    q_eq_zero_of_self F Y.hq, map_smul, inner_smul_left, inner_ρ, RCLike.conj_to_real]
  field_simp
  ring

/-- Solutions with sources annihilating `u₀` and `Z` are mass-orthogonal to `u₀` and `Z`. -/
theorem inner_ι_sol {lam : ℝ} (hlam : 0 < lam) {h u : V} (hu : F.q u u = 0)
    (hh : ⟪h, u⟫ = 0) : ⟪F.ι (sol F hlam h), F.ι u⟫ = 0 := by
  have e1 := qt_sol F hlam h u
  rw [F.qt_apply, F.symm, q_eq_zero_of_self F hu, hh, zero_add] at e1
  rcases mul_eq_zero.1 e1 with h0 | h0
  · exact absurd h0 hlam.ne'
  · exact h0

/-- Coercivity on the mass-orthogonal complement. -/
theorem cW_le {u : V} (h0 : ⟪F.ι u, F.ι Y.u₀⟫ = 0) (hZ : ∀ z ∈ Y.Z, ⟪F.ι u, F.ι z⟫ = 0) :
    Y.cW * ‖u‖ ^ 2 ≤ F.q u u := by
  have hg := Y.gap u h0 hZ
  have hb := F.closed_bound u
  have hκ := Y.hκ
  have hq := F.nonneg u
  unfold cW
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [F.cst_pos]

/-- Sources annihilating `u₀` and `Z` have solutions bounded uniformly in `λ`. -/
theorem norm_sol_le {lam : ℝ} (hlam : 0 < lam) {h : V} (h0 : ⟪h, Y.u₀⟫ = 0)
    (hZ : ∀ z ∈ Y.Z, ⟪h, z⟫ = 0) : ‖sol F hlam h‖ ≤ ‖h‖ / Y.cW := by
  set w := sol F hlam h
  have hc := Y.cW_pos
  have h1 := Y.cW_le (inner_ι_sol hlam Y.hq h0)
    (fun z hz => inner_ι_sol hlam (Y.hZq z hz) (hZ z hz))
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

theorem f'_annihilates (i : Fin 2) :
    ⟪Y.f' i, Y.u₀⟫ = 0 ∧ ∀ z ∈ Y.Z, ⟪Y.f' i, z⟫ = 0 :=
  ⟨Y.inner_f'_u₀ i, fun _ hz => Y.inner_f'_z i hz⟩

theorem g_annihilates : ⟪Y.g, Y.u₀⟫ = 0 ∧ ∀ z ∈ Y.Z, ⟪Y.g, z⟫ = 0 := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [g, inner_sub_left, real_inner_smul_left, real_inner_smul_left, Y.inner_f'_u₀,
      Y.inner_f'_u₀]; ring
  · rw [g, inner_sub_left, real_inner_smul_left, real_inner_smul_left, Y.inner_f'_z 0 hz,
      Y.inner_f'_z 1 hz]; ring

/-- The regular part `N(λ)ᵢⱼ = ⟪f'ᵢ, Sol_λ f'ⱼ⟫`. -/
def N {lam : ℝ} (hlam : 0 < lam) (i j : Fin 2) : ℝ := ⟪Y.f' i, sol F hlam (Y.f' j)⟫

/-- `D(λ) = ⟪g, Sol_λ g⟫`. -/
def D (lam : ℝ) : ℝ := if h : 0 < lam then ⟪Y.g, sol F h Y.g⟫ else 0

theorem D_of_pos {lam : ℝ} (hlam : 0 < lam) : Y.D lam = ⟪Y.g, sol F hlam Y.g⟫ := dif_pos hlam

/-- `⟪fᵢ, Sol_λ fⱼ⟫ = aᵢ aⱼ / (λ m) + N(λ)ᵢⱼ`. -/
theorem inner_f_sol_f {lam : ℝ} (hlam : 0 < lam) (i j : Fin 2) :
    ⟪fv F e i, sol F hlam (fv F e j)⟫ = Y.a i * Y.a j / (lam * Y.mass) + Y.N hlam i j := by
  have hm := Y.mass_pos
  have hfi : fv F e i = Y.f' i + (Y.a i / Y.mass) • Y.ρ := by rw [f']; abel
  have hfj : fv F e j = Y.f' j + (Y.a j / Y.mass) • Y.ρ := by rw [f']; abel
  have hw : ⟪Y.ρ, sol F hlam (Y.f' j)⟫ = 0 := by
    rw [inner_ρ, real_inner_comm]; exact inner_ι_sol hlam Y.hq (Y.inner_f'_u₀ j)
  have hsol : sol F hlam (fv F e j) = sol F hlam (Y.f' j) + (Y.a j / Y.mass) • (lam⁻¹ • Y.u₀) := by
    rw [hfj, map_add, map_smul, Y.sol_ρ hlam]
  rw [hsol, hfi, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, hw, Y.inner_f'_u₀, inner_ρ_u₀, N]
  field_simp
  ring

/-- **`λ · det ⟪eᵢ, R(λ)⁻¹ eⱼ⟫ = D(λ)/m + λ det N(λ)`.** -/
theorem lam_mul_det_eq (E : ConstModeFrame F) (hE : E.e = e) {lam : ℝ} (hlam : 0 < lam) :
    lam * (ntdMat E hlam).det = Y.D lam / Y.mass +
      lam * (Y.N hlam 0 0 * Y.N hlam 1 1 - Y.N hlam 0 1 * Y.N hlam 1 0) := by
  have hm := Y.mass_pos
  have hent : ∀ i j, ntdMat E hlam i j = Y.a i * Y.a j / (lam * Y.mass) + Y.N hlam i j := by
    intro i j
    rw [ntdMat_apply, hE]
    exact Y.inner_f_sol_f hlam i j
  have hD : Y.D lam = Y.a 0 ^ 2 * Y.N hlam 1 1 + Y.a 1 ^ 2 * Y.N hlam 0 0 -
      Y.a 0 * Y.a 1 * (Y.N hlam 0 1 + Y.N hlam 1 0) := by
    rw [Y.D_of_pos hlam, g, map_sub, map_smul, map_smul]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, N]
    ring
  rw [Matrix.det_fin_two, hent, hent, hent, hent, hD]
  field_simp
  ring

/-- `|N(λ)ᵢⱼ| ≤ ‖f'ᵢ‖ ‖f'ⱼ‖ / c_W`. -/
theorem abs_N_le {lam : ℝ} (hlam : 0 < lam) (i j : Fin 2) :
    |Y.N hlam i j| ≤ ‖Y.f' i‖ * (‖Y.f' j‖ / Y.cW) := by
  rw [N]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Y.norm_sol_le hlam (Y.f'_annihilates j).1 (Y.f'_annihilates j).2) (norm_nonneg _)

/-- The variational bound `2⟪g, v⟫ − q_λ(v, v) ≤ D(λ)`. -/
theorem variational {lam : ℝ} (hlam : 0 < lam) (v : V) :
    2 * ⟪Y.g, v⟫ - F.qt lam v v ≤ Y.D lam := by
  rw [Y.D_of_pos hlam]
  set u := sol F hlam Y.g
  have h := (mul_nonneg (mul_nonneg (le_min zero_le_one hlam.le) F.cst_pos.le)
    (sq_nonneg ‖v - u‖)).trans (F.qt_lower hlam (v - u))
  have hqu : F.qt lam u u = ⟪Y.g, u⟫ := qt_sol F hlam Y.g u
  have hqv : F.qt lam u v = ⟪Y.g, v⟫ := qt_sol F hlam Y.g v
  have hsym : F.qt lam v u = F.qt lam u v := by
    rw [F.qt_apply, F.qt_apply, F.symm, real_inner_comm]
  simp only [map_sub, ContinuousLinearMap.sub_apply] at h
  linarith

theorem D_eq_qt {lam : ℝ} (hlam : 0 < lam) :
    Y.D lam = F.qt lam (sol F hlam Y.g) (sol F hlam Y.g) := by
  rw [Y.D_of_pos hlam, qt_sol F]

/-- `D` is antitone on `(0, ∞)`. -/
theorem antitoneOn_D : AntitoneOn Y.D (Ioi 0) := by
  intro lam hlam mu hmu hle
  have hlam' : (0 : ℝ) < lam := hlam
  have hmu' : (0 : ℝ) < mu := hmu
  have h1 := Y.variational hlam' (sol F hmu' Y.g)
  have h2 : Y.D mu = 2 * ⟪Y.g, sol F hmu' Y.g⟫ - F.qt mu (sol F hmu' Y.g) (sol F hmu' Y.g) := by
    rw [Y.D_eq_qt hmu', ← qt_sol F hmu' Y.g (sol F hmu' Y.g)]; ring
  have h3 : F.qt lam (sol F hmu' Y.g) (sol F hmu' Y.g) ≤
      F.qt mu (sol F hmu' Y.g) (sol F hmu' Y.g) := by
    rw [F.qt_apply, F.qt_apply]
    have := real_inner_self_nonneg (x := F.ι (sol F hmu' Y.g))
    nlinarith
  linarith

theorem D_le {lam : ℝ} (hlam : 0 < lam) : Y.D lam ≤ ‖Y.g‖ * (‖Y.g‖ / Y.cW) := by
  rw [Y.D_of_pos hlam]
  refine (real_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Y.norm_sol_le hlam Y.g_annihilates.1 Y.g_annihilates.2) (norm_nonneg _)

theorem bddAbove_D : BddAbove (Y.D '' Ioi 0) :=
  ⟨‖Y.g‖ * (‖Y.g‖ / Y.cW), by
    rintro _ ⟨lam, hlam, rfl⟩
    exact Y.D_le hlam⟩

theorem g_eq : Y.g = adjoint F.γ (Y.a 0 • e 1 - Y.a 1 • e 0) := by
  have hm := Y.mass_pos
  rw [map_sub, map_smul, map_smul, g, f', f', fv, fv, smul_sub, smul_sub, smul_smul, smul_smul]
  have : Y.a 0 * (Y.a 1 / Y.mass) = Y.a 1 * (Y.a 0 / Y.mass) := by ring
  rw [this]
  abel

theorem g_ne_zero (he : Orthonormal ℝ e) : Y.g ≠ 0 := by
  intro hg
  obtain ⟨v, hv⟩ := F.surj (Y.a 0 • e 1 - Y.a 1 • e 0)
  have h := congrArg (fun x => ⟪x, v⟫) (Y.g_eq.symm.trans hg)
  simp only [adjoint_inner_left, hv, inner_zero_left] at h
  have hφ : Y.a 0 • e 1 - Y.a 1 • e 0 = 0 := inner_self_eq_zero.1 h
  have h0 := congrArg (fun x => ⟪e 1, x⟫) hφ
  have h1 := congrArg (fun x => ⟪e 0, x⟫) hφ
  have o := orthonormal_iff_ite.mp he
  simp only [inner_sub_right, real_inner_smul_right, o, inner_zero_right] at h0 h1
  norm_num at h0 h1
  rcases Y.ha with h | h
  · exact h h0
  · exact h h1

theorem D_one_pos (he : Orthonormal ℝ e) : 0 < Y.D 1 := by
  rw [Y.D_eq_qt one_pos]
  set u := sol F one_pos Y.g
  have hl := F.qt_lower one_pos u
  have hu : u ≠ 0 := by
    intro hu
    apply Y.g_ne_zero he
    refine ext_inner_right ℝ fun v => ?_
    rw [← qt_sol F one_pos Y.g v, show sol F one_pos Y.g = u from rfl, hu, map_zero,
      ContinuousLinearMap.zero_apply, inner_zero_left]
  have := F.cst_pos
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have : 0 < min 1 (1 : ℝ) * F.cst * ‖u‖ ^ 2 := by simp; positivity
  linarith

/-- `D(0⁺) = sup_{λ > 0} D(λ)`. -/
def D0 : ℝ := sSup (Y.D '' Ioi 0)

theorem tendsto_D : Tendsto Y.D (𝓝[>] 0) (𝓝 Y.D0) :=
  Y.antitoneOn_D.tendsto_nhdsGT Y.bddAbove_D

theorem D0_pos (he : Orthonormal ℝ e) : 0 < Y.D0 :=
  (Y.D_one_pos he).trans_le (le_csSup Y.bddAbove_D (mem_image_of_mem _ (Set.mem_Ioi.2 (one_pos : (0 : ℝ) < 1))))

/-- **The constant-mode residue** `c = m / D(0⁺)`. -/
def constLimit : ℝ := Y.mass / Y.D0

theorem constLimit_pos (he : Orthonormal ℝ e) : 0 < Y.constLimit :=
  div_pos Y.mass_pos (Y.D0_pos he)

theorem log_constLimit (he : Orthonormal ℝ e) :
    Real.log Y.constLimit = Real.log Y.mass - Real.log Y.D0 :=
  Real.log_div Y.mass_pos.ne' (Y.D0_pos he).ne'

/-- `λ det N(λ) → 0` as `λ → 0⁺`. -/
theorem tendsto_lam_det_N :
    Tendsto (fun lam => if h : 0 < lam then
      lam * (Y.N h 0 0 * Y.N h 1 1 - Y.N h 0 1 * Y.N h 1 0) else 0) (𝓝[>] 0) (𝓝 0) := by
  set K := ‖Y.f' 0‖ * (‖Y.f' 0‖ / Y.cW) * (‖Y.f' 1‖ * (‖Y.f' 1‖ / Y.cW)) +
    ‖Y.f' 0‖ * (‖Y.f' 1‖ / Y.cW) * (‖Y.f' 1‖ * (‖Y.f' 0‖ / Y.cW))
  have hb : ∀ lam (h : 0 < lam),
      |Y.N h 0 0 * Y.N h 1 1 - Y.N h 0 1 * Y.N h 1 0| ≤ K := by
    intro lam h
    have a1 := Y.abs_N_le h 0 0
    have a2 := Y.abs_N_le h 1 1
    have a3 := Y.abs_N_le h 0 1
    have a4 := Y.abs_N_le h 1 0
    calc |Y.N h 0 0 * Y.N h 1 1 - Y.N h 0 1 * Y.N h 1 0|
        ≤ |Y.N h 0 0| * |Y.N h 1 1| + |Y.N h 0 1| * |Y.N h 1 0| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ K := add_le_add (mul_le_mul a1 a2 (abs_nonneg _) (le_trans (abs_nonneg _) a1))
          (mul_le_mul a3 a4 (abs_nonneg _) (le_trans (abs_nonneg _) a3))
  have hK : 0 ≤ K := le_trans (abs_nonneg _) (hb 1 one_pos)
  have hlim : Tendsto (fun lam : ℝ => lam * K) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun lam : ℝ => lam * K) (𝓝 0) (𝓝 (0 * K)) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [dif_pos hlam, Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
  exact mul_le_mul_of_nonneg_left (hb lam hlam) hlam.le

/-- **Small-`λ` asymptotics of the constant-mode Schur block**: `det s(λ)/λ → m / D(0⁺)`. -/
theorem tendsto_schurDet_div (E : ConstModeFrame F) (hE : E.e = e) :
    Tendsto (fun x => E.schurDet x / x) (𝓝[>] 0) (𝓝 Y.constLimit) := by
  have he : Orthonormal ℝ e := hE ▸ E.orthonormal
  have hm := Y.mass_pos
  have hD0 := Y.D0_pos he
  have hL : Tendsto (fun lam => Y.D lam / Y.mass + (if h : 0 < lam then
      lam * (Y.N h 0 0 * Y.N h 1 1 - Y.N h 0 1 * Y.N h 1 0) else 0)) (𝓝[>] 0)
      (𝓝 (Y.D0 / Y.mass + 0)) :=
    (Y.tendsto_D.div_const _).add Y.tendsto_lam_det_N
  rw [add_zero] at hL
  have hinv := hL.inv₀ (div_pos hD0 hm).ne'
  rw [inv_div] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [dif_pos hlam, ← Y.lam_mul_det_eq E hE hlam]
  have h1 := schurDet_mul_det_ntdMat E hlam
  rw [show E.schurDet lam = ((ntdMat E hlam).det)⁻¹ from eq_inv_of_mul_eq_one_left h1,
    mul_inv, div_eq_mul_inv, mul_comm]

end ZeroModeData

end ArithCoh.Jorgenson.JoLu.ScalarConst
