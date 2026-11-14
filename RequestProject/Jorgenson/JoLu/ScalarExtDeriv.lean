module

public import RequestProject.Jorgenson.JoLu.ScalarExtDerivAbstract
public import RequestProject.Jorgenson.JoLu.ScalarCoercDeriv
public import RequestProject.Jorgenson.JoLu.ScalarExtIso
public import RequestProject.Jorgenson.JoLu.ScalarZeroModes
public import RequestProject.Jorgenson.Gluing.CapCutResidualIso

/-!
# R3e on `C⊥`: the trace bound `hM` of `ScalarCmpData` for the scalar fibre form

`scalarFibre_hM_of_outside` (`ScalarCoercDeriv`) reduces `hM` to the scalar fibre exterior
`X°_fib(τ) = scalarFibreOutside …`: differentiability of `R_out` and a bound on
`‖Q R_out′(λ) Q‖₁` (`Q = 1 − proj constFrame`) for all `λ > 0`, uniformly in the member. Here this
is discharged at the **matched radii** `ρ₂ = r₀`, `|τ|/ρ₁ = r₀`.

**Uniformity.** At matched radii the fibre exterior is trace-isometric to the capped exterior
(`scalarExtTraceIso`, unitary `sU τ`), for *every* `τ` and *every* cap length `L` with
`√2 capRadius L < r₀`. Composing the isometry at `(τ, L)` with the inverse of the one at
`(τ*, L)`, `τ* = refParam r₀` (fibre radii `r₀/2 < r₀`), gives
`R_out(τ)(λ) = W R_out(τ*)(λ) W⁻¹` with a unitary `W` preserving `proj constFrame`
(`fibreOutside_R_eq_conjL`). So **one** reference exterior `X°_fib(τ*)` controls all members.

**The reference exterior** (`KerClosedForm` theory of `ScalarExtDerivAbstract`):

* mass `m° = ⟪πm ·, πm ·⟫` (`outsideKerClosedForm_m_eq`);
* **Dirichlet gap**: the fibre form has a gap on `ker γ`
  (`ZeroModeData4.kerGap`: `‖ι u‖² ≤ K q(u)` when `γ u = 0`, from the Poincaré gap on the
  complement of the constants `1, i` and their nonzero traces on the cut circles; explicit `K`),
  which passes to the exterior through the gluing of the splitting
  (`KerClosedSplitting.outside_gap_of_kerGap`: glue `v` with the zero annulus element);
* **Hilbert–Schmidt**: `‖P_out(t) φ‖ ≤ ‖P_fib(t) φ‖` (`norm_P_sq_eq_split`) and
  `scalarFibreForm_poissonHS`.

Hence (`compress_deriv_R_of_gap`) `‖Q R_out′(λ) Q‖₁ ≤ (2 + K)² ‖P_fib(τ*)(1)‖_HS²` for all
`λ > 0`, and **`scalarFibre_hM`**: the field `hM` with
`M = (2 + K)² ‖P_fib(τ*)(1)‖_HS² + 2π · annDerivConst`, one `M` for all `τ`, `L`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Manifold
open Set Filter Topology
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.ExteriorIso
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarPerp
open ArithCoh.Jorgenson.JoLu.ScalarForms ArithCoh.Jorgenson.JoLu.ScalarCut
open ArithCoh.Jorgenson.JoLu.ScalarDirichlet ArithCoh.Jorgenson.JoLu.ScalarHS
open ArithCoh.Jorgenson.JoLu.ScalarCmp ArithCoh.Jorgenson.JoLu.ScalarFour
open ArithCoh.Jorgenson.JoLu.ScalarExtIso ArithCoh.Jorgenson.JoLu.ScalarCoerc

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarExtDeriv

/-! ### The gap on `ker γ` from the zero-mode data -/

section KerGap

variable {V B W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {F : ClosedForm V B W} {e : Fin 4 → B}

/-- The squared boundary values `a₀² + a₁²` of `u₀`. -/
def _root_.ArithCoh.Jorgenson.JoLu.ScalarFour.ZeroModeData4.aSq (Y : ZeroModeData4 F e) : ℝ :=
  ⟪e 0, F.γ Y.u₀⟫_ℝ ^ 2 + ⟪e 1, F.γ Y.u₀⟫_ℝ ^ 2

/-- The squared boundary values `b₂² + b₃²` of `u₁`. -/
def _root_.ArithCoh.Jorgenson.JoLu.ScalarFour.ZeroModeData4.bSq (Y : ZeroModeData4 F e) : ℝ :=
  ⟪e 2, F.γ Y.u₁⟫_ℝ ^ 2 + ⟪e 3, F.γ Y.u₁⟫_ℝ ^ 2

theorem _root_.ArithCoh.Jorgenson.JoLu.ScalarFour.ZeroModeData4.aSq_pos (Y : ZeroModeData4 F e) : 0 < Y.aSq := by
  unfold ZeroModeData4.aSq
  rcases Y.ha with h | h
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity

theorem _root_.ArithCoh.Jorgenson.JoLu.ScalarFour.ZeroModeData4.bSq_pos (Y : ZeroModeData4 F e) : 0 < Y.bSq := by
  unfold ZeroModeData4.bSq
  rcases Y.hb with h | h
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
  · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity

/-- **The explicit `ker γ` gap constant**
`K = 3 (1/κ + 2 ‖γ‖² (m₀/a² + m₁/b²)(1 + 1/κ)/c)`. -/
def _root_.ArithCoh.Jorgenson.JoLu.ScalarFour.ZeroModeData4.kerGapK (Y : ZeroModeData4 F e) : ℝ :=
  3 * (1 / Y.κ + 2 * ‖F.γ‖ ^ 2 * (Y.mass₀ / Y.aSq + Y.mass₁ / Y.bSq) * (1 + 1 / Y.κ) / F.cst)

theorem _root_.ArithCoh.Jorgenson.JoLu.ScalarFour.ZeroModeData4.kerGapK_pos (Y : ZeroModeData4 F e) : 0 < Y.kerGapK := by
  unfold ZeroModeData4.kerGapK
  have := Y.hκ
  have := Y.aSq_pos
  have := Y.bSq_pos
  have := Y.mass₀_pos
  have := Y.mass₁_pos
  have := F.cst_pos
  positivity

theorem sq_inner_le_of_norm_le_one {x y : B} (hx : ‖x‖ ≤ 1) : ⟪x, y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h := abs_real_inner_le_norm x y
  have h2 : |⟪x, y⟫_ℝ| ≤ ‖y‖ := h.trans (by
    calc ‖x‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = ‖y‖ := one_mul _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h2 2

theorem sq_add3_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

set_option maxHeartbeats 2000000 in
/-- **The gap on `ker γ`**: `‖ι u‖² ≤ K q(u, u)` whenever `γ u = 0` (no further zero modes,
`‖eᵢ‖ ≤ 1`). -/
theorem _root_.ArithCoh.Jorgenson.JoLu.ScalarFour.ZeroModeData4.kerGap (Y : ZeroModeData4 F e) (hZ : Y.Z = ∅) (he : ∀ i, ‖e i‖ ≤ 1)
    {u : V} (hu : F.γ u = 0) : ‖F.ι u‖ ^ 2 ≤ Y.kerGapK * F.q u u := by
  set m₀ := Y.mass₀
  set m₁ := Y.mass₁
  have hm₀ : 0 < m₀ := Y.mass₀_pos
  have hm₁ : 0 < m₁ := Y.mass₁_pos
  have hκ := Y.hκ
  have hc := F.cst_pos
  set α := ⟪F.ι u, F.ι Y.u₀⟫_ℝ / m₀
  set β := ⟪F.ι u, F.ι Y.u₁⟫_ℝ / m₁
  set w := u - α • Y.u₀ - β • Y.u₁ with hw
  have hm₀' : ⟪F.ι Y.u₀, F.ι Y.u₀⟫_ℝ = m₀ := real_inner_self_eq_norm_sq _
  have hm₁' : ⟪F.ι Y.u₁, F.ι Y.u₁⟫_ℝ = m₁ := real_inner_self_eq_norm_sq _
  have h01 : ⟪F.ι Y.u₁, F.ι Y.u₀⟫_ℝ = 0 := Y.h01
  have h10 : ⟪F.ι Y.u₀, F.ι Y.u₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
  have hw₀ : ⟪F.ι w, F.ι Y.u₀⟫_ℝ = 0 := by
    simp only [hw, map_sub, map_smul, inner_sub_left, real_inner_smul_left, hm₀', h01, α]
    field_simp; ring
  have hw₁ : ⟪F.ι w, F.ι Y.u₁⟫_ℝ = 0 := by
    simp only [hw, map_sub, map_smul, inner_sub_left, real_inner_smul_left, hm₁', h10, β]
    field_simp; ring
  have z₀ : ∀ v, F.q Y.u₀ v = 0 := ScalarConst.ClosedFormAux.q_eq_zero_of_self F Y.hq₀
  have z₁ : ∀ v, F.q Y.u₁ v = 0 := ScalarConst.ClosedFormAux.q_eq_zero_of_self F Y.hq₁
  have z₀' : ∀ v, F.q v Y.u₀ = 0 := fun v => by rw [F.symm]; exact z₀ v
  have z₁' : ∀ v, F.q v Y.u₁ = 0 := fun v => by rw [F.symm]; exact z₁ v
  have hqw : F.q w w = F.q u u := by
    simp only [hw, map_sub, map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, z₀, z₁, z₀', z₁', sub_zero, smul_eq_mul, mul_zero]
  have hgw : Y.κ * ‖F.ι w‖ ^ 2 ≤ F.q u u := by
    rw [← hqw]; exact Y.gap w hw₀ hw₁ (by simp [hZ])
  set q := F.q u u
  have hq0 : 0 ≤ q := F.nonneg u
  have hιw : ‖F.ι w‖ ^ 2 ≤ q / Y.κ := by rw [le_div_iff₀ hκ]; linarith
  have hw2 : ‖w‖ ^ 2 ≤ (1 + 1 / Y.κ) * q / F.cst := by
    rw [le_div_iff₀ hc]
    have h := F.closed_bound w
    rw [hqw] at h
    have : q / Y.κ = 1 / Y.κ * q := by ring
    nlinarith
  -- the trace of `w`
  have hγw : F.γ w = -(α • F.γ Y.u₀) - β • F.γ Y.u₁ := by
    simp only [hw, map_sub, map_smul, hu]; abel
  set Γ := ‖F.γ‖
  have hγn : ‖F.γ w‖ ^ 2 ≤ Γ ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (F.γ.le_opNorm w) 2
  have hcoord : ∀ i, ⟪e i, F.γ w⟫_ℝ ^ 2 ≤ ‖F.γ w‖ ^ 2 := fun i => sq_inner_le_of_norm_le_one (he i)
  have c0 : ⟪e 0, F.γ w⟫_ℝ = -(α * ⟪e 0, F.γ Y.u₀⟫_ℝ) := by
    rw [hγw, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
      Y.hb₀]; ring
  have c1 : ⟪e 1, F.γ w⟫_ℝ = -(α * ⟪e 1, F.γ Y.u₀⟫_ℝ) := by
    rw [hγw, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
      Y.hb₁]; ring
  have c2 : ⟪e 2, F.γ w⟫_ℝ = -(β * ⟪e 2, F.γ Y.u₁⟫_ℝ) := by
    rw [hγw, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
      Y.ha₂]; ring
  have c3 : ⟪e 3, F.γ w⟫_ℝ = -(β * ⟪e 3, F.γ Y.u₁⟫_ℝ) := by
    rw [hγw, inner_sub_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
      Y.ha₃]; ring
  have hα : α ^ 2 * Y.aSq ≤ 2 * ‖F.γ w‖ ^ 2 := by
    have h0 := hcoord 0
    have h1 := hcoord 1
    rw [c0] at h0
    rw [c1] at h1
    unfold ZeroModeData4.aSq
    nlinarith
  have hβ : β ^ 2 * Y.bSq ≤ 2 * ‖F.γ w‖ ^ 2 := by
    have h2 := hcoord 2
    have h3 := hcoord 3
    rw [c2] at h2
    rw [c3] at h3
    unfold ZeroModeData4.bSq
    nlinarith
  have ha := Y.aSq_pos
  have hb := Y.bSq_pos
  have hα' : α ^ 2 * m₀ ≤ 2 * ‖F.γ w‖ ^ 2 * (m₀ / Y.aSq) := by
    have : α ^ 2 * m₀ = α ^ 2 * Y.aSq * (m₀ / Y.aSq) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right hα (by positivity)
  have hβ' : β ^ 2 * m₁ ≤ 2 * ‖F.γ w‖ ^ 2 * (m₁ / Y.bSq) := by
    have : β ^ 2 * m₁ = β ^ 2 * Y.bSq * (m₁ / Y.bSq) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right hβ (by positivity)
  -- `ι u = ι w + α ι u₀ + β ι u₁`
  have hιu : F.ι u = F.ι w + α • F.ι Y.u₀ + β • F.ι Y.u₁ := by
    simp only [hw, map_sub, map_smul]; abel
  have hn : ‖F.ι u‖ ≤ ‖F.ι w‖ + |α| * ‖F.ι Y.u₀‖ + |β| * ‖F.ι Y.u₁‖ := by
    rw [hιu]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs]
    · rw [norm_smul, Real.norm_eq_abs]
  have hm₀n : ‖F.ι Y.u₀‖ ^ 2 = m₀ := rfl
  have hm₁n : ‖F.ι Y.u₁‖ ^ 2 = m₁ := rfl
  have h3 : ‖F.ι u‖ ^ 2 ≤ 3 * (‖F.ι w‖ ^ 2 + α ^ 2 * m₀ + β ^ 2 * m₁) := by
    set x := ‖F.ι w‖
    set y := |α| * ‖F.ι Y.u₀‖
    set z := |β| * ‖F.ι Y.u₁‖
    have hy : y ^ 2 = α ^ 2 * m₀ := by rw [mul_pow, sq_abs, hm₀n]
    have hz : z ^ 2 = β ^ 2 * m₁ := by rw [mul_pow, sq_abs, hm₁n]
    have hx0 : 0 ≤ x := norm_nonneg _
    have hy0 : 0 ≤ y := by positivity
    have hz0 : 0 ≤ z := by positivity
    have hsq : ‖F.ι u‖ ^ 2 ≤ (x + y + z) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [← hy, ← hz]
    exact hsq.trans (sq_add3_le x y z)
  have hfin : ‖F.γ w‖ ^ 2 ≤ Γ ^ 2 * ((1 + 1 / Y.κ) * q / F.cst) :=
    hγn.trans (mul_le_mul_of_nonneg_left hw2 (sq_nonneg _))
  have hS : 0 ≤ m₀ / Y.aSq + m₁ / Y.bSq := by positivity
  have hkey : ‖F.ι w‖ ^ 2 + α ^ 2 * m₀ + β ^ 2 * m₁ ≤
      q / Y.κ + 2 * (Γ ^ 2 * ((1 + 1 / Y.κ) * q / F.cst)) * (m₀ / Y.aSq + m₁ / Y.bSq) := by
    have := mul_le_mul_of_nonneg_right hfin (by positivity : (0 : ℝ) ≤ 2 * (m₀ / Y.aSq))
    have := mul_le_mul_of_nonneg_right hfin (by positivity : (0 : ℝ) ≤ 2 * (m₁ / Y.bSq))
    linarith
  have e : Y.kerGapK * q =
      3 * (q / Y.κ + 2 * (Γ ^ 2 * ((1 + 1 / Y.κ) * q / F.cst)) * (m₀ / Y.aSq + m₁ / Y.bSq)) := by
    unfold ZeroModeData4.kerGapK; ring
  rw [e]
  linarith

end KerGap

/-! ### The outside piece of a splitting: mass, gap, Hilbert–Schmidt -/

section Outside

variable {V B H Va : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]

/-- The mass embedding `πm` of an outside piece. -/
def outMassι (F : ClosedForm V B H) (Fa : KerClosedForm Va B) (ρa : V →L[ℝ] Va)
    (hq : ∀ u, Fa.q (ρa u) (ρa u) ≤ F.q u u) (hm : ∀ u, Fa.m (ρa u) (ρa u) ≤ ‖F.ι u‖ ^ 2) :
    OutV F Fa ρa hq hm →L[ℝ] (outM F Fa ρa hm).Hilb :=
  (outπm F Fa ρa hq hm).comp (outιV F Fa ρa hq hm)

/-- **The outside mass is an inner product**: `m°(x, y) = ⟪πm x, πm y⟫`. -/
theorem outsideKerClosedForm_m_eq (F : ClosedForm V B H) (Fa : KerClosedForm Va B)
    (ρa : V →L[ℝ] Va) (hq : ∀ u, Fa.q (ρa u) (ρa u) ≤ F.q u u)
    (hm : ∀ u, Fa.m (ρa u) (ρa u) ≤ ‖F.ι u‖ ^ 2) (x y : OutV F Fa ρa hq hm) :
    (outsideKerClosedForm F Fa ρa hq hm).m x y =
      ⟪outMassι F Fa ρa hq hm x, outMassι F Fa ρa hq hm y⟫_ℝ := rfl

variable {Vo : Type*} [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  {F : ClosedForm V B H} {Fo : KerClosedForm Vo B} {Fa : KerClosedForm Va B}

/-- **The Dirichlet gap passes to the outside piece**: glue a zero-trace outside element with the
zero annulus element. -/
theorem outside_gap_of_kerGap (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo Fa)
    {K : ℝ} (hK : 0 < K) (hgap : ∀ u, F.γ u = 0 → ‖F.ι u‖ ^ 2 ≤ K * F.q u u) :
    ∀ w, Fo.γ w = 0 → K⁻¹ * Fo.m w w ≤ Fo.q w w := by
  intro w hw
  obtain ⟨u, hu, hu0⟩ := X.glue_out w hw
  have hq := X.q_split u u
  have hm := X.m_split u u
  have hγ := X.γo u
  simp only [hu, hu0, map_zero, add_zero] at hq hm
  rw [hu] at hγ
  rw [KerClosedForm.ofClosedForm_m_apply, real_inner_self_eq_norm_sq] at hm
  have hFq : (KerClosedForm.ofClosedForm F).q u u = F.q u u := rfl
  have hFγ : (KerClosedForm.ofClosedForm F).γ u = F.γ u := rfl
  rw [hFq] at hq
  rw [hFγ, hw] at hγ
  have h := hgap u hγ.symm
  rw [hm, hq] at h
  rw [inv_mul_le_iff₀ hK]
  exact h

/-- `‖P°(t) φ‖ ≤ ‖P(t) φ‖`: the outside Poisson operator is dominated by the full one. -/
theorem norm_outside_kP_le (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo Fa)
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ι : Vo →L[ℝ] H'} (hι : ∀ u v, Fo.m u v = ⟪ι u, ι v⟫_ℝ) {t : ℝ} (ht : 0 < t) (φ : B) :
    ‖Fo.kP ι t φ‖ ≤ ‖F.P t φ‖ := by
  have h := HilbertSchmidt.norm_P_sq_eq_split X ht φ
  have h1 : ‖Fo.kP ι t φ‖ ^ 2 ≤ ‖F.P t φ‖ ^ 2 := by
    rw [h, KerClosedForm.kP_apply, ← real_inner_self_eq_norm_sq, ← hι]
    linarith [Fa.m_nonneg (Fa.E t φ)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem outside_kP_hs (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo Fa)
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ι : Vo →L[ℝ] H'} (hι : ∀ u v, Fo.m u v = ⟪ι u, ι v⟫_ℝ) {t : ℝ} (ht : 0 < t)
    (hP : IsHilbertSchmidt (F.P t)) :
    IsHilbertSchmidt (Fo.kP ι t) ∧ hsNorm (Fo.kP ι t) ≤ hsNorm (F.P t) := by
  have hle := norm_outside_kP_le X hι ht
  have h2 : hsNormSq (Fo.kP ι t) (stdBasis B) ≤ hsNormSq (F.P t) (stdBasis B) :=
    ENNReal.tsum_le_tsum fun _ =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hle _) 2)
  refine ⟨ne_top_of_le_ne_top hP h2, ?_⟩
  have h3 : (hsNormSq (Fo.kP ι t) (stdBasis B)).toReal ≤ (hsNormSq (F.P t) (stdBasis B)).toReal :=
    ENNReal.toReal_mono hP h2
  exact Real.sqrt_le_sqrt h3

/-- **The compressed outside derivative, uniformly in `λ > 0`**, from a `ker γ` gap
`‖ι u‖² ≤ K q(u)` of the full form and the HS property of its Poisson operator at `1`:
`‖Q R°′(λ) Q‖₁ ≤ (2 + K)² ‖P(1)‖_HS²` for `‖Q‖ ≤ 1`. -/
theorem outside_compress_deriv_le (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo Fa)
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
    {ι : Vo →L[ℝ] H'} (hι : ∀ u v, Fo.m u v = ⟪ι u, ι v⟫_ℝ) {K : ℝ} (hK : 0 < K)
    (hgap : ∀ u, F.γ u = 0 → ‖F.ι u‖ ^ 2 ≤ K * F.q u u) (hP : IsHilbertSchmidt (F.P 1))
    {Q : B →L[ℝ] B} (hQ : ‖Q‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ Fo.R t ∧ IsNuclear (Q * deriv Fo.R t * Q) ∧
      traceNorm (Q * deriv Fo.R t * Q) ≤ (2 + K) ^ 2 * hsNorm (F.P 1) ^ 2 := by
  obtain ⟨hPo, hle⟩ := outside_kP_hs X hι one_pos hP
  obtain ⟨h1, h2, h3⟩ := KerClosedForm.compress_deriv_R_of_gap hι (inv_pos.2 hK)
    (outside_gap_of_kerGap X hK hgap) one_pos ht hPo hQ
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [one_div, inv_inv]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsNorm_nonneg _) hle 2) (by positivity)

end Outside

/-! ### Transport along unitary conjugation -/

section Transport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem conjL_symm_conjL (U : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] E) : conjL U.symm (conjL U T) = T := by
  ext x; simp [conjL]

theorem conjL_trans (U V : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] E) :
    conjL (U.trans V) T = conjL V (conjL U T) := by
  ext x; simp [conjL]

theorem conjL_mul (U : E ≃ₗᵢ[ℝ] E) (S T : E →L[ℝ] E) : conjL U (S * T) = conjL U S * conjL U T :=
  conjL_comp U S T

theorem conjL_one_sub (U : E ≃ₗᵢ[ℝ] E) {P : E →L[ℝ] E} (hP : conjL U P = P) :
    conjL U (1 - P) = 1 - P := by
  rw [conjL_sub, hP]
  congr 1
  exact conjL_id U

/-- **Transport of the compressed derivative bound along `R_f = W R_r W⁻¹`** (`W Q W⁻¹ = Q`). -/
theorem compress_deriv_transport {Rf Rr : ℝ → E →L[ℝ] E} (W : E ≃ₗᵢ[ℝ] E) {Q : E →L[ℝ] E}
    (hQ : conjL W Q = Q) (hR : ∀ t, Rf t = conjL W (Rr t)) {t M : ℝ}
    (h : DifferentiableAt ℝ Rr t ∧ IsNuclear (Q * deriv Rr t * Q) ∧
      traceNorm (Q * deriv Rr t * Q) ≤ M) :
    DifferentiableAt ℝ Rf t ∧ IsNuclear (Q * deriv Rf t * Q) ∧
      traceNorm (Q * deriv Rf t * Q) ≤ M := by
  obtain ⟨hd, hn, hb⟩ := h
  have hf : Rf = fun s => conjL W (Rr s) := funext hR
  have hD := hasDerivAt_conjL W hd.hasDerivAt
  rw [← hf] at hD
  have e : Q * deriv Rf t * Q = conjL W (Q * deriv Rr t * Q) := by
    rw [hD.deriv, conjL_mul, conjL_mul, hQ]
  refine ⟨hD.differentiableAt, ?_, ?_⟩
  · rw [e]; exact isNuclear_conjL hn W
  · rw [e]; exact (traceNorm_conjL_le hn W).trans hb

end Transport

/-! ### The scalar fibre exterior -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

/-- The mass embedding of the scalar fibre exterior. -/
abbrev fibOutι :=
  outMassι ((scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).form
      (plumbingPartition B τ S hcharts hfirst hsecond A))
    (scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ann
    ((scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ρa
      (plumbingPartition B τ S hcharts hfirst hsecond A))
    ((scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ρa_q_le
      (plumbingPartition B τ S hcharts hfirst hsecond A))
    ((scalarFibreAnnCut B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ρa_m_le
      (plumbingPartition B τ S hcharts hfirst hsecond A))

theorem scalarFibreOutside_m_eq (x y) :
    (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).m x y =
      ⟪fibOutι B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ x,
        fibOutι B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ y⟫_ℝ := rfl

/-- The `ker γ` gap constant of the scalar fibre form (connected base). -/
def fibKerGapK [ConnectedSpace X] : ℝ :=
  (ScalarZero.fibreZeroModeData4 B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂
    (scalarFibreForm_poissonHS B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂)).kerGapK

theorem fibKerGapK_pos [ConnectedSpace X] :
    0 < fibKerGapK B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ :=
  ZeroModeData4.kerGapK_pos _

set_option maxHeartbeats 1000000 in
/-- **The `ker γ` gap of the scalar fibre form**: `‖ι u‖² ≤ K q(u)` when `γ u = 0`. -/
theorem scalarFibreForm_kerGap [ConnectedSpace X] (u)
    (hu : (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).γ u = 0) :
    ‖(scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).ι u‖ ^ 2 ≤
      fibKerGapK B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ *
        (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).q u u :=
  ZeroModeData4.kerGap _ rfl (fun i => (orthonormal_constVec4.1 i).le) hu

/-- The reference constant of a fibre exterior: `(2 + K)² ‖P_fib(1)‖_HS²`. -/
def fibOutM [ConnectedSpace X] : ℝ :=
  (2 + fibKerGapK B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) ^ 2 *
    hsNorm ((scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).P 1) ^ 2

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The compressed derivative of one fibre exterior, uniformly in `λ > 0`.** -/
theorem scalarFibreOutside_compress [ConnectedSpace X] {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R t ∧
      IsNuclear ((1 - proj constFrame) *
        deriv (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R t *
          (1 - proj constFrame)) ∧
      traceNorm ((1 - proj constFrame) *
        deriv (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R t *
          (1 - proj constFrame)) ≤ fibOutM B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ :=
  outside_compress_deriv_le (scalarFibreKerSplitting B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂)
    (scalarFibreOutside_m_eq B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂)
    (fibKerGapK_pos B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂)
    (scalarFibreForm_kerGap B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂)
    (scalarFibreForm_poissonHS B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ 1 one_pos)
    (norm_compl_proj_le constFrame_orthonormal) ht

end Fibre

/-! ### All matched fibre exteriors are conjugate to one reference exterior -/

section Matched

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

theorem conjL_sU_symm_proj (τ : Parameter) :
    conjL (sU τ).symm (proj constFrame) = proj constFrame := by
  conv_lhs => rw [← conjL_sU_proj_constFrame τ]
  exact conjL_symm_conjL _ _

/-- The unitary `W = sU τ ∘ (sU τ*)⁻¹` preserves the constant-mode projection. -/
theorem conjL_W_proj (τ τ' : Parameter) :
    conjL ((sU τ').symm.trans (sU τ)) (proj constFrame) = proj constFrame := by
  rw [conjL_trans, conjL_sU_symm_proj, conjL_sU_proj_constFrame]

include e₁ e₂ he₁ he₂ in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Two matched fibre exteriors are unitarily conjugate**: through the capped exterior at the
same cap length `L`, `R_out(τ)(t) = W R_out(τ')(t) W⁻¹`, `W = sU τ ∘ (sU τ')⁻¹`. -/
theorem fibreOutside_R_eq_conjL (L : ℝ) {r₀ : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀)
    (hr₂ : r₀ < 1 / 4) {τ τ' : Parameter} {ρ₁ ρ₂ ρ₁' ρ₂' : ℝ}
    (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
    (h₁' : 4 * ‖τ'.value‖ < ρ₁') (h₁₂' : ρ₁' < ρ₂') (h₂' : ρ₂' < 1 / 4)
    (e₂' : ρ₂ = r₀) (e₁' : ‖τ.value‖ / ρ₁ = r₀) (f₂' : ρ₂' = r₀) (f₁' : ‖τ'.value‖ / ρ₁' = r₀)
    (t : ℝ) :
    (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R t =
      conjL ((sU τ').symm.trans (sU τ))
        ((scalarFibreOutside B τ' S hcharts hfirst hsecond A h₁' h₁₂' h₂').R t) := by
  have I := scalarExtTraceIso B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁ h₁₂ h₂ hr₁ hr₂
    e₂' e₁'
  have I' := scalarExtTraceIso B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L h₁' h₁₂' h₂' hr₁ hr₂
    f₂' f₁'
  rw [I.R_eq_conjL t, I'.R_eq_conjL t, conjL_trans, conjL_symm_conjL]

/-- The reference plumbing parameter and its radii: `τ* = r₀²/2`, `ρ₁* = r₀/2`, `ρ₂* = r₀`. -/
abbrev refFibOutM [ConnectedSpace X] {r₀ : ℝ} (h0 : 0 < r₀) (hr₂ : r₀ < 1 / 4) : ℝ :=
  fibOutM B (ExteriorGap.refParam h0 hr₂) S hcharts hfirst hsecond A
    (ExteriorGap.refParam_h₁ h0 hr₂) (ExteriorGap.refParam_h₁₂ h0) hr₂

/-- **The explicit constant of `hM`**:
`M = (2 + K*)² ‖P_fib(τ*)(1)‖_HS² + 2π · annDerivConst`, with `K*` the `ker γ` gap constant of the
reference fibre form at `τ* = r₀²/2` (radii `r₀/2 < r₀`). It depends on the base data and `r₀`
only. -/
def scalarExtM [ConnectedSpace X] {r₀ : ℝ} (h0 : 0 < r₀) (hr₂ : r₀ < 1 / 4) : ℝ :=
  refFibOutM B S hcharts hfirst hsecond A h0 hr₂ + 2 * π * annDerivConst

include e₁ e₂ he₁ he₂ in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The exterior inputs of `scalarFibre_hM_of_outside` at matched radii, uniformly**: for every
`τ`, every cap length `L` with `√2 capRadius L < r₀`, and the matched radii `ρ₂ = r₀`,
`|τ|/ρ₁ = r₀`, and every `λ > 0`: `R_out` is differentiable at `λ`, `Q R_out′(λ) Q` is nuclear and
`‖Q R_out′(λ) Q‖₁ ≤ refFibOutM` (independent of `τ`, `L`, `λ`). -/
theorem scalarFibreOutside_compress_matched [ConnectedSpace X] {r₀ : ℝ} (h0 : 0 < r₀)
    (hr₂ : r₀ < 1 / 4) (τ : Parameter) {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂)
    (h₂ : ρ₂ < 1 / 4) (L : ℝ) (hr₁ : Real.sqrt 2 * capRadius L < r₀) (e₂' : ρ₂ = r₀)
    (e₁' : ‖τ.value‖ / ρ₁ = r₀) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R t ∧
      IsNuclear ((1 - proj constFrame) *
        deriv (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R t *
          (1 - proj constFrame)) ∧
      traceNorm ((1 - proj constFrame) *
        deriv (scalarFibreOutside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R t *
          (1 - proj constFrame)) ≤ refFibOutM B S hcharts hfirst hsecond A h0 hr₂ :=
  compress_deriv_transport _ (conjL_one_sub _ (conjL_W_proj _ _))
    (fibreOutside_R_eq_conjL B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂ L hr₁ hr₂ h₁ h₁₂ h₂
      (ExteriorGap.refParam_h₁ h0 hr₂) (ExteriorGap.refParam_h₁₂ h0) hr₂ e₂' e₁' rfl
      (ExteriorGap.refParam_radius h0 hr₂))
    (scalarFibreOutside_compress B _ S hcharts hfirst hsecond A _ _ _ ht)

include e₁ e₂ he₁ he₂ in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`hM` for the scalar fibre form at matched radii, with one explicit `M` for all members**:
for every `τ`, every cap length `L` with `√2 capRadius L < r₀`, matched radii `ρ₂ = r₀`,
`|τ|/ρ₁ = r₀` and `log(ρ₂/ρ₁) ≥ 1`:
`‖Q R_fib′(λ) Q‖₁ ≤ scalarExtM` for all `λ > 0` (`Q = 1 − proj constFrame`). -/
theorem scalarFibre_hM [ConnectedSpace X] {r₀ : ℝ} (h0 : 0 < r₀) (hr₂ : r₀ < 1 / 4)
    (τ : Parameter) {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
    (L : ℝ) (hr₁ : Real.sqrt 2 * capRadius L < r₀) (e₂' : ρ₂ = r₀) (e₁' : ‖τ.value‖ / ρ₁ = r₀)
    (hℓ : 1 ≤ Real.log (ρ₂ / ρ₁)) :
    ∀ lam, 0 < lam → traceNorm ((1 - proj constFrame) *
      deriv (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R lam *
        (1 - proj constFrame)) ≤ scalarExtM B S hcharts hfirst hsecond A h0 hr₂ :=
  scalarFibre_hM_of_outside B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂ hℓ
    (fun _ hlam => (scalarFibreOutside_compress_matched B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂
      h0 hr₂ τ h₁ h₁₂ h₂ L hr₁ e₂' e₁' hlam).1)
    (fun _ hlam => (scalarFibreOutside_compress_matched B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂
      h0 hr₂ τ h₁ h₁₂ h₂ L hr₁ e₂' e₁' hlam).2.1)
    (fun _ hlam => (scalarFibreOutside_compress_matched B S hcharts hfirst hsecond A e₁ e₂ he₁ he₂
      h0 hr₂ τ h₁ h₁₂ h₂ L hr₁ e₂' e₁' hlam).2.2)

end Matched

/-! ### The scalar pair: `hM` for every member with one constant -/

section Pair

open ArithCoh.Jorgenson.Degeneration.GeometricPair ArithCoh.Jorgenson.JoLu.ScalarAssembly

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀}

theorem cutData_r₀_pos (D : ScalarCutData p) : 0 < D.r₀ :=
  (mul_pos (Real.sqrt_pos.2 (by norm_num)) (capRadius_pos (D.Lcap 0))).trans (D.hr₁ 0)

/-- The `hM` constant of member `1` (depends on `X₁`'s base data and `r₀` only). -/
def cutData_hMConst₁ [ConnectedSpace X₁] (D : ScalarCutData p) : ℝ :=
  scalarExtM p.B₁ p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ (cutData_r₀_pos D) D.hr₂

/-- The `hM` constant of member `0`. -/
def cutData_hMConst₀ [ConnectedSpace X₀] (D : ScalarCutData p) : ℝ :=
  scalarExtM p.B₀ p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ (cutData_r₀_pos D) D.hr₂

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`hM` for the fibre forms of member `1`, uniformly in `m`** (matched radii,
`log(ρ₂/ρ₁) ≥ 1`). -/
theorem scalarCutData_hM₁ [ConnectedSpace X₁] (D : ScalarCutData p) (hD : MatchedRadii D)
    (hℓ : ∀ m, 1 ≤ Real.log (D.ρ₂ m / D.ρ₁ m)) :
    ∀ m lam, 0 < lam → traceNorm ((1 - proj constFrame) * deriv (D.F₁ m).R lam *
      (1 - proj constFrame)) ≤ cutData_hMConst₁ D := fun m =>
  scalarFibre_hM p.B₁ p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
    (cutData_r₀_pos D) D.hr₂ (p.τ m) (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m) (D.Lcap m) (D.hr₁ m) (hD m).1 (hD m).2
    (hℓ m)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`hM` for the fibre forms of member `0`, uniformly in `m`.** -/
theorem scalarCutData_hM₀ [ConnectedSpace X₀] (D : ScalarCutData p) (hD : MatchedRadii D)
    (hℓ : ∀ m, 1 ≤ Real.log (D.ρ₂ m / D.ρ₁ m)) :
    ∀ m lam, 0 < lam → traceNorm ((1 - proj constFrame) * deriv (D.F₀ m).R lam *
      (1 - proj constFrame)) ≤ cutData_hMConst₀ D := fun m =>
  scalarFibre_hM p.B₀ p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
    (cutData_r₀_pos D) D.hr₂ (p.τ m) (D.hρ₁ m) (D.hρ₁₂ m) (D.hρ₂ m) (D.Lcap m) (D.hr₁ m) (hD m).1 (hD m).2
    (hℓ m)

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarExtDeriv
