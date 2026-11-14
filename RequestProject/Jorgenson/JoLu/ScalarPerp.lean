module

public import RequestProject.Jorgenson.JoLu.ScalarSchurOpGate
public import RequestProject.Jorgenson.Gluing.ConvergenceTrace

/-!
# R3e on `C⊥`: comparison of the `C⊥` traces `Tr(R_⊥⁻¹ R_⊥′)` of two forms

The `C⊥` analogue of `Convergence.abs_trace_inv_comp_sub_le` / `PairComparison`. Let `e_f`, `e_c`
be orthonormal frames of the constant modes `C` of a fibre form and a capped form on the same
boundary space `B`, and `U : B ≃ₗᵢ B` a unitary carrying `e_c` to `e_f` (`U (e_c i) = e_f i`).
With `P = proj e_f`, `Q = 1 − P`, `G = perpInv e T` (`= T_⊥⁻¹ ⊕ 0`):

* `conjL_proj`: `U (proj e_c) U⁻¹ = proj e_f`;
* `trace_mul_eq_compress`: `Tr(G A) = Tr(G (Q A Q))` for any `G` with `G Q = G = Q G`;
* `perpInv_sub_eq`: the `C⊥` resolvent identity `G_f − G̃_c = G_f Q (U T_c U⁻¹ − T_f) Q G̃_c`;
* **`abs_trace_perpInv_mul_sub_le`**:
  `|Tr(G_f A_f) − Tr(G_c A_c)| ≤ ‖G_f‖ ‖Q (T_f − U T_c U⁻¹) Q‖ ‖G_c‖ ‖Q A_f Q‖₁ +
    ‖G_c‖ ‖Q (A_f − U A_c U⁻¹) Q‖₁`.

Only the **compressions to `C⊥`** of `T_f − U T_c U⁻¹` and of the derivative difference enter: the
constant-mode block (where the annulus and cap DtN maps differ at order `1/L`, and where `R(λ)⁻¹`
is not uniformly bounded as `λ → 0`) drops out.

* **`PerpComparison Ef Ec λ K M a b`**: the `C⊥` DtN comparison of two `ConstModeFrame`s at `λ`
  (`‖G_f‖, ‖G_c‖ ≤ K`, `‖Q R′_f Q‖₁ ≤ M`, `U` frame-compatible with `‖Q (R_f − U R_c U⁻¹) Q‖ ≤ a`,
  `‖Q (R′_f − U R′_c U⁻¹) Q‖₁ ≤ b`);
* **`PerpComparison.abs_perpTrace_sub_le`**: `|Tr(G_f R′_f) − Tr(G_c R′_c)| ≤ K² a M + K b`;
* `PerpComparison.of_full`: the compressed bounds from the uncompressed (spin-style) ones
  (`‖Q‖ ≤ 1`, `norm_compl_proj_le`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarPerp

open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarSchurOpGate

section Abstract

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  {ι : Type*} [Fintype ι]

/-! ### Unitary conjugation is a ring homomorphism -/

theorem conjL_mul (U : B ≃ₗᵢ[ℝ] B) (S T : B →L[ℝ] B) :
    conjL U (S * T) = conjL U S * conjL U T := conjL_comp U S T

theorem conjL_one (U : B ≃ₗᵢ[ℝ] B) : conjL U (1 : B →L[ℝ] B) = 1 := conjL_id U

theorem conjL_add (U : B ≃ₗᵢ[ℝ] B) (S T : B →L[ℝ] B) :
    conjL U (S + T) = conjL U S + conjL U T := by
  ext x; simp [conjL]

theorem conjL_sub' (U : B ≃ₗᵢ[ℝ] B) (S T : B →L[ℝ] B) :
    conjL U (S - T) = conjL U S - conjL U T := conjL_sub U S T

/-- **`U (proj e_c) U⁻¹ = proj e_f`** when `U (e_c i) = e_f i`. -/
theorem conjL_proj (U : B ≃ₗᵢ[ℝ] B) {ef ec : ι → B} (hU : ∀ i, U (ec i) = ef i) :
    conjL U (proj ec) = proj ef := by
  ext v
  simp only [conjL, ContinuousLinearMap.comp_apply, proj_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (uL U) (ec i) = ef i := hU i
  have h2 : (uLinv U) v = U.symm v := rfl
  rw [map_smul, h1, h2, ← hU i, ← LinearIsometryEquiv.inner_map_map U (ec i) (U.symm v)]
  simp

/-! ### The `C⊥` trace and the resolvent identity -/

/-- `Tr(G A) = Tr(G (Q A Q))` for `G` with `G Q = G = Q G` and nuclear `A`. -/
theorem trace_mul_eq_compress {G Q A : B →L[ℝ] B} (hGQ : G * Q = G) (hQG : Q * G = G)
    (hA : IsNuclear A) : trace (G * A) = trace (G * (Q * A * Q)) := by
  have hA' : IsNuclear (G * Q * A) := hA.comp_left _
  have h := IsNuclear.trace_comp_comm hA' Q
  have e1 : G * (Q * A * Q) = (G * Q * A).comp Q := by
    show G * (Q * A * Q) = G * Q * A * Q; simp only [mul_assoc]
  rw [e1, h]
  change trace (G * A) = trace (Q * (G * Q * A))
  rw [hGQ, ← mul_assoc, hQG]

variable {P T N T' N' : B →L[ℝ] B}

/-- **The `C⊥` resolvent identity**: for two bordered inverses `N`, `N'` with the same projection
`P`, `G − G' = G Q (T' − T) Q G'` (`G = N − P`, `G' = N' − P`). -/
theorem perpInv_sub_eq (hP : P * P = P)
    (hNM : N * ((1 - P) * T * (1 - P) + P) = 1) (hMN : ((1 - P) * T * (1 - P) + P) * N = 1)
    (hNM' : N' * ((1 - P) * T' * (1 - P) + P) = 1)
    (hMN' : ((1 - P) * T' * (1 - P) + P) * N' = 1) :
    (N - P) - (N' - P) = (N - P) * ((1 - P) * (T' - T) * (1 - P)) * (N' - P) := by
  have a1 : (N - P) * (1 - P) = N - P := G_mul_compl hP hNM hMN
  have a2 : (1 - P) * (N' - P) = N' - P := compl_mul_G hP hNM' hMN'
  have a3 : (N - P) * T * (1 - P) = 1 - P := G_R_compl hP hNM hMN
  have a4 : (1 - P) * T' * (N' - P) = 1 - P := compl_R_G hP hNM' hMN'
  have e1 : (N - P) * ((1 - P) * T' * (1 - P)) * (N' - P) = N - P := by
    calc (N - P) * ((1 - P) * T' * (1 - P)) * (N' - P)
        = (N - P) * ((1 - P) * T' * ((1 - P) * (N' - P))) := by simp only [mul_assoc]
      _ = N - P := by rw [a2, a4, a1]
  have e2 : (N - P) * ((1 - P) * T * (1 - P)) * (N' - P) = N' - P := by
    calc (N - P) * ((1 - P) * T * (1 - P)) * (N' - P)
        = ((N - P) * (1 - P)) * T * (1 - P) * (N' - P) := by simp only [mul_assoc]
      _ = N' - P := by rw [a1, a3, a2]
  have : (N - P) * ((1 - P) * (T' - T) * (1 - P)) * (N' - P) =
      (N - P) * ((1 - P) * T' * (1 - P)) * (N' - P) -
        (N - P) * ((1 - P) * T * (1 - P)) * (N' - P) := by noncomm_ring
  rw [this, e1, e2]

/-- **Comparison of the `C⊥` traces.** For frames `e_f`, `e_c` (orthonormal), a unitary `U` with
`U (e_c i) = e_f i`, invertible compressions and nuclear `A_f`, `A_c` (`Q = 1 − proj e_f`):
`|Tr(G_f A_f) − Tr(G_c A_c)| ≤ ‖G_f‖ ‖Q (T_f − U T_c U⁻¹) Q‖ ‖G_c‖ ‖Q A_f Q‖₁ +
  ‖G_c‖ ‖Q (A_f − U A_c U⁻¹) Q‖₁`. -/
theorem abs_trace_perpInv_mul_sub_le (U : B ≃ₗᵢ[ℝ] B) {ef ec : ι → B} (hef : Orthonormal ℝ ef)
    (hec : Orthonormal ℝ ec) (hU : ∀ i, U (ec i) = ef i) {Tf Tc Af Ac : B →L[ℝ] B}
    (hf : IsUnit (bordered ef Tf)) (hc : IsUnit (bordered ec Tc)) (hAf : IsNuclear Af)
    (hAc : IsNuclear Ac) :
    |trace (perpInv ef Tf * Af) - trace (perpInv ec Tc * Ac)| ≤
      ‖perpInv ef Tf‖ * ‖(1 - proj ef) * (Tf - conjL U Tc) * (1 - proj ef)‖ *
          ‖perpInv ec Tc‖ * traceNorm ((1 - proj ef) * Af * (1 - proj ef)) +
        ‖perpInv ec Tc‖ * traceNorm ((1 - proj ef) * (Af - conjL U Ac) * (1 - proj ef)) := by
  have hPf := proj_mul_proj hef
  have hPc := proj_mul_proj hec
  have hNMf := Ring.inverse_mul_cancel _ hf
  have hMNf := Ring.mul_inverse_cancel _ hf
  have hNMc := Ring.inverse_mul_cancel _ hc
  have hMNc := Ring.mul_inverse_cancel _ hc
  have hcP : conjL U (proj ec) = proj ef := conjL_proj U hU
  set P := proj ef with hPdef
  set Nf := Ring.inverse (bordered ef Tf) with hNfdef
  set Nc := Ring.inverse (bordered ec Tc) with hNcdef
  unfold bordered at hNMf hMNf hNMc hMNc
  rw [← hPdef] at hNMf hMNf
  set Q := 1 - P with hQ
  -- the conjugated capped side
  have hNM' : conjL U Nc * ((1 - P) * conjL U Tc * (1 - P) + P) = 1 := by
    have h := congrArg (conjL U) hNMc
    simpa only [conjL_mul, conjL_add, conjL_sub', conjL_one, hcP] using h
  have hMN' : ((1 - P) * conjL U Tc * (1 - P) + P) * conjL U Nc = 1 := by
    have h := congrArg (conjL U) hMNc
    simpa only [conjL_mul, conjL_add, conjL_sub', conjL_one, hcP] using h
  have hGc : conjL U (perpInv ec Tc) = conjL U Nc - P := by
    rw [perpInv, conjL_sub', hcP]
  have hGf : perpInv ef Tf = Nf - P := rfl
  set Gf := Nf - P with hGfdef
  set Gt := conjL U Nc - P with hGtdef
  set At := conjL U Ac with hAtdef
  have hAt : IsNuclear At := isNuclear_conjL hAc U
  -- traces
  have t1 : trace (perpInv ec Tc * Ac) = trace (Gt * At) := by
    have h := trace_conjL (hAc.comp_left (perpInv ec Tc)) U
    change trace (conjL U (perpInv ec Tc * Ac)) = trace (perpInv ec Tc * Ac) at h
    rw [← h, conjL_mul, hGc]
  have t2 : trace (Gf * Af) = trace (Gf * (Q * Af * Q)) :=
    trace_mul_eq_compress (G_mul_compl hPf hNMf hMNf) (compl_mul_G hPf hNMf hMNf) hAf
  have t3 : trace (Gt * At) = trace (Gt * (Q * At * Q)) :=
    trace_mul_eq_compress (G_mul_compl hPf hNM' hMN') (compl_mul_G hPf hNM' hMN') hAt
  rw [hGf, t1, t2, t3]
  have n1 : IsNuclear (Q * Af * Q) := (hAf.comp_left Q).comp_right Q
  have n2 : IsNuclear (Q * At * Q) := (hAt.comp_left Q).comp_right Q
  have h := abs_trace_comp_sub_comp_le (L₁ := Gf) (L₂ := Gt) n1 n2
  change |trace (Gf * (Q * Af * Q)) - trace (Gt * (Q * At * Q))| ≤ _ at h
  refine h.trans ?_
  -- the resolvent identity
  have hres : Gf - Gt = Gf * (Q * (conjL U Tc - Tf) * Q) * Gt :=
    perpInv_sub_eq hPf hNMf hMNf hNM' hMN'
  have hdiff : Q * Af * Q - Q * At * Q = Q * (Af - At) * Q := by noncomm_ring
  have hnorm : ‖Gf - Gt‖ ≤ ‖Gf‖ * ‖Q * (Tf - conjL U Tc) * Q‖ * ‖Gt‖ := by
    rw [hres]
    have : Q * (conjL U Tc - Tf) * Q = -(Q * (Tf - conjL U Tc) * Q) := by noncomm_ring
    rw [this]
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_neg]
  have hGt : ‖Gt‖ ≤ ‖perpInv ec Tc‖ := by
    rw [← hGc]; exact norm_conjL_le U _
  rw [hdiff]
  have e1 := norm_nonneg Gf
  have e2 := norm_nonneg (Q * (Tf - conjL U Tc) * Q)
  have e3 := traceNorm_nonneg (Q * Af * Q)
  have e4 := traceNorm_nonneg (Q * (Af - At) * Q)
  have e5 := norm_nonneg Gt
  have s1 : ‖Gf - Gt‖ * traceNorm (Q * Af * Q) ≤
      ‖Gf‖ * ‖Q * (Tf - conjL U Tc) * Q‖ * ‖perpInv ec Tc‖ * traceNorm (Q * Af * Q) :=
    mul_le_mul_of_nonneg_right (hnorm.trans (mul_le_mul_of_nonneg_left hGt (by positivity))) e3
  have s2 : ‖Gt‖ * traceNorm (Q * (Af - At) * Q) ≤
      ‖perpInv ec Tc‖ * traceNorm (Q * (Af - At) * Q) := mul_le_mul_of_nonneg_right hGt e4
  linarith

/-! ### `‖Q‖ ≤ 1` -/

/-- The complementary projection `Q = 1 − proj e` has norm `≤ 1`. -/
theorem norm_compl_proj_le {e : ι → B} (he : Orthonormal ℝ e) : ‖1 - proj e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have h0 : inner ℝ (proj e v) ((1 - proj e) v) = 0 := by
    rw [inner_proj_comm, ← ContinuousLinearMap.mul_apply, mul_sub, mul_one, proj_mul_proj he,
      sub_self, ContinuousLinearMap.zero_apply, inner_zero_right]
  have hv : proj e v + (1 - proj e) v = v := by simp
  have h := norm_add_sq_real (proj e v) ((1 - proj e) v)
  rw [hv, h0] at h
  have a := norm_nonneg ((1 - proj e) v)
  have b := norm_nonneg v
  have c := sq_nonneg ‖proj e v‖
  rw [one_mul]
  nlinarith

theorem norm_compress_le {e : ι → B} (he : Orthonormal ℝ e) (X : B →L[ℝ] B) :
    ‖(1 - proj e) * X * (1 - proj e)‖ ≤ ‖X‖ := by
  have hQ := norm_compl_proj_le he
  calc ‖(1 - proj e) * X * (1 - proj e)‖ ≤ ‖1 - proj e‖ * ‖X‖ * ‖1 - proj e‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

theorem traceNorm_compress_le {e : ι → B} (he : Orthonormal ℝ e) {X : B →L[ℝ] B}
    (hX : IsNuclear X) : traceNorm ((1 - proj e) * X * (1 - proj e)) ≤ traceNorm X := by
  have hQ := norm_compl_proj_le he
  have h1 : traceNorm ((1 - proj e) * X) ≤ ‖1 - proj e‖ * traceNorm X :=
    hX.traceNorm_comp_left_le _
  have h2 : traceNorm (((1 - proj e) * X).comp (1 - proj e)) ≤
      traceNorm ((1 - proj e) * X) * ‖1 - proj e‖ :=
    (hX.comp_left (1 - proj e)).traceNorm_comp_right_le _
  have t := traceNorm_nonneg X
  have t' := traceNorm_nonneg ((1 - proj e) * X)
  change traceNorm (((1 - proj e) * X).comp (1 - proj e)) ≤ _
  calc _ ≤ traceNorm ((1 - proj e) * X) * ‖1 - proj e‖ := h2
    _ ≤ traceNorm ((1 - proj e) * X) * 1 := mul_le_mul_of_nonneg_left hQ t'
    _ ≤ (1 * traceNorm X) * 1 := by
        gcongr; exact h1.trans (mul_le_mul_of_nonneg_right hQ t)
    _ = traceNorm X := by ring

end Abstract

/-! ### The `C⊥` comparison of two constant-mode frames -/

section Frames

variable {V B W V' W' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']
  {Ff : ClosedForm V B W} {Fc : ClosedForm V' B W'}

/-- **The `C⊥` DtN comparison at `λ`** of a fibre form and a capped form with constant-mode
frames `Ef`, `Ec` (`Q = 1 − proj Ef.e`, `G = perpInv e R(λ) = R_⊥(λ)⁻¹ ⊕ 0`):
`‖G_f‖, ‖G_c‖ ≤ K` (uniform coercivity on `C⊥`), `‖Q R′_f Q‖₁ ≤ M`, and a unitary `U` with
`U (Ec.e i) = Ef.e i` (the `X°` identification, carrying constants to constants),
`‖Q (R_f − U R_c U⁻¹) Q‖ ≤ a` and `‖Q (R′_f − U R′_c U⁻¹) Q‖₁ ≤ b`. -/
def PerpComparison (Ef : ConstModeFrame Ff) (Ec : ConstModeFrame Fc) (lam K M a b : ℝ) : Prop :=
  ‖perpInv Ef.e (Ff.R lam)‖ ≤ K ∧ ‖perpInv Ec.e (Fc.R lam)‖ ≤ K ∧
    traceNorm ((1 - proj Ef.e) * deriv Ff.R lam * (1 - proj Ef.e)) ≤ M ∧
    ∃ U : B ≃ₗᵢ[ℝ] B, (∀ i, U (Ec.e i) = Ef.e i) ∧
      ‖(1 - proj Ef.e) * (Ff.R lam - conjL U (Fc.R lam)) * (1 - proj Ef.e)‖ ≤ a ∧
      traceNorm ((1 - proj Ef.e) * (deriv Ff.R lam - conjL U (deriv Fc.R lam)) *
        (1 - proj Ef.e)) ≤ b

/-- **`|Tr(R_⊥,f⁻¹ R_⊥,f′) − Tr(R_⊥,c⁻¹ R_⊥,c′)| ≤ K² a M + K b`.** -/
theorem PerpComparison.abs_perpTrace_sub_le {Ef : ConstModeFrame Ff} {Ec : ConstModeFrame Fc}
    {lam K M a b : ℝ} (h : PerpComparison Ef Ec lam K M a b) (hlam : 0 < lam)
    (hf : IsNuclear (deriv Ff.R lam)) (hc : IsNuclear (deriv Fc.R lam)) :
    |Ef.perpTrace lam - Ec.perpTrace lam| ≤ K ^ 2 * a * M + K * b := by
  obtain ⟨hKf, hKc, hM, U, hU, ha, hb⟩ := h
  have h := abs_trace_perpInv_mul_sub_le U Ef.orthonormal Ec.orthonormal hU
    (Ef.isUnit_bordered hlam) (Ec.isUnit_bordered hlam) hf hc
  unfold ConstModeFrame.perpTrace
  refine h.trans ?_
  set gf := ‖perpInv Ef.e (Ff.R lam)‖
  set gc := ‖perpInv Ec.e (Fc.R lam)‖
  set α := ‖(1 - proj Ef.e) * (Ff.R lam - conjL U (Fc.R lam)) * (1 - proj Ef.e)‖
  set μ := traceNorm ((1 - proj Ef.e) * deriv Ff.R lam * (1 - proj Ef.e))
  set β := traceNorm ((1 - proj Ef.e) * (deriv Ff.R lam - conjL U (deriv Fc.R lam)) *
    (1 - proj Ef.e))
  have e1 : 0 ≤ gf := norm_nonneg _
  have e2 : 0 ≤ gc := norm_nonneg _
  have e3 : 0 ≤ α := norm_nonneg _
  have e4 : 0 ≤ μ := traceNorm_nonneg _
  have e5 : 0 ≤ β := traceNorm_nonneg _
  have hK0 : 0 ≤ K := e1.trans hKf
  have t1 : gf * α * gc * μ ≤ K * a * K * M :=
    mul_le_mul (mul_le_mul (mul_le_mul hKf ha e3 hK0) hKc e2 (mul_nonneg hK0 (e3.trans ha)))
      hM e4 (mul_nonneg (mul_nonneg hK0 (e3.trans ha)) hK0)
  have t2 : gc * β ≤ K * b := mul_le_mul hKc hb e5 hK0
  nlinarith

/-- **`PerpComparison` from the uncompressed (spin-style) bounds** `‖R_f − U R_c U⁻¹‖ ≤ a`,
`‖R′_f − U R′_c U⁻¹‖₁ ≤ b`, `‖R′_f‖₁ ≤ M`, since `‖Q‖ ≤ 1`. -/
theorem PerpComparison.of_full {Ef : ConstModeFrame Ff} {Ec : ConstModeFrame Fc}
    {lam K M a b : ℝ} (hf : IsNuclear (deriv Ff.R lam)) (hc : IsNuclear (deriv Fc.R lam))
    (hKf : ‖perpInv Ef.e (Ff.R lam)‖ ≤ K) (hKc : ‖perpInv Ec.e (Fc.R lam)‖ ≤ K)
    (hM : traceNorm (deriv Ff.R lam) ≤ M) (U : B ≃ₗᵢ[ℝ] B) (hU : ∀ i, U (Ec.e i) = Ef.e i)
    (ha : ‖Ff.R lam - conjL U (Fc.R lam)‖ ≤ a)
    (hb : traceNorm (deriv Ff.R lam - conjL U (deriv Fc.R lam)) ≤ b) :
    PerpComparison Ef Ec lam K M a b :=
  ⟨hKf, hKc, (traceNorm_compress_le Ef.orthonormal hf).trans hM, U, hU,
    (norm_compress_le Ef.orthonormal _).trans ha,
    (traceNorm_compress_le Ef.orthonormal (hf.sub (isNuclear_conjL hc U))).trans hb⟩

end Frames

end ArithCoh.Jorgenson.JoLu.ScalarPerp
