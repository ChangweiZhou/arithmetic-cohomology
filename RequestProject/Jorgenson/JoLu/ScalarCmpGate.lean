module

public import RequestProject.Jorgenson.JoLu.ScalarCmpDeriv
public import RequestProject.Jorgenson.JoLu.ScalarCmpGap

/-!
# R3e on `C⊥`, part 5: `FramePerpComparison` from the twist-`0` splitting

The twist-`0` port of `GluingAssembly.matched_pairComparison` (with `ScalarPerpFrame`'s
`FramePerpComparison` in place of `PairComparison`). For a fibre form `F_f` and a capped form
`F_c` on `TwoCircleTraceSpace`, a unitary `U` preserving the constants, and a **cap-pair DtN
family** `N_cp`, assume the splitting identity

  `hX : R_f(μ) − 2π annulusDtNOp 0 μ ℓ = U (R_c(μ) − N_cp(μ)) U⁻¹`   (`μ > 0`)

(fibre = outside + twist-`0` annulus; capped = outside + cap pair; outsides `U`-conjugate). Then,
at the frame `constFrame` of the four real constant modes (and its pull-back `U⁻¹ ∘ constFrame`,
which has the same projection):

* the **annulus halves** of `a` and `b` are proved here (`ScalarCmpAnnulus`, `ScalarCmpDeriv`):
  `2π ‖Q (N_ann − N_half) Q‖₁ ≤ 2π·16 (1+√(4λ)) e^{−ℓ/4} e^{−√(4λ) ℓ/2}` and the analogous
  derivative bound (`ℓ ≥ 8`);
* the **cap halves** are the hypotheses `ha`, `hb` on the local cap-pair model only
  (`capPartA T λ`, `capPartB T D λ`, the cap terms of `capPairA` and `derivDecay`);
* `‖G‖ ≤ K` from coercivity on `C⊥` (`ScalarCmpGap`), and `M` from a trace bound of `Q R_f′ Q`.

Main results:

* `deriv_sub_conjL_of_split`, `R_sub_conjL_of_split` (any `B`);
* **`framePerpComparison_of_split`**:
  `FramePerpComparison F_f F_c constFrame (U⁻¹ ∘ constFrame) λ (perpK c) M
    (capPairA ℓ T λ) (derivDecay ℓ T D λ)`;
* `ScalarCmpData F_f F_c ℓ T D c M`: the inputs for all `λ > 0` (with the unitary as data);
  **`ScalarCmpData.framePerpComparison`**.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.GluingAssembly
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarPerp

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCmp

/-! ### The cap halves of the profiles -/

/-- The cap term of `capPairA`: `2π·16 (1 + √(4μ)) e^{−T/2} e^{−√(4μ) T}`. -/
def capPartA (T μ : ℝ) : ℝ :=
  2 * π * (16 * ((1 + Real.sqrt (4 * μ)) *
    (Real.exp (-(T / 2)) * Real.exp (-(Real.sqrt (4 * μ) * T)))))

/-- The cap term of `derivDecay`: `16π (192 + 16 D) (1 + √(4μ)) e^{−T/4} e^{−√(4μ) T/2}`. -/
def capPartB (T D μ : ℝ) : ℝ :=
  16 * π * ((192 + 16 * D) * ((1 + Real.sqrt (4 * μ)) * Real.exp (-(T / 4)) *
    Real.exp (-(Real.sqrt (4 * μ) * T / 2))))

theorem capPairA_eq (ℓ T μ : ℝ) :
    capPairA ℓ T μ = 2 * π * (16 * ((1 + Real.sqrt (4 * μ)) * Real.exp (-(ℓ / 4)) *
      Real.exp (-(Real.sqrt (4 * μ) * ℓ / 2)))) + capPartA T μ := by
  unfold capPairA capPartA; ring

theorem derivDecay_eq (ℓ T D μ : ℝ) :
    derivDecay ℓ T D μ = 16 * π * (128 * ((1 + Real.sqrt (4 * μ)) * Real.exp (-(ℓ / 8)) *
      Real.exp (-(Real.sqrt (4 * μ) * ℓ / 4)))) + capPartB T D μ := by
  unfold derivDecay capPartB; ring

/-! ### The splitting identities (any boundary space) -/

section Split

variable {V H V' H' B : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

/-- The `a`-identity: `R_f − U R_c U⁻¹ = c A − U N U⁻¹`. -/
theorem R_sub_conjL_of_split (Ff : ClosedForm V B H) (Fc : ClosedForm V' B H')
    (U : B ≃ₗᵢ[ℝ] B) {A N : B →L[ℝ] B} {c : ℝ} {μ : ℝ}
    (hX : Ff.R μ - c • A = conjL U (Fc.R μ - N)) :
    Ff.R μ - conjL U (Fc.R μ) = c • A - conjL U N := by
  rw [conjL_sub] at hX
  calc Ff.R μ - conjL U (Fc.R μ) = (Ff.R μ - c • A) + c • A - conjL U (Fc.R μ) := by abel
    _ = (conjL U (Fc.R μ) - conjL U N) + c • A - conjL U (Fc.R μ) := by rw [hX]
    _ = c • A - conjL U N := by abel

/-- **The `b`-identity**: under the splitting with a differentiable cap-pair family `N`, the
inner family `A` is differentiable at `λ` and
`R_f′(λ) − U R_c′(λ) U⁻¹ = c A′(λ) − U N′(λ) U⁻¹`. -/
theorem deriv_sub_conjL_of_split (Ff : ClosedForm V B H) (Fc : ClosedForm V' B H')
    (U : B ≃ₗᵢ[ℝ] B) {A N : ℝ → B →L[ℝ] B} {c lam : ℝ} (hc : c ≠ 0) (hlam : 0 < lam)
    (hX : ∀ μ, 0 < μ → Ff.R μ - c • A μ = conjL U (Fc.R μ - N μ))
    (hN : DifferentiableAt ℝ N lam) :
    DifferentiableAt ℝ A lam ∧
      deriv Ff.R lam - conjL U (deriv Fc.R lam) = c • deriv A lam - conjL U (deriv N lam) := by
  have hX' : ∀ᶠ μ in 𝓝 lam, Ff.R μ - (fun μ => c • A μ) μ = conjL U (Fc.R μ - N μ) := by
    filter_upwards [lt_mem_nhds hlam] with μ hμ using hX μ hμ
  have hR : HasDerivAt (fun μ => Ff.R μ - conjL U (Fc.R μ - N μ))
      (deriv Ff.R lam - conjL U (deriv Fc.R lam - deriv N lam)) lam :=
    (Ff.hasDerivAt_R hlam).differentiableAt.hasDerivAt.sub
      (hasDerivAt_conjL U ((Fc.hasDerivAt_R hlam).differentiableAt.hasDerivAt.sub hN.hasDerivAt))
  have heq : (fun μ => c • A μ) =ᶠ[𝓝 lam] fun μ => Ff.R μ - conjL U (Fc.R μ - N μ) := by
    filter_upwards [hX'] with μ hμ
    rw [← hμ]; abel
  have hcA : DifferentiableAt ℝ (fun μ => c • A μ) lam :=
    hR.differentiableAt.congr_of_eventuallyEq heq
  have hA : DifferentiableAt ℝ A lam := by
    have h := hcA.const_smul c⁻¹
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun μ => ?_)
    simp [smul_smul, inv_mul_cancel₀ hc]
  refine ⟨hA, ?_⟩
  have h := ClosedForm.deriv_R_sub_conjL_eq Ff Fc U hlam hX' hcA hN
  have h2 : deriv (fun μ => c • A μ) lam = c • deriv A lam := (hA.hasDerivAt.const_smul c).deriv
  rw [h, h2]

theorem compress_smul_add (Q A H W : B →L[ℝ] B) (c : ℝ) :
    Q * (c • A - W) * Q = c • (Q * (A - H) * Q) + Q * (c • H - W) * Q := by
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel

theorem smul_sub_clm (c : ℝ) (X Y : B →L[ℝ] B) : c • (X - Y) = c • X - c • Y := smul_sub c X Y

theorem compress_sub (Q A W : B →L[ℝ] B) : Q * (A - W) * Q = Q * A * Q - Q * W * Q := by
  simp only [mul_sub, sub_mul]

theorem compress_smul_sub (Q A W : B →L[ℝ] B) (c : ℝ) :
    Q * (c • A - W) * Q = c • (Q * A * Q) - Q * W * Q := by
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

theorem norm_smul_add_le' {c : ℝ} (hc : 0 ≤ c) (X Y : B →L[ℝ] B) :
    ‖c • X + Y‖ ≤ c * ‖X‖ + ‖Y‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

end Split

/-! ### The comparison -/

section Compare

variable {V H V' H' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

theorem perpInv_symm_constFrame (U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace)
    (hU : conjL U (proj constFrame) = proj constFrame) (T : TwoCircleTraceSpace →L[ℝ]
      TwoCircleTraceSpace) :
    perpInv (fun i => U.symm (constFrame i)) T = perpInv constFrame T := by
  unfold perpInv bordered; rw [proj_symm_constFrame U hU]


theorem perpEntry_perpEntry (c : Fin 2 → Fin 2 → ℤ → ℝ) : perpEntry (perpEntry c) = perpEntry c := by
  funext i j n; simp only [perpEntry]; split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`FramePerpComparison` at `λ` from the twist-`0` splitting.** Inputs: the unitary `U`
preserving the constants, the splitting `hX` with cap-pair family `N` (differentiable at `λ`),
`C⊥`-coercivity `c` of both DtN maps at `λ`, the trace bound `M` of `Q R_f′ Q`, and the two
cap-pair bounds `ha`, `hb` (cap halves of `capPairA`, `derivDecay`); `ℓ ≥ 8`. -/
theorem framePerpComparison_of_split (Ff : ClosedForm V TwoCircleTraceSpace H)
    (Fc : ClosedForm V' TwoCircleTraceSpace H') (U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace)
    (hU : conjL U (proj constFrame) = proj constFrame)
    (N : ℝ → TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace) {ℓ T D c M lam : ℝ}
    (hℓ : 8 ≤ ℓ) (hlam : 0 < lam)
    (hX : ∀ μ, 0 < μ → Ff.R μ - (2 * π) • annulusDtNOp 0 μ ℓ = conjL U (Fc.R μ - N μ))
    (hN : DifferentiableAt ℝ N lam) (hc : 0 < c)
    (hcf : ∀ φ, proj constFrame φ = 0 → c * ‖φ‖ ^ 2 ≤ ⟪Ff.R lam φ, φ⟫_ℝ)
    (hcc : ∀ φ, proj constFrame φ = 0 → c * ‖φ‖ ^ 2 ≤ ⟪Fc.R lam φ, φ⟫_ℝ)
    (hM : traceNorm ((1 - proj constFrame) * deriv Ff.R lam * (1 - proj constFrame)) ≤ M)
    (ha : ‖(1 - proj constFrame) * ((2 * π) • modeBlockOp (halfCylEntry 0 lam) - conjL U (N lam)) *
      (1 - proj constFrame)‖ ≤ capPartA T lam)
    (hb : IsNuclear ((1 - proj constFrame) * ((2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 lam)) -
        conjL U (deriv N lam)) * (1 - proj constFrame)) ∧
      traceNorm ((1 - proj constFrame) * ((2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 lam)) -
        conjL U (deriv N lam)) * (1 - proj constFrame)) ≤ capPartB T D lam) :
    FramePerpComparison Ff Fc constFrame (fun i => U.symm (constFrame i)) lam (perpK c) M
      (capPairA ℓ T lam) (derivDecay ℓ T D lam) := by
  have hpi := Real.two_pi_pos
  set Q := (1 - proj constFrame : TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace) with hQ
  refine ⟨norm_perpInv_le_of_perp_coercive constFrame_orthonormal hc hcf, ?_, hM, U,
    fun i => by simp, ?_, ?_⟩
  · rw [perpInv_symm_constFrame U hU]
    exact norm_perpInv_le_of_perp_coercive constFrame_orthonormal hc hcc
  · -- `a`
    rw [R_sub_conjL_of_split Ff Fc U (hX lam hlam),
      compress_smul_add Q _ (modeBlockOp (halfCylEntry 0 lam)) _ (2 * π)]
    obtain ⟨hn, ht⟩ := traceNorm_compress_annulus_sub_halfCyl_le_decay hlam (by linarith : 4 ≤ ℓ)
    have h1 : 2 * π * ‖Q * (annulusDtNOp 0 lam ℓ - modeBlockOp (halfCylEntry 0 lam)) * Q‖ ≤
        2 * π * (16 * ((1 + Real.sqrt (4 * lam)) * Real.exp (-(ℓ / 4)) *
          Real.exp (-(Real.sqrt (4 * lam) * ℓ / 2)))) :=
      mul_le_mul_of_nonneg_left (hn.opNorm_le_traceNorm.trans ht) hpi.le
    rw [capPairA_eq]
    exact (norm_smul_add_le' hpi.le _ _).trans (add_le_add h1 ha)
  · -- `b`
    have hH : ∀ i j n, |perpEntry (twHalfCylDeriv 0 lam) i j n| ≤ 1 / 2 := fun i j n =>
      (abs_perp_twHalfCylDeriv_le hlam i j n).trans (by
        have := scalarInvSq_le_one n; have := scalarInvSq_nonneg n; nlinarith)
    obtain ⟨hA, hd⟩ := deriv_sub_conjL_of_split Ff Fc U (A := fun μ => annulusDtNOp 0 μ ℓ)
      (ne_of_gt hpi) hlam hX hN
    rw [hd, compress_smul_add Q _ (modeBlockOp (perpEntry (twHalfCylDeriv 0 lam))) _ (2 * π),
      compress_sub Q (deriv (fun μ => annulusDtNOp 0 μ ℓ) lam),
      compress_deriv_annulus (by linarith) hlam hA,
      compress_modeBlockOp hH,
      perpEntry_perpEntry, smul_sub_clm]
    obtain ⟨hb₁, hb₂⟩ := hb
    have hsum := summable_scalarInvSq.mul_left (9 / 2)
    have hn₁ : IsNuclear ((2 * π) • modeBlockOp (perpEntry (twEntryDeriv 0 lam ℓ)) -
        (2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 lam))) := by
      have h1 := (traceNorm_modeBlockOp_le_of_bound hsum
        (fun i j n => abs_perp_twEntryDeriv_le hlam (by linarith : (1 : ℝ) ≤ ℓ) i j n)).1
      have h2 := (traceNorm_modeBlockOp_le_of_bound (summable_scalarInvSq.mul_left (1 / 2))
        (fun i j n => abs_perp_twHalfCylDeriv_le hlam i j n)).1
      exact (h1.smul _).sub (h2.smul _)
    have h₁ := traceNorm_perp_annulusDeriv_sub_halfCyl_le hlam hℓ
    rw [derivDecay_eq]
    refine (traceNorm_add_le hn₁ hb₁).trans (add_le_add h₁ ?_)
    exact hb₂

end Compare

end ArithCoh.Jorgenson.JoLu.ScalarCmp
