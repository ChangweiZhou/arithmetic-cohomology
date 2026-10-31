import FaltingsTheorem2Andreief

/-! # T2-a: the volume of the `L²` unit ball through evaluation determinants (M17)

Faltings, *Calculus on arithmetic surfaces*, pp. 398–399 [p✓]. Let `L` have degree `r + g − 1`
with `H¹(X, L) = 0`, so that the Theorem-1 metric on `λ(RΓ(X, L)) = det Γ(X, L)` is a volume form
`vol` on `Γ(X, L)`. For general `P = (P₁, …, P_r)` the evaluation `Γ(X, L) ≅ ⊕_j L[P_j]` is an
isomorphism; by Theorem 1 (the insertion isometries of T1-iii, the metric on `O(−Θ)` of T1-Θ) it
changes volumes by an explicit factor built from `Π_{j≠k} G(P_j, P_k)` and a number `v(P) > 0`, the
norm of `λ(RΓ(L(−ΣP))) = ℂ`. With `f₁, …, f_r` an orthonormal basis this reads

  `vol = (‖det f_j(P_k)‖² · v(P) / Π_{j≠k} G(P_j, P_k)) · Leb`        (★)

on the orthonormal coordinates (`FaltingsT2VolumeData.theorem1`). `v` is normalized so that the
T2-a formula of the roadmap reads `1/V(L) = π^{−r} ∫_{X^r} v(P)⁻¹ Π_{j≠k} G(P_j, P_k) dμ^r`; in
this normalization Faltings' statement "v is bounded below by a positive constant independent of
`L` and `r`" is the hypothesis `c ≤ v P` of `faltingsT2_volume_lower`.

(★) is the output of Theorem 1 (roadmap rows T1-iii, T1-U, T1-Θ, D02, all in other lanes); it is
NOT proved here and enters as the field `theorem1` of the data structure.

Proved here, from (★) and the Andreief identity `faltingsT2_andreief`:
* `FaltingsT2VolumeData.scale_eq`: the factor in (★) is the same for every general `P`
  (it is the ratio `vol / Leb`);
* `faltingsT2_volume_eq`: `V(L) = vol{f : ∫ ‖f‖² dμ ≤ 1} = scale · π^r / r!`;
* **T2-a** `faltingsT2_volume_formula`:
  `V(L) = π^r / ∫_{X^r} 1_{general}(P) · v(P)⁻¹ Π_{j≠k} G(P_j, P_k) dμ^r`;
* `faltingsT2_volume_lower`: if `v ≥ c > 0` and `Π_{j≠k} G(P_j, P_k) ≤ B` for distinct points, then
  `V(L) ≥ c · π^r / (B · μ(X)^r)` — the reduction of Theorem 2 to the sup bound of
  `Π_{j≠k} G(P_j, P_k)` ("It is thus sufficient to show that sup(Π_{j≠k} G(P_j, P_k)) can be
  bounded by exp(εr²)", p. 399).
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped BigOperators ComplexConjugate

namespace ArithCoh.Faltings.Theorem2

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (G : X → X → ℝ)

/-- `Π_{j≠k} G(P_j, P_k)`. -/
def faltingsT2GreenProduct {r : ℕ} (P : Fin r → X) : ℝ :=
  ∏ j, ∏ k ∈ Finset.univ.erase j, G (P j) (P k)

/-- The data of p. 398 for one line bundle `L` with `H¹(X, L) = 0` and `r = h⁰(L)`: an
`L²(μ)`-orthonormal basis `φ` of `Γ(X, L)` (in a measurable unitary frame), the Theorem-1 volume
`vol` on `Γ(X, L)` in the coordinates of `φ`, the number `v(P)` attached to general `P`, and
Theorem 1's change-of-volume identity (★). -/
structure FaltingsT2VolumeData (r : ℕ) where
  φ : Fin r → X → ℂ
  memLp : ∀ j, MemLp (φ j) 2 μ
  orthonormal : FaltingsT2Orthonormal μ φ
  vol : Measure (EuclideanSpace ℂ (Fin r))
  v : (Fin r → X) → ℝ
  v_pos : ∀ P, (faltingsT2EvalMatrix φ P).det ≠ 0 → 0 < v P
  /-- (★): Theorem 1 (T1-iii, T1-Θ) at a general point `P`. -/
  theorem1 : ∀ P, (faltingsT2EvalMatrix φ P).det ≠ 0 →
    vol = ENNReal.ofReal (‖(faltingsT2EvalMatrix φ P).det‖ ^ 2 * v P /
      faltingsT2GreenProduct G P) • volume

/-- `V(L)`: the Theorem-1 volume of `{f ∈ Γ(X, L) : ∫ ‖f‖² dμ ≤ 1}`. -/
def faltingsT2Volume {r : ℕ} (S : FaltingsT2VolumeData μ G r) : ℝ :=
  (S.vol (faltingsT2L2UnitBall μ S.φ)).toReal

/-- The integrand of T2-a: `1_{general}(P) · v(P)⁻¹ Π_{j≠k} G(P_j, P_k)`. -/
def faltingsT2Integrand {r : ℕ} (S : FaltingsT2VolumeData μ G r) (P : Fin r → X) : ℝ :=
  if (faltingsT2EvalMatrix S.φ P).det ≠ 0 then faltingsT2GreenProduct G P / S.v P else 0

variable {μ G}

omit [MeasurableSpace X] in
/-- A nonvanishing evaluation determinant forces distinct points. -/
theorem faltingsT2_injective_of_det_ne_zero {r : ℕ} (φ : Fin r → X → ℂ) (P : Fin r → X)
    (h : (faltingsT2EvalMatrix φ P).det ≠ 0) : Function.Injective P := by
  intro a b hab
  by_contra hne
  exact h (Matrix.det_zero_of_column_eq hne fun i => by simp [faltingsT2EvalMatrix, hab])

omit [MeasurableSpace X] in
theorem faltingsT2GreenProduct_pos (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ} (P : Fin r → X)
    (hP : Function.Injective P) : 0 < faltingsT2GreenProduct G P :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hk =>
    hG _ _ fun h => (Finset.ne_of_mem_erase hk) (hP h).symm

/-- A general point exists: the evaluation determinant is not identically zero
(its `L²` norm is `r!`). -/
theorem FaltingsT2VolumeData.exists_general {r : ℕ} (S : FaltingsT2VolumeData μ G r) :
    ∃ P : Fin r → X, (faltingsT2EvalMatrix S.φ P).det ≠ 0 := by
  by_contra h
  push_neg at h
  have h1 := faltingsT2_andreief μ S.φ S.memLp S.orthonormal
  simp only [h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero] at h1
  exact (Nat.factorial_ne_zero r) (by exact_mod_cast h1.symm)

/-- The scale `vol / Leb`, read off at a chosen general point. -/
def FaltingsT2VolumeData.scale {r : ℕ} (S : FaltingsT2VolumeData μ G r) : ℝ :=
  ‖(faltingsT2EvalMatrix S.φ S.exists_general.choose).det‖ ^ 2 * S.v S.exists_general.choose /
    faltingsT2GreenProduct G S.exists_general.choose

theorem FaltingsT2VolumeData.scale_pos (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ}
    (S : FaltingsT2VolumeData μ G r) : 0 < S.scale := by
  have h := S.exists_general.choose_spec
  exact div_pos (mul_pos (by positivity) (S.v_pos _ h))
    (faltingsT2GreenProduct_pos hG _ (faltingsT2_injective_of_det_ne_zero _ _ h))

theorem FaltingsT2VolumeData.vol_eq {r : ℕ} (S : FaltingsT2VolumeData μ G r) :
    S.vol = ENNReal.ofReal S.scale • volume :=
  S.theorem1 _ S.exists_general.choose_spec

/-- **The factor in (★) does not depend on the general point.** -/
theorem FaltingsT2VolumeData.scale_eq (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ} (hr : 0 < r)
    (S : FaltingsT2VolumeData μ G r) (P : Fin r → X) (hP : (faltingsT2EvalMatrix S.φ P).det ≠ 0) :
    ‖(faltingsT2EvalMatrix S.φ P).det‖ ^ 2 * S.v P / faltingsT2GreenProduct G P = S.scale := by
  have h1 := S.theorem1 P hP
  rw [S.vol_eq] at h1
  have hb := congrArg (fun m : Measure (EuclideanSpace ℂ (Fin r)) =>
    m (closedBall (0 : EuclideanSpace ℂ (Fin r)) 1)) h1
  simp only [Measure.smul_apply, smul_eq_mul, faltingsT2_volume_closedBall hr] at hb
  have hpos : 0 < Real.pi ^ r / (r.factorial : ℝ) := by
    have := Real.pi_pos; positivity
  have hne : ENNReal.ofReal (Real.pi ^ r / (r.factorial : ℝ)) ≠ 0 := by
    simpa using hpos
  have hb' := (ENNReal.mul_left_inj hne ENNReal.ofReal_ne_top).mp hb
  have hq : 0 ≤ ‖(faltingsT2EvalMatrix S.φ P).det‖ ^ 2 * S.v P / faltingsT2GreenProduct G P :=
    div_nonneg (mul_nonneg (by positivity) (S.v_pos P hP).le)
      (faltingsT2GreenProduct_pos hG _ (faltingsT2_injective_of_det_ne_zero _ _ hP)).le
  exact ((ENNReal.ofReal_eq_ofReal_iff (S.scale_pos hG).le hq).mp hb').symm

/-- `V(L) = scale · π^r / r!`. -/
theorem faltingsT2_volume_eq (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ} (hr : 0 < r)
    (S : FaltingsT2VolumeData μ G r) :
    faltingsT2Volume μ G S = S.scale * (Real.pi ^ r / (r.factorial : ℝ)) := by
  have hpos : 0 < Real.pi ^ r / (r.factorial : ℝ) := by
    have := Real.pi_pos; positivity
  rw [faltingsT2Volume, S.vol_eq, Measure.smul_apply, smul_eq_mul,
    faltingsT2_volume_l2UnitBall μ S.φ S.memLp S.orthonormal hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (S.scale_pos hG).le, ENNReal.toReal_ofReal hpos.le]

/-- `‖det f_j(P_k)‖² = scale · (T2-a integrand)` at every point. -/
theorem faltingsT2_normSq_det_eq (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ} (hr : 0 < r)
    (S : FaltingsT2VolumeData μ G r) (P : Fin r → X) :
    ‖(faltingsT2EvalMatrix S.φ P).det‖ ^ 2 = S.scale * faltingsT2Integrand μ G S P := by
  unfold faltingsT2Integrand
  split_ifs with hP
  · have h := S.scale_eq hG hr P hP
    have hv := S.v_pos P hP
    have hg := faltingsT2GreenProduct_pos hG _ (faltingsT2_injective_of_det_ne_zero _ _ hP)
    rw [← h]
    field_simp
  · push_neg at hP
    rw [hP, norm_zero]; simp

/-- `∫_{X^r} (T2-a integrand) dμ^r = r! / scale`. -/
theorem faltingsT2_integral_integrand (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ} (hr : 0 < r)
    (S : FaltingsT2VolumeData μ G r) :
    (∫ P, faltingsT2Integrand μ G S P ∂(Measure.pi fun _ : Fin r => μ)) =
      (r.factorial : ℝ) / S.scale := by
  have hs := S.scale_pos hG
  have h := faltingsT2_andreief μ S.φ S.memLp S.orthonormal
  simp_rw [faltingsT2_normSq_det_eq hG hr S] at h
  rw [integral_const_mul] at h
  rw [eq_div_iff hs.ne', ← h, mul_comm]

/-- **T2-a** (pp. 398–399): `V(L) = π^r / ∫_{X^r} v(P)⁻¹ Π_{j≠k} G(P_j, P_k) dμ^r` (the integral
over general `P`), i.e. `1/V(L) = π^{−r} ∫_{X^r} v(P)⁻¹ Π_{j≠k} G(P_j, P_k) dμ^r`. -/
theorem faltingsT2_volume_formula (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ} (hr : 0 < r)
    (S : FaltingsT2VolumeData μ G r) :
    faltingsT2Volume μ G S =
      Real.pi ^ r / ∫ P, faltingsT2Integrand μ G S P ∂(Measure.pi fun _ : Fin r => μ) := by
  have hs := S.scale_pos hG
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  rw [faltingsT2_volume_eq hG hr S, faltingsT2_integral_integrand hG hr S]
  field_simp

/-- **Reduction of Theorem 2 to the sup of `Π_{j≠k} G`** (p. 399): if `v ≥ c > 0` at general
points and `Π_{j≠k} G(P_j, P_k) ≤ B` for distinct points, then
`V(L) ≥ c · π^r / (B · μ(X)^r)`. -/
theorem faltingsT2_volume_lower (hG : ∀ x y, x ≠ y → 0 < G x y) {r : ℕ} (hr : 0 < r)
    (S : FaltingsT2VolumeData μ G r) {c B : ℝ} (hc : 0 < c)
    (hv : ∀ P, (faltingsT2EvalMatrix S.φ P).det ≠ 0 → c ≤ S.v P)
    (hB : ∀ P : Fin r → X, Function.Injective P → faltingsT2GreenProduct G P ≤ B)
    (hμ : 0 < μ.real univ) :
    c * Real.pi ^ r / (B * μ.real univ ^ r) ≤ faltingsT2Volume μ G S := by
  have hpi : 0 < Real.pi ^ r := pow_pos Real.pi_pos r
  -- the integrand is bounded by `B / c`
  have hle : ∀ P, faltingsT2Integrand μ G S P ≤ B / c := by
    intro P
    unfold faltingsT2Integrand
    split_ifs with hP
    · have hvP := S.v_pos P hP
      have hinj := faltingsT2_injective_of_det_ne_zero _ _ hP
      have hg := faltingsT2GreenProduct_pos hG _ hinj
      have hBP := hB P hinj
      rw [div_le_div_iff₀ hvP hc]
      nlinarith [hv P hP]
    · obtain ⟨P₀, hP₀⟩ := S.exists_general
      have hg := faltingsT2GreenProduct_pos hG _ (faltingsT2_injective_of_det_ne_zero _ _ hP₀)
      exact div_nonneg (hg.le.trans (hB P₀ (faltingsT2_injective_of_det_ne_zero _ _ hP₀))) hc.le
  have h0 : ∀ P, 0 ≤ faltingsT2Integrand μ G S P := by
    intro P
    unfold faltingsT2Integrand
    split_ifs with hP
    · exact div_nonneg (faltingsT2GreenProduct_pos hG _
        (faltingsT2_injective_of_det_ne_zero _ _ hP)).le (S.v_pos P hP).le
    · exact le_rfl
  have hint : (∫ P, faltingsT2Integrand μ G S P ∂(Measure.pi fun _ : Fin r => μ)) ≤
      B / c * μ.real univ ^ r := by
    have := integral_mono_of_nonneg (Filter.Eventually.of_forall h0)
      (integrable_const (μ := Measure.pi fun _ : Fin r => μ) (B / c))
      (Filter.Eventually.of_forall hle)
    rw [integral_const, smul_eq_mul] at this
    have hpiu : (Measure.pi fun _ : Fin r => μ).real univ = μ.real univ ^ r := by
      rw [measureReal_def, ← Set.pi_univ, Measure.pi_pi, ENNReal.toReal_prod,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, measureReal_def]
    rw [hpiu] at this
    linarith
  have hIpos : 0 < ∫ P, faltingsT2Integrand μ G S P ∂(Measure.pi fun _ : Fin r => μ) := by
    rw [faltingsT2_integral_integrand hG hr S]
    exact div_pos (by exact_mod_cast Nat.factorial_pos r) (S.scale_pos hG)
  have hBpos : 0 < B := by
    obtain ⟨P₀, hP₀⟩ := S.exists_general
    exact (faltingsT2GreenProduct_pos hG _ (faltingsT2_injective_of_det_ne_zero _ _ hP₀)).trans_le
      (hB P₀ (faltingsT2_injective_of_det_ne_zero _ _ hP₀))
  rw [faltingsT2_volume_formula hG hr S]
  have hμr : 0 < μ.real univ ^ r := pow_pos hμ r
  rw [div_le_div_iff₀ (by positivity) hIpos]
  have : c * Real.pi ^ r * (∫ P, faltingsT2Integrand μ G S P ∂(Measure.pi fun _ : Fin r => μ)) ≤
      c * Real.pi ^ r * (B / c * μ.real univ ^ r) :=
    mul_le_mul_of_nonneg_left hint (by positivity)
  calc c * Real.pi ^ r * (∫ P, faltingsT2Integrand μ G S P ∂(Measure.pi fun _ : Fin r => μ))
      ≤ c * Real.pi ^ r * (B / c * μ.real univ ^ r) := this
    _ = Real.pi ^ r * (B * μ.real univ ^ r) := by field_simp

end ArithCoh.Faltings.Theorem2
