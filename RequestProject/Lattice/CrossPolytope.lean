module

public import Mathlib

/-!
# The complex cross-polytope bound (P.09)

Let `V = ℂ^g` with its standard Hermitian norm (coordinates with respect to an orthonormal basis
`e₁, …, e_g`), and let `p` be a second (semi)norm with `m_j = p(e_j) > 0`. With
`B₂ = {∑ |z_j|² < 1}` and `B_s = {p < 1}`, we prove
`vol B₂ ≤ (2g-1)!! · ∏ m_j² · vol B_s`, hence
`γ = ½ log (vol B₂ / vol B_s) ≤ ∑ log m_j + ½ log (2g-1)!!`.

The proof follows the manuscript: the complex cross-polytope `{∑ m_j |z_j| < 1}` lies in `B_s`
by the triangle inequality, its volume is `(2π)^g/(2g)! · ∏ m_j^{-2}`, and
`vol B₂ = π^g/g!`, with `(2g)!/(2^g g!) = (2g-1)!!`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ArithCoh

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal real-linear map `z ↦ (m_j z_j)_j`. -/
def diagScale (m : ι → ℝ) : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) :=
  LinearMap.pi (fun i => ((m i) • LinearMap.id (R := ℝ) (M := ℂ)).comp (LinearMap.proj i))

omit [Fintype ι] [DecidableEq ι] in
lemma diagScale_apply (m : ι → ℝ) (z : ι → ℂ) (i : ι) : diagScale m z i = (m i : ℂ) * z i := by
  simp [diagScale, Complex.real_smul]

omit [DecidableEq ι] in
lemma det_diagScale (m : ι → ℝ) : LinearMap.det (diagScale m) = ∏ i, m i ^ 2 := by
  unfold diagScale
  rw [LinearMap.det_pi]
  congr 1; ext i
  rw [LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex, mul_one]

omit [DecidableEq ι] in
/-- The volume of the weighted complex cross-polytope `{∑ m_j |z_j| < 1}`. -/
lemma volume_cross (m : ι → ℝ) (hm : ∀ i, 0 < m i) :
    volume {z : ι → ℂ | ∑ i, m i * ‖z i‖ < 1} =
      ENNReal.ofReal (∏ i, m i ^ 2)⁻¹ *
        ENNReal.ofReal ((Real.pi * 2) ^ Fintype.card ι / (2 * Fintype.card ι).factorial) := by
  have hdet : LinearMap.det (diagScale m) ≠ 0 := by
    rw [det_diagScale]; exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hm i).ne'
  have hset : {z : ι → ℂ | ∑ i, m i * ‖z i‖ < 1} =
      diagScale m ⁻¹' {x | ∑ i, ‖x i‖ ^ (1 : ℝ) < 1} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, diagScale_apply, Real.rpow_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    simp_rw [abs_of_pos (hm _)]
  rw [hset, Measure.addHaar_preimage_linearMap _ hdet,
    Complex.volume_sum_rpow_lt_one ι (p := 1) le_rfl, det_diagScale]
  congr 2
  · rw [abs_of_pos]; exact inv_pos.2 (Finset.prod_pos fun i _ => by have := hm i; positivity)
  · have h3 : Real.Gamma (2 / 1 + 1) = 2 := by
      rw [show (2 : ℝ) / 1 + 1 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have h4 : Real.Gamma (2 * Fintype.card ι / 1 + 1) = (2 * Fintype.card ι).factorial := by
      rw [show (2 : ℝ) * Fintype.card ι / 1 + 1 = ((2 * Fintype.card ι : ℕ) : ℝ) + 1 by
        push_cast; ring, Real.Gamma_nat_eq_factorial]
    rw [h3, h4]

omit [DecidableEq ι] in
/-- The volume of the Hermitian unit ball `{∑ |z_j|² < 1}` is `π^g / g!`. -/
lemma volume_ball2 :
    volume {z : ι → ℂ | ∑ i, ‖z i‖ ^ 2 < 1} =
      ENNReal.ofReal (Real.pi ^ Fintype.card ι / (Fintype.card ι).factorial) := by
  have := Complex.volume_sum_rpow_lt_one ι (p := 2) (by norm_num)
  simp only [Real.rpow_two] at this
  rw [this]
  congr 1
  have h3 : Real.Gamma (2 / 2 + 1) = 1 := by
    rw [show (2 : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  have h4 : Real.Gamma (2 * Fintype.card ι / 2 + 1) = (Fintype.card ι).factorial := by
    rw [show (2 : ℝ) * Fintype.card ι / 2 + 1 = ((Fintype.card ι : ℕ) : ℝ) + 1 by ring,
      Real.Gamma_nat_eq_factorial]
  rw [h3, h4, mul_one]

/-- `(2g)! = 2^g g! (2g-1)!!` for `g ≥ 1`. -/
lemma factorial_two_mul_eq (g : ℕ) (hg : 1 ≤ g) :
    ((2 * g).factorial : ℝ) = 2 ^ g * g.factorial * (2 * g - 1).doubleFactorial := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have h := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.doubleFactorial_two_mul] at h
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, h]
  push_cast; ring

/-- Triangle inequality: the weighted cross-polytope lies in the unit ball of `p`. -/
lemma cross_subset (p : Seminorm ℂ (ι → ℂ)) :
    {z : ι → ℂ | ∑ i, p (Pi.single i 1) * ‖z i‖ < 1} ⊆ {z | p z < 1} := by
  classical
  intro z hz
  simp only [Set.mem_setOf_eq] at hz ⊢
  refine lt_of_le_of_lt ?_ hz
  have hz' : z = ∑ i, z i • (Pi.single i 1 : ι → ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have key : ∀ s : Finset ι, p (∑ i ∈ s, z i • (Pi.single i 1 : ι → ℂ)) ≤
      ∑ i ∈ s, p (Pi.single i 1) * ‖z i‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (map_add_le_add p _ _).trans (add_le_add ?_ ih)
      rw [map_smul_eq_mul, mul_comm]
  conv_lhs => rw [hz']
  exact key Finset.univ

/-- **P.09 (complex cross-polytope bound, volume form).** For `g = #ι ≥ 1`, a seminorm `p` on
`ℂ^g` with `m_j = p(e_j) > 0` satisfies `vol B₂ ≤ (2g-1)!! ∏ m_j² · vol B_p`. -/
theorem cross_polytope_volume_bound (p : Seminorm ℂ (ι → ℂ))
    (hm : ∀ i, 0 < p (Pi.single i 1)) (hg : 1 ≤ Fintype.card ι) :
    volume {z : ι → ℂ | ∑ i, ‖z i‖ ^ 2 < 1} ≤
      ENNReal.ofReal ((2 * Fintype.card ι - 1).doubleFactorial * ∏ i, p (Pi.single i 1) ^ 2) *
        volume {z | p z < 1} := by
  set g := Fintype.card ι
  set m : ι → ℝ := fun i => p (Pi.single i 1)
  have hP : 0 < ∏ i, m i ^ 2 := Finset.prod_pos fun i _ => by have := hm i; positivity
  have hcross := volume_cross m hm
  calc volume {z : ι → ℂ | ∑ i, ‖z i‖ ^ 2 < 1}
      = ENNReal.ofReal ((2 * g - 1).doubleFactorial * ∏ i, m i ^ 2) *
          volume {z : ι → ℂ | ∑ i, m i * ‖z i‖ < 1} := by
        rw [volume_ball2, hcross, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [factorial_two_mul_eq g hg]
        have : (0 : ℝ) < (2 * g - 1).doubleFactorial := by
          exact_mod_cast Nat.doubleFactorial_pos _
        field_simp
        ring
    _ ≤ _ := mul_le_mul_right (measure_mono (cross_subset p)) _

/-- **P.09 (complex cross-polytope bound).** If moreover `vol B_p < ∞` (e.g. `p` is a norm), then
`γ = ½ log (vol B₂ / vol B_p) ≤ ∑_j log m_j + ½ log (2g-1)!!`. -/
theorem cross_polytope_bound (p : Seminorm ℂ (ι → ℂ))
    (hm : ∀ i, 0 < p (Pi.single i 1)) (hg : 1 ≤ Fintype.card ι)
    (hfin : volume {z : ι → ℂ | p z < 1} ≠ ⊤) :
    1 / 2 * Real.log ((volume {z : ι → ℂ | ∑ i, ‖z i‖ ^ 2 < 1}).toReal /
        (volume {z : ι → ℂ | p z < 1}).toReal) ≤
      ∑ i, Real.log (p (Pi.single i 1)) +
        1 / 2 * Real.log (2 * Fintype.card ι - 1).doubleFactorial := by
  set g := Fintype.card ι
  set m : ι → ℝ := fun i => p (Pi.single i 1)
  set K : ℝ := (2 * g - 1).doubleFactorial * ∏ i, m i ^ 2
  have hdf : (0 : ℝ) < (2 * g - 1).doubleFactorial := by exact_mod_cast Nat.doubleFactorial_pos _
  have hP : 0 < ∏ i, m i ^ 2 := Finset.prod_pos fun i _ => by have := hm i; positivity
  have hK : 0 < K := mul_pos hdf hP
  have hB2 : (volume {z : ι → ℂ | ∑ i, ‖z i‖ ^ 2 < 1}).toReal = Real.pi ^ g / g.factorial := by
    rw [volume_ball2, ENNReal.toReal_ofReal (by positivity)]
  have hB2pos : 0 < (volume {z : ι → ℂ | ∑ i, ‖z i‖ ^ 2 < 1}).toReal := by
    rw [hB2]; positivity
  have hBspos : 0 < (volume {z : ι → ℂ | p z < 1}).toReal := by
    refine ENNReal.toReal_pos ?_ hfin
    refine (lt_of_lt_of_le ?_ (measure_mono (cross_subset p))).ne'
    rw [volume_cross m hm]
    refine ENNReal.mul_pos ?_ ?_ <;> simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    · exact inv_pos.2 hP
    · positivity
  have hle : (volume {z : ι → ℂ | ∑ i, ‖z i‖ ^ 2 < 1}).toReal ≤
      K * (volume {z : ι → ℂ | p z < 1}).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      (cross_polytope_volume_bound p hm hg)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le] at this
  have hratio : (volume {z : ι → ℂ | ∑ i, ‖z i‖ ^ 2 < 1}).toReal /
      (volume {z : ι → ℂ | p z < 1}).toReal ≤ K := by
    rw [div_le_iff₀ hBspos]; exact hle
  have hlog := Real.log_le_log (div_pos hB2pos hBspos) hratio
  have hK' : Real.log K = Real.log (2 * g - 1).doubleFactorial + 2 * ∑ i, Real.log (m i) := by
    simp only [K]
    rw [Real.log_mul hdf.ne' hP.ne', Real.log_prod (fun i _ => by have := hm i; positivity)]
    simp only [Real.log_pow, Finset.mul_sum]
    push_cast; ring
  linarith

end ArithCoh
