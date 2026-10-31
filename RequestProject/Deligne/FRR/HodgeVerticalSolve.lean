import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic

/-! # The vertical split at one fibre: integral solvability of `M z = m b` (worker wF2)

FRR row `FaltingsHodgeVerticalSplit` (rr/FaltingsHodgeIndexInput.lean): at a reducible fibre
`F_v = Σ aᵢ Cᵢ` the intersection matrix `M = ((Cᵢ, Cⱼ))` is symmetric, `M a = 0` (`(Cᵢ, F_v) = 0`),
and its quadratic form vanishes only on `ℝ·a` (Zariski, FRR's H03 `faltingsHodge_fibre_square_zero_iff`).
For `b = ((Cᵢ, D))` with `a · b = (F_v, D) = 0` we solve `M z = m b` with `z ∈ ℤⁿ`, `m > 0`:
* `frrHVS_ker_le_span`: `ker_ℚ M ⊆ ℚ·a`;
* `frrHVS_mem_range`: `b ∈ range_ℚ M` (`range M ⊆ a^⊥` by symmetry, and the dimensions agree);
* `frrHVS_clear_denominators`: a rational vector has an integral positive multiple;
* **`frrHVS_solve`**: `∃ m > 0, ∃ z : ι → ℤ, ∀ i, Σⱼ Mᵢⱼ zⱼ = m bᵢ`.
The real form used by FRR (entries in `ℤ · log q_v`) is `frrHVS_solve_real`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Deligne.FRR

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rational matrix of an integral one. -/
def frrHVSMatQ (M : ι → ι → ℤ) : Matrix ι ι ℚ := Matrix.of fun i j => (M i j : ℚ)

omit [DecidableEq ι] in
theorem frrHVS_ker_le_span (M : ι → ι → ℤ) (a : ι → ℤ) (i₀ : ι) (ha : a i₀ ≠ 0)
    (hker : ∀ u : ι → ℝ, (∑ i, ∑ j, u i * (M i j : ℝ) * u j) = 0 → ∃ c : ℝ, ∀ i, u i = c * a i) :
    LinearMap.ker (frrHVSMatQ M).mulVecLin ≤ Submodule.span ℚ {fun i => (a i : ℚ)} := by
  intro u hu
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu
  have hrow : ∀ i, ∑ j, (M i j : ℚ) * u j = 0 := fun i => by
    have := congrFun hu i
    simpa [frrHVSMatQ, Matrix.mulVec, dotProduct] using this
  obtain ⟨c, hc⟩ := hker (fun i => (u i : ℝ)) (by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hrow i)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero] at h
    have e : ∑ j, (u i : ℝ) * (M i j : ℝ) * (u j : ℝ) = (u i : ℝ) * ∑ j, (M i j : ℝ) * (u j : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only
    rw [e, h, mul_zero])
  have hc' : c = (u i₀ / a i₀ : ℚ) := by
    have h := hc i₀
    have ha' : (a i₀ : ℝ) ≠ 0 := by exact_mod_cast ha
    push_cast
    field_simp
    linarith [h]
  refine Submodule.mem_span_singleton.mpr ⟨(u i₀ / a i₀ : ℚ), funext fun i => ?_⟩
  have h := hc i
  rw [hc'] at h
  have h' : ((u i : ℚ) : ℝ) = (((u i₀ / a i₀ : ℚ) * a i : ℚ) : ℝ) := by push_cast at h ⊢; exact h
  simpa [smul_eq_mul] using (Rat.cast_injective h').symm

theorem frrHVS_mem_range (M : ι → ι → ℤ) (a b : ι → ℤ) (hsym : ∀ i j, M i j = M j i)
    (hrow : ∀ i, ∑ j, M i j * a j = 0) (i₀ : ι) (ha : a i₀ ≠ 0)
    (hker : ∀ u : ι → ℝ, (∑ i, ∑ j, u i * (M i j : ℝ) * u j) = 0 → ∃ c : ℝ, ∀ i, u i = c * a i)
    (horth : ∑ i, a i * b i = 0) :
    (fun i => (b i : ℚ)) ∈ LinearMap.range (frrHVSMatQ M).mulVecLin := by
  set f := (frrHVSMatQ M).mulVecLin
  let aq : ι → ℚ := fun i => (a i : ℚ)
  let φ : (ι → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => ∑ i, x i * aq i
      map_add' := fun x y => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum, mul_assoc] }
  have hrowq : ∀ j, ∑ i, (M j i : ℚ) * aq i = 0 := fun j => by
    have := congrArg (fun z : ℤ => (z : ℚ)) (hrow j)
    simpa [aq] using this
  have hrange : LinearMap.range f ≤ LinearMap.ker φ := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ i, (frrHVSMatQ M).mulVec u i * aq i = 0
    simp only [frrHVSMatQ, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ∑ i, (M i j : ℚ) * u j * aq i = u j * ∑ i, (M j i : ℚ) * aq i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hsym i j]; ring
    rw [this, hrowq, mul_zero]
  have hφtop : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun y => ⟨(y / aq i₀) • (Pi.single i₀ (1 : ℚ) : ι → ℚ), ?_⟩
    have ha' : aq i₀ ≠ 0 := by simp [aq, ha]
    change ∑ i, ((y / aq i₀) • (Pi.single i₀ (1 : ℚ) : ι → ℚ)) i * aq i = y
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [hi])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Pi.single_eq_same, mul_one]
    field_simp
  have hkerf : Module.finrank ℚ (LinearMap.ker f) ≤ 1 :=
    (Submodule.finrank_mono (frrHVS_ker_le_span M a i₀ ha hker)).trans (by simpa using finrank_span_le_card (R := ℚ) ({fun i => (a i : ℚ)} : Set (ι → ℚ)))
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hφtop, finrank_top, Module.finrank_self] at h2
  have hle : Module.finrank ℚ (LinearMap.ker φ) ≤ Module.finrank ℚ (LinearMap.range f) := by omega
  have heq := Submodule.eq_of_le_of_finrank_le hrange hle
  rw [heq, LinearMap.mem_ker]
  change ∑ i, (b i : ℚ) * aq i = 0
  have := congrArg (fun z : ℤ => (z : ℚ)) horth
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [DecidableEq ι] in
/-- A rational vector has a positive integral multiple. -/
theorem frrHVS_clear_denominators (u : ι → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ z : ι → ℤ, ∀ j, (d : ℚ) * u j = z j := by
  refine ⟨∏ j, (u j).den, Finset.prod_pos fun j _ => (u j).den_pos, fun j =>
    (((∏ k, (u k).den) / (u j).den : ℕ) : ℤ) * (u j).num, fun j => ?_⟩
  have hdvd : (u j).den ∣ ∏ k, (u k).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  obtain ⟨e, he⟩ := hdvd
  have hden : (0 : ℕ) < (u j).den := (u j).den_pos
  simp only
  rw [he, Nat.mul_div_cancel_left e hden]
  push_cast
  rw [mul_comm ((u j).den : ℚ) (e : ℚ), mul_assoc, Rat.den_mul_eq_num]

/-- **Integral solvability** of `M z = m b` at one fibre. -/
theorem frrHVS_solve (M : ι → ι → ℤ) (a b : ι → ℤ) (hsym : ∀ i j, M i j = M j i)
    (hrow : ∀ i, ∑ j, M i j * a j = 0) (i₀ : ι) (ha : a i₀ ≠ 0)
    (hker : ∀ u : ι → ℝ, (∑ i, ∑ j, u i * (M i j : ℝ) * u j) = 0 → ∃ c : ℝ, ∀ i, u i = c * a i)
    (horth : ∑ i, a i * b i = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ, ∀ i, ∑ j, M i j * z j = m * b i := by
  obtain ⟨u, hu⟩ := frrHVS_mem_range M a b hsym hrow i₀ ha hker horth
  obtain ⟨d, hd, z, hz⟩ := frrHVS_clear_denominators u
  refine ⟨d, hd, z, fun i => ?_⟩
  have hi := congrFun hu i
  simp only [Matrix.mulVecLin_apply, frrHVSMatQ, Matrix.mulVec, dotProduct,
    Matrix.of_apply] at hi
  have : ((∑ j, M i j * z j : ℤ) : ℚ) = ((d * b i : ℤ) : ℚ) := by
    push_cast
    simp_rw [← hz]
    rw [← hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  exact_mod_cast this

/-- **The real form** (FRR's matrix `((Cᵢ, Cⱼ))` has entries in `ℤ · L`, `L = log q_v ≠ 0`, and
`((Cᵢ, D)) ∈ ℤⁿ · L`): `∃ m > 0, z ∈ ℤⁿ, Σⱼ Mᵢⱼ zⱼ = m Bᵢ`. -/
theorem frrHVS_solve_real (M : ι → ι → ℝ) (B : ι → ℝ) (a : ι → ℕ) (L : ℝ) (hL : L ≠ 0)
    (Mi : ι → ι → ℤ) (bi : ι → ℤ) (hM : ∀ i j, M i j = Mi i j * L) (hB : ∀ i, B i = bi i * L)
    (hsym : ∀ i j, M i j = M j i) (hpos : ∀ i, 0 < a i)
    (hrow : ∀ i, ∑ j, M i j * a j = 0)
    (hker : ∀ u : ι → ℝ, (∑ i, ∑ j, u i * M i j * u j) = 0 → ∃ c : ℝ, ∀ i, u i = c * a i)
    (horth : ∑ i, (a i : ℝ) * B i = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ z : ι → ℤ, ∀ i, ∑ j, M i j * z j = m * B i := by
  by_cases hι : IsEmpty ι
  · exact ⟨1, one_pos, 0, fun i => (hι.false i).elim⟩
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
  have hsymi : ∀ i j, Mi i j = Mi j i := fun i j => by
    have := hsym i j
    rw [hM, hM] at this
    exact_mod_cast mul_right_cancel₀ hL this
  have hrowi : ∀ i, ∑ j, Mi i j * (a j : ℤ) = 0 := fun i => by
    have h := hrow i
    simp_rw [hM] at h
    have : ((∑ j, Mi i j * (a j : ℤ) : ℤ) : ℝ) * L = 0 := by
      rw [← h]; push_cast; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    exact_mod_cast (mul_eq_zero.mp this).resolve_right hL
  have hkeri : ∀ u : ι → ℝ, (∑ i, ∑ j, u i * (Mi i j : ℝ) * u j) = 0 →
      ∃ c : ℝ, ∀ i, u i = c * ((a i : ℤ) : ℝ) := fun u hu => by
    obtain ⟨c, hc⟩ := hker u (by
      simp_rw [hM]
      have : ∑ i, ∑ j, u i * ((Mi i j : ℝ) * L) * u j =
          (∑ i, ∑ j, u i * (Mi i j : ℝ) * u j) * L := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hu, zero_mul])
    exact ⟨c, fun i => by rw [hc i]; push_cast; rfl⟩
  have horthi : ∑ i, (a i : ℤ) * bi i = 0 := by
    simp_rw [hB] at horth
    have : ((∑ i, (a i : ℤ) * bi i : ℤ) : ℝ) * L = 0 := by
      rw [← horth]; push_cast; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    exact_mod_cast (mul_eq_zero.mp this).resolve_right hL
  obtain ⟨m, hm, z, hz⟩ := frrHVS_solve Mi (fun i => (a i : ℤ)) bi hsymi hrowi i₀
    (by simp only [ne_eq, Nat.cast_eq_zero]; exact (hpos i₀).ne') hkeri horthi
  refine ⟨m, hm, z, fun i => ?_⟩
  have h := congrArg (fun t : ℤ => (t : ℝ) * L) (hz i)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul] at h
  rw [hB]
  simp_rw [hM]
  rw [show (m : ℝ) * (bi i * L) = (m : ℝ) * bi i * L by ring, ← h]
  exact Finset.sum_congr rfl fun j _ => by ring

end ArithCoh.Deligne.FRR
