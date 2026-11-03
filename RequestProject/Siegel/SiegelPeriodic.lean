import RequestProject.Siegel.SiegelMultInv

/-! # Translation multipliers are roots of unity

For `IsSiegelMultInv N f` and `i ≠ j`, the commutator relations
`U (Z + N(E_{ij}+E_{ji})) Uᵀ = U Z Uᵀ + N(E_{ij}+E_{ji}) + 2N² E_{ii}` (`U = 1 + N E_{ij}`) and
`V (Z + N E_{ii}) Vᵀ = V Z Vᵀ + N E_{ii} + N²(E_{ij}+E_{ji}) + N³ E_{jj}` (`V = 1 + N E_{ji}`)
force the translation multipliers to be roots of unity (`IsSiegelMultInv.rel`), so `2N³` is an
honest period in the `E_{ii}` and `E_{ij} + E_{ji}` directions (`IsSiegelMultInv.periodic`).
This needs `g ≥ 2` (two distinct indices).
-/

open Matrix Complex

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

theorem siegelCast_intSmul_single (N : ℕ) (a b : Fin g) :
    siegelCast (((N : ℤ) • single a b (1:ℤ)).map (Int.cast : ℤ → ℝ)) = (N : ℂ) • single a b 1 := by
  ext k l; simp [single_apply]; split_ifs <;> simp

theorem siegelCast_intSmul_w (N : ℕ) (a b : Fin g) :
    siegelCast (((N : ℤ) • (single a b (1:ℤ) + single b a 1)).map (Int.cast : ℤ → ℝ)) =
      (N : ℂ) • (single a b 1 + single b a 1) := by
  ext k l; simp [single_apply]; split_ifs <;> simp <;> ring

/-- The three translation multipliers (`E_{ii}`, `E_{ij} + E_{ji}`, `E_{jj}` directions). -/
theorem IsSiegelMultInv.trans3 {N : ℕ} {f : (Fin g → Fin g → ℂ) → ℂ} (hf : IsSiegelMultInv N f)
    (i j : Fin g) :
    ∃ α β δ : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ‖δ‖ = 1 ∧ ∀ k₁ k₂ k₃ : ℕ, ∀ Z ∈ siegelSpace g,
      f (Z + (k₁ * N : ℂ) • single i i 1 + (k₂ * N : ℂ) • (single i j 1 + single j i 1) +
        (k₃ * N : ℂ) • single j j 1) = α ^ k₁ * β ^ k₂ * δ ^ k₃ * f Z := by
  have sym1 : ∀ a : Fin g, ((N : ℤ) • single a a (1:ℤ))ᵀ = (N : ℤ) • single a a 1 := by
    intro a; rw [Matrix.transpose_smul, transpose_single]
  have sym2 : ((N : ℤ) • (single i j (1:ℤ) + single j i 1))ᵀ =
      (N : ℤ) • (single i j 1 + single j i 1) := by
    rw [Matrix.transpose_smul, Matrix.transpose_add, transpose_single, transpose_single, add_comm]
  have dv : ∀ (X : Matrix (Fin g) (Fin g) ℤ) a b, (N : ℤ) ∣ ((N : ℤ) • X) a b :=
    fun X a b => by simp
  obtain ⟨α, hα, hαf⟩ := hf.trans_iter (sym1 i) (dv _)
  obtain ⟨β, hβ, hβf⟩ := hf.trans_iter sym2 (dv _)
  obtain ⟨δ, hδ, hδf⟩ := hf.trans_iter (sym1 j) (dv _)
  rw [siegelCast_intSmul_single] at hαf hδf
  rw [siegelCast_intSmul_w] at hβf
  refine ⟨α, β, δ, hα, hβ, hδ, fun k₁ k₂ k₃ Z hZ => ?_⟩
  have mem : ∀ (k : ℕ) (a b : Fin g) {X : Matrix (Fin g) (Fin g) ℂ}, X ∈ siegelSpace g →
      X + (k : ℂ) • ((N : ℂ) • (single a b 1 + single b a 1)) ∈ siegelSpace g := by
    intro k a b X hX
    have e : (k : ℂ) • ((N : ℂ) • (single a b 1 + single b a 1)) =
        siegelCast (((k * N : ℕ) : ℝ) • (single a b 1 + single b a 1)) := by
      ext; simp [single_apply]; split_ifs <;> simp <;> ring
    rw [e]; refine siegelSpace_add_real hX ?_
    rw [Matrix.transpose_smul, Matrix.transpose_add, transpose_single, transpose_single, add_comm]
  have memd : ∀ (k : ℕ) (a : Fin g) {X : Matrix (Fin g) (Fin g) ℂ}, X ∈ siegelSpace g →
      X + (k : ℂ) • ((N : ℂ) • single a a 1) ∈ siegelSpace g := by
    intro k a X hX
    have e : (k : ℂ) • ((N : ℂ) • single a a 1) = siegelCast (((k * N : ℕ) : ℝ) • single a a 1) := by
      ext; simp [single_apply]; split_ifs <;> simp
    rw [e]; refine siegelSpace_add_real hX ?_
    rw [Matrix.transpose_smul, transpose_single]
  have e : ∀ (k : ℕ) (X : Matrix (Fin g) (Fin g) ℂ), (k * N : ℂ) • X = (k : ℂ) • ((N : ℂ) • X) :=
    fun k X => by rw [smul_smul]
  rw [e, e, e, hδf k₃ _ (mem k₂ i j (memd k₁ i hZ)), hβf k₂ _ (memd k₁ i hZ), hαf k₁ _ hZ]
  ring


theorem IsSiegelMultInv.rel {N : ℕ} {f : (Fin g → Fin g → ℂ) → ℂ} (hf : IsSiegelMultInv N f)
    {i j : Fin g} (hij : i ≠ j) {α β δ : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (H : ∀ k₁ k₂ k₃ : ℕ, ∀ Z ∈ siegelSpace g,
      f (Z + (k₁ * N : ℂ) • single i i 1 + (k₂ * N : ℂ) • (single i j 1 + single j i 1) +
        (k₃ * N : ℂ) • single j j 1) = α ^ k₁ * β ^ k₂ * δ ^ k₃ * f Z)
    {Z₁ : Matrix (Fin g) (Fin g) ℂ} (hZ₁ : Z₁ ∈ siegelSpace g) (hf₁ : f Z₁ ≠ 0) :
    α ^ (2 * N) = 1 ∧ β ^ N * δ ^ (N ^ 2) = 1 := by
  obtain ⟨cU, hcU, hU⟩ := hf _ (siegelUnipZ_mem_gamma hij (m := (N : ℤ)) dvd_rfl)
  obtain ⟨cV, hcV, hV⟩ := hf _ (siegelUnipZ_mem_gamma hij.symm (m := (N : ℤ)) dvd_rfl)
  have hcU0 : cU ≠ 0 := by rintro rfl; simp at hcU
  have hcV0 : cV ≠ 0 := by rintro rfl; simp at hcV
  simp only [siegelAct_unipZ_gen hij] at hU
  simp only [siegelAct_unipZ_gen hij.symm] at hV
  have hWU : (1 + ((N:ℤ) : ℂ) • single i j 1) * Z₁ * (1 + ((N:ℤ) : ℂ) • single i j 1)ᵀ ∈
      siegelSpace g := by
    rw [← siegelAct_unipZ_gen hij]; exact siegelAct_mem (siegelIntCast_mem (siegelUnipZ_mem_gamma
      hij (m := (N : ℤ)) dvd_rfl).1) hZ₁
  have hWV : (1 + ((N:ℤ) : ℂ) • single j i 1) * Z₁ * (1 + ((N:ℤ) : ℂ) • single j i 1)ᵀ ∈
      siegelSpace g := by
    rw [← siegelAct_unipZ_gen hij.symm]; exact siegelAct_mem (siegelIntCast_mem
      (siegelUnipZ_mem_gamma hij.symm (m := (N : ℤ)) dvd_rfl).1) hZ₁
  have hm : ∀ (k₁ k₂ k₃ : ℕ), Z₁ + (k₁ * N : ℂ) • single i i 1 + (k₂ * N : ℂ) •
      (single i j 1 + single j i 1) + (k₃ * N : ℂ) • single j j 1 ∈ siegelSpace g := by
    intro k₁ k₂ k₃
    have e : Z₁ + (k₁ * N : ℂ) • single i i 1 + (k₂ * N : ℂ) • (single i j 1 + single j i 1) +
        (k₃ * N : ℂ) • single j j 1 = Z₁ + siegelCast ((k₁ * N : ℝ) • single i i 1 +
          (k₂ * N : ℝ) • (single i j 1 + single j i 1) + (k₃ * N : ℝ) • single j j 1) := by
      rw [add_assoc, add_assoc]; congr 1
      ext a b; simp [single_apply]; split_ifs <;> simp <;> ring
    rw [e]; apply siegelSpace_add_real hZ₁
    simp only [Matrix.transpose_add, Matrix.transpose_smul, transpose_single]; abel
  constructor
  · -- step A
    have h1 := hU _ (hm 0 1 0)
    rw [H 0 1 0 Z₁ hZ₁] at h1
    have e : (1 + ((N:ℤ) : ℂ) • single i j 1) * (Z₁ + ((0:ℕ) * N : ℂ) • single i i 1 +
        ((1:ℕ) * N : ℂ) • (single i j 1 + single j i 1) + ((0:ℕ) * N : ℂ) • single j j 1) *
        (1 + ((N:ℤ) : ℂ) • single i j 1)ᵀ =
        (1 + ((N:ℤ) : ℂ) • single i j 1) * Z₁ * (1 + ((N:ℤ) : ℂ) • single i j 1)ᵀ +
          (((2 * N : ℕ) : ℂ) * N) • single i i 1 + (((1:ℕ) : ℂ) * N) • (single i j 1 + single j i 1)
          + (((0:ℕ) : ℂ) * N) • single j j 1 := by
      simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.cast_one, one_mul]
      rw [siegel_conj_add, siegel_unip_conj_w hij]; push_cast; ring_nf; abel
    rw [e, H _ _ _ _ hWU, hU _ hZ₁] at h1
    have : (α ^ (2 * N) - 1) * (β * cU * f Z₁) = 0 := by
      simp only [pow_zero, pow_one, one_mul, mul_one] at h1; linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (mul_ne_zero (mul_ne_zero hβ hcU0) hf₁)
  · -- step C
    have h1 := hV _ (hm 1 0 0)
    rw [H 1 0 0 Z₁ hZ₁] at h1
    have e : (1 + ((N:ℤ) : ℂ) • single j i 1) * (Z₁ + ((1:ℕ) * N : ℂ) • single i i 1 +
        ((0:ℕ) * N : ℂ) • (single i j 1 + single j i 1) + ((0:ℕ) * N : ℂ) • single j j 1) *
        (1 + ((N:ℤ) : ℂ) • single j i 1)ᵀ =
        (1 + ((N:ℤ) : ℂ) • single j i 1) * Z₁ * (1 + ((N:ℤ) : ℂ) • single j i 1)ᵀ +
          (((1:ℕ) : ℂ) * N) • single i i 1 + (((N:ℕ) : ℂ) * N) • (single i j 1 + single j i 1)
          + (((N ^ 2 : ℕ) : ℂ) * N) • single j j 1 := by
      simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.cast_one, one_mul]
      rw [siegel_conj_add, siegel_unip_conj_z i j]; push_cast; ring_nf; abel
    rw [e, H _ _ _ _ hWV, hV _ hZ₁] at h1
    have : (β ^ N * δ ^ (N ^ 2) - 1) * (α * cV * f Z₁) = 0 := by
      simp only [pow_zero, pow_one, one_mul, mul_one] at h1; linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (mul_ne_zero (mul_ne_zero hα hcV0) hf₁)


/-- **Translation multipliers are roots of unity**: `P = 2N³` is an honest period in the
`E_{ii}` and `E_{ij} + E_{ji}` directions. -/
theorem IsSiegelMultInv.periodic {N : ℕ} {f : (Fin g → Fin g → ℂ) → ℂ}
    (hf : IsSiegelMultInv N f) {i j : Fin g} (hij : i ≠ j) :
    ∀ Z ∈ siegelSpace g,
      f (Z + ((2 * N ^ 2 * N : ℕ) : ℂ) • single i i 1) = f Z ∧
      f (Z + ((2 * N ^ 2 * N : ℕ) : ℂ) • (single i j 1 + single j i 1)) = f Z := by
  obtain ⟨α, β, δ, hα, hβ, hδ, H⟩ := hf.trans3 i j
  obtain ⟨α', β', δ', hα', hβ', -, H'⟩ := hf.trans3 j i
  have n0 : ∀ {c : ℂ}, ‖c‖ = 1 → c ≠ 0 := fun h => by rintro rfl; simp at h
  have hroots : (∃ Z₁ ∈ siegelSpace g, f Z₁ ≠ 0) →
      α ^ (2 * N ^ 2) = 1 ∧ β ^ (2 * N ^ 2) = 1 := by
    rintro ⟨Z₁, hZ₁, hf₁⟩
    obtain ⟨hA, hC⟩ := hf.rel hij (n0 hα) (n0 hβ) H hZ₁ hf₁
    obtain ⟨hA', -⟩ := hf.rel hij.symm (n0 hα') (n0 hβ') H' hZ₁ hf₁
    have hδα : δ = α' := by
      have e1 := H 0 0 1 Z₁ hZ₁
      have e2 := H' 1 0 0 Z₁ hZ₁
      simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, Nat.cast_one, one_mul, pow_zero,
        pow_one, mul_one] at e1 e2
      have := e1.symm.trans e2
      exact mul_right_cancel₀ hf₁ this
    rw [← hδα] at hA'
    refine ⟨by rw [show 2 * N ^ 2 = 2 * N * N by ring, pow_mul, hA, one_pow], ?_⟩
    have hb : β ^ N = (δ ^ (N ^ 2))⁻¹ := eq_inv_of_mul_eq_one_left hC
    rw [show 2 * N ^ 2 = N * (2 * N) by ring, pow_mul, hb, inv_pow, ← pow_mul,
      show N ^ 2 * (2 * N) = 2 * N * N ^ 2 by ring, pow_mul, hA', one_pow, inv_one]
  intro Z hZ
  have e1 := H (2 * N ^ 2) 0 0 Z hZ
  have e2 := H 0 (2 * N ^ 2) 0 Z hZ
  simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, pow_zero, mul_one] at e1 e2
  push_cast at e1 e2 ⊢
  by_cases hex : ∃ Z₁ ∈ siegelSpace g, f Z₁ ≠ 0
  · obtain ⟨r1, r2⟩ := hroots hex
    exact ⟨by rw [e1, r1, one_mul], by rw [e2, one_mul, r2, one_mul]⟩
  · push_neg at hex
    exact ⟨by rw [e1, hex Z hZ, mul_zero], by rw [e2, hex Z hZ, mul_zero]⟩

end ArithCoh.Siegel
