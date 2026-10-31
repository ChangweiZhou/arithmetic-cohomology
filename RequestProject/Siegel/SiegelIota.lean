import RequestProject.Siegel.SiegelElements

/-! # The embedded `SL(2)` and the base curve

* `siegelIotaR i a b c d`: `SL₂` acting in the coordinate `i` (blocks `p • 1 + q • E_{ii}`);
* `siegelBase i τ = i·1 + (τ - i) E_{ii} ∈ 𝔥_g` for `Im τ > 0`;
* `siegelAct_iotaSL_base`: `ι(σ) · base(τ) = base(σ τ)`;
* `siegelIotaSL_mem_gamma`: `σ ∈ Γ(N) ⇒ ι(σ) ∈ Γ_g(N)`.
-/

open Matrix Complex
open scoped MatrixGroups

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

section Lin

variable {R : Type} [CommRing R] (i : Fin g)

/-- Products in the commutative family `p • 1 + q • E`, `E = E_{ii}`. -/
theorem siegelE_mul (p q r s : R) :
    (p • (1 : Matrix (Fin g) (Fin g) R) + q • single i i 1) * (r • 1 + s • single i i 1) =
      (p * r) • 1 + (p * s + q * r + q * s) • single i i 1 := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    single_mul_single_same, mul_one]
  module

theorem siegelE_transpose (p q : R) :
    (p • (1 : Matrix (Fin g) (Fin g) R) + q • single i i 1)ᵀ = p • 1 + q • single i i 1 := by
  simp [Matrix.transpose_add, Matrix.transpose_smul, transpose_single]

/-- The embedding of `SL₂` at the coordinate `i`. -/
def siegelIotaR (a b c d : R) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R :=
  fromBlocks ((1 : R) • 1 + (a - 1) • single i i 1) ((0 : R) • 1 + b • single i i 1)
    ((0 : R) • 1 + c • single i i 1) ((1 : R) • 1 + (d - 1) • single i i 1)

theorem siegelIotaR_mem {a b c d : R} (h : a * d - b * c = 1) :
    siegelIotaR i a b c d ∈ symplecticGroup (Fin g) R := by
  rw [SymplecticGroup.mem_iff]
  simp only [siegelIotaR, J, fromBlocks_transpose, siegelE_transpose, fromBlocks_multiply,
    Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, siegelE_mul]
  congr 1
  · module
  · linear_combination (norm := module) (-h) • (single i i 1 : Matrix (Fin g) (Fin g) R)
  · linear_combination (norm := module) h • (single i i 1 : Matrix (Fin g) (Fin g) R)
  · module

end Lin


/-- The base curve `τ ↦ diag(…, τ, …, i, …)` (`τ` at position `i`, `i` elsewhere). -/
def siegelBase (i : Fin g) (τ : ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Complex.I • 1 + (τ - Complex.I) • single i i 1

theorem siegelBase_im (i : Fin g) (τ : ℂ) :
    (siegelBase i τ).map Complex.im = diagonal (fun k => if k = i then τ.im else 1) := by
  ext a b
  by_cases h : a = b
  · subst h; by_cases h' : a = i
    · subst h'; simp [siegelBase]
    · simp [siegelBase, h', single_apply]
      split_ifs with h2
      · exact absurd h2.symm h'
      · simp
  · simp [siegelBase, h, single_apply]
    split_ifs with h2
    · exact absurd (h2.1.symm.trans h2.2) h
    · simp

theorem siegelBase_mem (i : Fin g) {τ : ℂ} (hτ : 0 < τ.im) : siegelBase i τ ∈ siegelSpace g := by
  refine ⟨?_, ?_⟩
  · simp [siegelBase, Matrix.transpose_add, Matrix.transpose_smul, transpose_single]
  · rw [siegelBase_im, posDef_diagonal_iff]
    intro k; split_ifs <;> simp [hτ]

theorem siegelCast_lin (i : Fin g) (p q : ℝ) :
    siegelCast (p • (1 : Matrix (Fin g) (Fin g) ℝ) + q • single i i 1) =
      (p : ℂ) • 1 + (q : ℂ) • single i i 1 := by
  ext a b; by_cases h : a = b <;> simp [h, single_apply] <;> split_ifs <;> simp

theorem siegelE_inv (i : Fin g) (u : ℂ) (hu : 1 + u ≠ 0) :
    ((1 : ℂ) • (1 : Matrix (Fin g) (Fin g) ℂ) + u • single i i 1)⁻¹ =
      (1 : ℂ) • 1 + ((1 + u)⁻¹ - 1) • single i i 1 := by
  apply Matrix.inv_eq_left_inv
  rw [siegelE_mul]
  have : (1 * u + ((1 + u)⁻¹ - 1) * 1 + ((1 + u)⁻¹ - 1) * u) = 0 := by field_simp; ring
  rw [this]; simp

/-- `ι(σ) · base(τ) = base(σ τ)`. -/
theorem siegelAct_iota_base (i : Fin g) {a b c d : ℝ} {τ : ℂ} (hden : (c : ℂ) * τ + d ≠ 0) :
    siegelAct (siegelIotaR i a b c d) (siegelBase i τ) =
      siegelBase i ((a * τ + b) / (c * τ + d)) := by
  simp only [siegelAct, siegelNum, siegelDen, siegelIotaR, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, siegelCast_lin,
    siegelBase]
  have hI : Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ) + (τ - Complex.I) • single i i 1 =
      Complex.I • 1 + (τ - Complex.I) • single i i 1 := rfl
  rw [siegelE_mul, siegelE_mul]
  have hn : ((((1:ℝ):ℂ) * Complex.I) • (1 : Matrix (Fin g) (Fin g) ℂ) +
      (((1:ℝ):ℂ) * (τ - Complex.I) + ((a - 1 : ℝ) : ℂ) * Complex.I +
        ((a - 1 : ℝ) : ℂ) * (τ - Complex.I)) • single i i 1) +
      (((0:ℝ):ℂ) • 1 + (b : ℂ) • single i i 1) =
      Complex.I • 1 + (a * τ + b - Complex.I) • single i i 1 := by
    push_cast; module
  have hd : ((((0:ℝ):ℂ) * Complex.I) • (1 : Matrix (Fin g) (Fin g) ℂ) +
      (((0:ℝ):ℂ) * (τ - Complex.I) + (c : ℂ) * Complex.I + (c : ℂ) * (τ - Complex.I)) •
        single i i 1) + (((1:ℝ):ℂ) • 1 + ((d - 1 : ℝ) : ℂ) • single i i 1) =
      (1 : ℂ) • 1 + (c * τ + d - 1) • single i i 1 := by
    push_cast; module
  rw [hn, hd, siegelE_inv i _ (by rw [add_sub_cancel]; exact hden), siegelE_mul]
  congr 2
  · ring
  · rw [add_sub_cancel]; field_simp; ring


theorem siegelIntCast_iotaR (i : Fin g) (a b c d : ℤ) :
    siegelIntCast (siegelIotaR i a b c d) = siegelIotaR i (a : ℝ) b c d := by
  simp only [siegelIotaR, siegelIntCast, RingHom.mapMatrix_apply, fromBlocks_map]
  congr 1 <;> ext k l <;> by_cases h : k = l <;> simp [h, single_apply]

/-- The embedded `SL(2, ℤ)` element. -/
def siegelIotaSL (i : Fin g) (σ : SL(2, ℤ)) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  siegelIotaR i (σ 0 0) (σ 0 1) (σ 1 0) (σ 1 1)

theorem siegelIotaSL_mem (i : Fin g) (σ : SL(2, ℤ)) :
    siegelIotaSL i σ ∈ symplecticGroup (Fin g) ℤ := by
  apply siegelIotaR_mem
  have := σ.2; rw [Matrix.det_fin_two] at this; linarith

theorem siegelAct_iotaSL_base (i : Fin g) (σ : SL(2, ℤ)) (τ : UpperHalfPlane) :
    siegelAct (siegelIntCast (siegelIotaSL i σ)) (siegelBase i τ) =
      siegelBase i ((σ • τ : UpperHalfPlane) : ℂ) := by
  rw [siegelIotaSL, siegelIntCast_iotaR, siegelAct_iota_base,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  · simp
  · have := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ σ) τ
    simpa [UpperHalfPlane.denom] using this

theorem siegelIotaSL_mem_gamma (i : Fin g) {N : ℕ} {σ : SL(2, ℤ)}
    (hσ : σ ∈ CongruenceSubgroup.Gamma N) : siegelIotaSL i σ ∈ siegelGamma g N := by
  rw [CongruenceSubgroup.Gamma_mem] at hσ
  obtain ⟨h1, h2, h3, h4⟩ := hσ
  have d1 : (N : ℤ) ∣ σ 0 0 - 1 := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ N).mp (by simpa using h1.symm)
  have d2 : (N : ℤ) ∣ σ 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h2
  have d3 : (N : ℤ) ∣ σ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h3
  have d4 : (N : ℤ) ∣ σ 1 1 - 1 := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 _ N).mp (by simpa using h4.symm)
  refine ⟨siegelIotaSL_mem i σ, fun a b => ?_⟩
  rcases a with a | a <;> rcases b with b | b <;>
    by_cases h : a = b <;> simp [siegelIotaSL, siegelIotaR, fromBlocks, Matrix.one_apply,
      single_apply, h] <;> split_ifs <;> simp_all

end ArithCoh.Siegel
