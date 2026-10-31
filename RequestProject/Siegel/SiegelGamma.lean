import RequestProject.Siegel.SiegelAction

/-! # Composition law, the congruence subgroups `Γ_g(N)`, and conjugation

* `siegelAct_mul`: `(M₁M₂)·Z = M₁·(M₂·Z)` on `𝔥_g` for real symplectic `M₁, M₂`.
* `siegelGamma g N`: integral symplectic matrices `≡ 1 (mod N)`; `IsSiegelInvariant N f`.
* `isSiegelInvariant_comp`: if `D·P`, `D·P⁻¹` are integral, `f ∘ (P ·)` is
  `Γ_g(N D²)`-invariant whenever `f` is `Γ_g(N)`-invariant.
-/

open Matrix Complex

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

theorem siegel_toBlocks_mul (M₁ M₂ : SiegelMat g) :
    (M₁ * M₂).toBlocks₁₁ = M₁.toBlocks₁₁ * M₂.toBlocks₁₁ + M₁.toBlocks₁₂ * M₂.toBlocks₂₁ ∧
    (M₁ * M₂).toBlocks₁₂ = M₁.toBlocks₁₁ * M₂.toBlocks₁₂ + M₁.toBlocks₁₂ * M₂.toBlocks₂₂ ∧
    (M₁ * M₂).toBlocks₂₁ = M₁.toBlocks₂₁ * M₂.toBlocks₁₁ + M₁.toBlocks₂₂ * M₂.toBlocks₂₁ ∧
    (M₁ * M₂).toBlocks₂₂ = M₁.toBlocks₂₁ * M₂.toBlocks₁₂ + M₁.toBlocks₂₂ * M₂.toBlocks₂₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · conv_lhs => rw [← fromBlocks_toBlocks M₁, ← fromBlocks_toBlocks M₂]
    simp only [fromBlocks_multiply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]

theorem siegelCast_add {m n : Type} (M N : Matrix m n ℝ) :
    siegelCast (M + N) = siegelCast M + siegelCast N := by
  ext i j; simp

/-- Numerator/denominator cocycle: `num (M₁M₂) Z = num M₁ (M₂·Z) · den M₂ Z`, same for `den`. -/
theorem siegel_num_den_mul (M₁ M₂ : SiegelMat g) (Z : Matrix (Fin g) (Fin g) ℂ)
    (hu : IsUnit (siegelDen M₂ Z).det) :
    siegelNum (M₁ * M₂) Z = siegelNum M₁ (siegelAct M₂ Z) * siegelDen M₂ Z ∧
    siegelDen (M₁ * M₂) Z = siegelDen M₁ (siegelAct M₂ Z) * siegelDen M₂ Z := by
  obtain ⟨h11, h12, h21, h22⟩ := siegel_toBlocks_mul M₁ M₂
  have hQ : (siegelDen M₂ Z)⁻¹ * siegelDen M₂ Z = 1 := Matrix.nonsing_inv_mul _ hu
  have key : ∀ X Y : Matrix (Fin g) (Fin g) ℂ,
      (X * siegelAct M₂ Z + Y) * siegelDen M₂ Z = X * siegelNum M₂ Z + Y * siegelDen M₂ Z := by
    intro X Y
    rw [Matrix.add_mul, siegelAct, Matrix.mul_assoc, Matrix.mul_assoc, hQ, Matrix.mul_one]
  constructor
  · rw [siegelNum, siegelNum, key, h11, h12]
    simp only [siegelCast_add, siegelCast_mul, siegelNum, siegelDen, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc]
    abel
  · rw [siegelDen, siegelDen, key, h21, h22]
    simp only [siegelCast_add, siegelCast_mul, siegelNum, siegelDen, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc]
    abel

/-- **Composition law** `(M₁M₂)·Z = M₁·(M₂·Z)` for real symplectic `M₁, M₂` and `Z ∈ 𝔥_g`. -/
theorem siegelAct_mul {M₁ M₂ : SiegelMat g} (h₁ : M₁ ∈ symplecticGroup (Fin g) ℝ)
    (h₂ : M₂ ∈ symplecticGroup (Fin g) ℝ) {Z : Matrix (Fin g) (Fin g) ℂ}
    (hZ : Z ∈ siegelSpace g) :
    siegelAct (M₁ * M₂) Z = siegelAct M₁ (siegelAct M₂ Z) := by
  have hu₂ : IsUnit (siegelDen M₂ Z).det := isUnit_iff_ne_zero.mpr (siegelDen_det_ne_zero h₂ hZ)
  have hu₁ : IsUnit (siegelDen M₁ (siegelAct M₂ Z)).det :=
    isUnit_iff_ne_zero.mpr (siegelDen_det_ne_zero h₁ (siegelAct_mem h₂ hZ))
  obtain ⟨hn, hd⟩ := siegel_num_den_mul M₁ M₂ Z hu₂
  rw [siegelAct, hn, hd, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (siegelDen M₂ Z),
    Matrix.mul_nonsing_inv _ hu₂, Matrix.one_mul]
  rfl

theorem siegelAct_one (Z : Matrix (Fin g) (Fin g) ℂ) : siegelAct (1 : SiegelMat g) Z = Z := by
  have h1 : (1 : SiegelMat g) = fromBlocks 1 0 0 1 := fromBlocks_one.symm
  simp only [siegelAct, siegelNum, siegelDen, h1, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, siegelCast_one]
  simp [siegelCast]


/-- Integer `2g × 2g` matrices cast to real ones. -/
abbrev siegelIntCast (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : SiegelMat g :=
  (Int.castRingHom ℝ).mapMatrix M

/-- The principal congruence subgroup `Γ_g(N) = ker (Sp_{2g}(ℤ) → Sp_{2g}(ℤ/N))`, as a set. -/
def siegelGamma (g N : ℕ) : Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
  {M | M ∈ symplecticGroup (Fin g) ℤ ∧
    ∀ i j, (N : ℤ) ∣ M i j - (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) i j}

/-- `f` is invariant under `Γ_g(N)` on `𝔥_g`. -/
def IsSiegelInvariant (N : ℕ) (f : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ M ∈ siegelGamma g N, ∀ Z ∈ siegelSpace g, f (siegelAct (siegelIntCast M) Z) = f Z

theorem siegelIntCast_J : siegelIntCast (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    by_cases h : i = j <;> simp [J, h]

theorem siegelIntCast_transpose (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    siegelIntCast Mᵀ = (siegelIntCast M)ᵀ := by
  ext i j; simp

theorem siegelIntCast_injective :
    Function.Injective (siegelIntCast : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ → SiegelMat g) := by
  intro M M' h
  ext i j
  have := congrFun (congrFun h i) j
  simpa using this

theorem siegelIntCast_mem {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : M ∈ symplecticGroup (Fin g) ℤ) : siegelIntCast M ∈ symplecticGroup (Fin g) ℝ := by
  rw [SymplecticGroup.mem_iff] at hM ⊢
  rw [← siegelIntCast_J, ← siegelIntCast_transpose, ← map_mul, ← map_mul, hM]

theorem siegel_inv_mem {P : SiegelMat g} (hP : P ∈ symplecticGroup (Fin g) ℝ) :
    P⁻¹ ∈ symplecticGroup (Fin g) ℝ := by
  rw [SymplecticGroup.inv_eq_symplectic_inv P hP]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (SymplecticGroup.neg_mem (SymplecticGroup.J_mem _ _))
    (SymplecticGroup.transpose_mem hP)) (SymplecticGroup.J_mem _ _)

/-- **Conjugation of congruence subgroups.** If `D·P` and `D·P⁻¹` are integral and
`E ∈ Γ_g(N D²)`, then `P E = E'' P` with `E'' ∈ Γ_g(N)`. -/
theorem siegel_conj_gamma {N D : ℕ} {P : SiegelMat g} (hP : P ∈ symplecticGroup (Fin g) ℝ)
    (P₀ P₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (h₀ : siegelIntCast P₀ = (D : ℝ) • P) (h₁ : siegelIntCast P₁ = (D : ℝ) • P⁻¹)
    {E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hE : E ∈ siegelGamma g (N * D * D)) :
    ∃ E'' ∈ siegelGamma g N, P * siegelIntCast E = siegelIntCast E'' * P := by
  obtain ⟨hEsp, hEc⟩ := hE
  set K : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
    fun i j => (E i j - (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) i j) / ((N * D * D : ℕ) : ℤ)
  have hEK : E = 1 + ((N * D * D : ℕ) : ℤ) • K := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, K]
    rw [Int.mul_ediv_cancel' (hEc i j)]; ring
  set E'' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := 1 + (N : ℤ) • (P₀ * K * P₁)
  have hPu : IsUnit P.det := SymplecticGroup.symplectic_det hP
  have hcast : siegelIntCast E'' = P * siegelIntCast E * P⁻¹ := by
    have hc1 : siegelIntCast (P₀ * K * P₁) =
        ((D : ℝ) * D) • (P * siegelIntCast K * P⁻¹) := by
      show (Int.castRingHom ℝ).mapMatrix (P₀ * K * P₁) = _
      rw [map_mul, map_mul]
      rw [show (Int.castRingHom ℝ).mapMatrix P₀ = _ from h₀,
        show (Int.castRingHom ℝ).mapMatrix P₁ = _ from h₁]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    have hL : siegelIntCast E'' = 1 + ((N : ℝ) * (D * D)) • (P * siegelIntCast K * P⁻¹) := by
      show (Int.castRingHom ℝ).mapMatrix (1 + (N : ℤ) • (P₀ * K * P₁)) = _
      rw [map_add, map_one, map_zsmul]
      rw [show (Int.castRingHom ℝ).mapMatrix (P₀ * K * P₁) = _ from hc1,
        ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
      push_cast; ring_nf
    have hR : P * siegelIntCast E * P⁻¹ =
        1 + ((N : ℝ) * (D * D)) • (P * siegelIntCast K * P⁻¹) := by
      rw [hEK]
      show P * (Int.castRingHom ℝ).mapMatrix (1 + ((N * D * D : ℕ) : ℤ) • K) * P⁻¹ = _
      rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Matrix.mul_add,
        Matrix.add_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hPu, Matrix.mul_smul,
        Matrix.smul_mul]
      push_cast; ring_nf
    rw [hL, hR]
  have hE''sp : E'' ∈ symplecticGroup (Fin g) ℤ := by
    rw [SymplecticGroup.mem_iff]
    apply siegelIntCast_injective
    show (Int.castRingHom ℝ).mapMatrix (E'' * J (Fin g) ℤ * E''ᵀ) =
      (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ)
    rw [map_mul, map_mul]
    change siegelIntCast E'' * siegelIntCast (J (Fin g) ℤ) * siegelIntCast E''ᵀ =
      siegelIntCast (J (Fin g) ℤ)
    rw [siegelIntCast_transpose, siegelIntCast_J, hcast]
    exact (SymplecticGroup.mem_iff).mp (Submonoid.mul_mem _ (Submonoid.mul_mem _ hP
      (siegelIntCast_mem hEsp)) (siegel_inv_mem hP))
  have hE''c : ∀ i j, (N : ℤ) ∣ E'' i j - (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) i j := by
    intro i j
    simp only [E'', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left]
    exact dvd_mul_right _ _
  have hPE : P * siegelIntCast E = siegelIntCast E'' * P := by
    rw [hcast, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPu, Matrix.mul_one]
  exact ⟨E'', ⟨hE''sp, hE''c⟩, hPE⟩

/-- `P · (E · Z) = E'' · (P · Z)` for the conjugate `E''`. -/
theorem siegelAct_conj {P E E'' : SiegelMat g} (hP : P ∈ symplecticGroup (Fin g) ℝ)
    (hE : E ∈ symplecticGroup (Fin g) ℝ) (hE'' : E'' ∈ symplecticGroup (Fin g) ℝ)
    (h : P * E = E'' * P) {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Z ∈ siegelSpace g) :
    siegelAct P (siegelAct E Z) = siegelAct E'' (siegelAct P Z) := by
  rw [← siegelAct_mul hP hE hZ, h, siegelAct_mul hE'' hP hZ]

/-- **Conjugation.** If `D·P` and `D·P⁻¹` are integral, then `Z ↦ f (P · Z)` is
`Γ_g(N D²)`-invariant whenever `f` is `Γ_g(N)`-invariant. -/
theorem isSiegelInvariant_comp {N D : ℕ} {f : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hf : IsSiegelInvariant N f) {P : SiegelMat g} (hP : P ∈ symplecticGroup (Fin g) ℝ)
    (P₀ P₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (h₀ : siegelIntCast P₀ = (D : ℝ) • P) (h₁ : siegelIntCast P₁ = (D : ℝ) • P⁻¹) :
    IsSiegelInvariant (N * D * D) (fun Z => f (siegelAct P Z)) := by
  intro E hE Z hZ
  obtain ⟨E'', hE'', hPE⟩ := siegel_conj_gamma hP P₀ P₁ h₀ h₁ hE
  show f (siegelAct P (siegelAct (siegelIntCast E) Z)) = f (siegelAct P Z)
  rw [siegelAct_conj hP (siegelIntCast_mem hE.1) (siegelIntCast_mem hE''.1) hPE hZ]
  exact hf E'' hE'' _ (siegelAct_mem hP hZ)

end ArithCoh.Siegel
