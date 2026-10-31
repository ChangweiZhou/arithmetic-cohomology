import RequestProject.Siegel.KoecherCurve

/-! # Rational conjugators

* `siegelDenom_of_rat`: a real symplectic matrix with rational entries is `D`-integral
  (together with its inverse) for some `D > 0`;
* `siegelConjAB A A' B = (1 B; 0 1) · diag(A, A'ᵀ)` acts by `Z ↦ A Z Aᵀ + B`.
-/

open Matrix Complex

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

/-- Common denominators of rational matrices. -/
theorem siegel_common_denom {ι κ : Type} [Fintype ι] [Fintype κ] (R : Matrix ι κ ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ R₀ : Matrix ι κ ℤ, ∀ a b, ((R₀ a b : ℤ) : ℚ) = D * R a b := by
  classical
  refine ⟨∏ a, ∏ b, (R a b).den, Finset.prod_pos fun a _ => Finset.prod_pos fun b _ =>
    (R a b).den_pos, ?_⟩
  have hdvd : ∀ a b, (R a b).den ∣ ∏ a, ∏ b, (R a b).den := fun a b =>
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ b)).trans
      (Finset.dvd_prod_of_mem (fun a => ∏ b, (R a b).den) (Finset.mem_univ a))
  choose k hk using hdvd
  refine ⟨fun a b => (k a b : ℤ) * (R a b).num, fun a b => ?_⟩
  push_cast
  rw [show (∏ x, ∏ i, ((R x i).den : ℚ)) = ((R a b).den : ℚ) * k a b by exact_mod_cast hk a b]
  rw [mul_comm ((R a b).den : ℚ), mul_assoc, Rat.den_mul_eq_num]

/-- Real matrices with rational entries. -/
abbrev siegelRatCast (R : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ) : SiegelMat g :=
  (Rat.castHom ℝ).mapMatrix R

theorem siegelIntCast_of_rat {R : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ} {D : ℕ}
    {R₀ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h : ∀ a b, ((R₀ a b : ℤ) : ℚ) = D * R a b) :
    siegelIntCast R₀ = (D : ℝ) • siegelRatCast R := by
  ext a b
  have := congrArg (fun q : ℚ => (q : ℝ)) (h a b)
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
  simpa using this

/-- Rational real symplectic matrices are `D`-integral for some `D`. -/
theorem siegelDenom_of_rat {R : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ}
    (hP : siegelRatCast R ∈ symplecticGroup (Fin g) ℝ) :
    ∃ D : ℕ, SiegelDenom D (siegelRatCast R) := by
  have hinv : (siegelRatCast R)⁻¹ = siegelRatCast (-J (Fin g) ℚ * Rᵀ * J (Fin g) ℚ) := by
    rw [SymplecticGroup.inv_eq_symplectic_inv _ hP]
    show _ = (Rat.castHom ℝ).mapMatrix (-J (Fin g) ℚ * Rᵀ * J (Fin g) ℚ)
    rw [map_mul, map_mul, map_neg]
    have hJ : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
      ext a b
      rcases a with a | a <;> rcases b with b | b <;> by_cases h : a = b <;> simp [J, h]
    rw [hJ]; congr 2
  obtain ⟨D₁, hD₁, R₀, h₀⟩ := siegel_common_denom R
  obtain ⟨D₂, hD₂, R₁, h₁⟩ := siegel_common_denom (-J (Fin g) ℚ * Rᵀ * J (Fin g) ℚ)
  refine ⟨D₁ * D₂, by positivity, ⟨(D₂ : ℤ) • R₀, ?_⟩, ⟨(D₁ : ℤ) • R₁, ?_⟩⟩
  · show (Int.castRingHom ℝ).mapMatrix ((D₂ : ℤ) • R₀) = _
    rw [map_zsmul]; change (D₂ : ℤ) • siegelIntCast R₀ = _
    rw [siegelIntCast_of_rat h₀, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
    push_cast; ring_nf
  · show (Int.castRingHom ℝ).mapMatrix ((D₁ : ℤ) • R₁) = _
    rw [map_zsmul]; change (D₁ : ℤ) • siegelIntCast R₁ = _
    rw [siegelIntCast_of_rat h₁, hinv, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
    push_cast; ring_nf

/-- The conjugator `Z ↦ A Z Aᵀ + B`. -/
def siegelConjAB (A A' B : Matrix (Fin g) (Fin g) ℝ) : SiegelMat g :=
  siegelTransR B * siegelRotR A A'

theorem siegelConjAB_mem {A A' B : Matrix (Fin g) (Fin g) ℝ} (hA : A * A' = 1) (hB : Bᵀ = B) :
    siegelConjAB A A' B ∈ symplecticGroup (Fin g) ℝ :=
  Submonoid.mul_mem _ (siegelTransR_mem hB) (siegelRotR_mem hA)

theorem siegelAct_conjAB {A A' B : Matrix (Fin g) (Fin g) ℝ} (hA : A * A' = 1) (hB : Bᵀ = B)
    {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Z ∈ siegelSpace g) :
    siegelAct (siegelConjAB A A' B) Z = siegelCast A * Z * (siegelCast A)ᵀ + siegelCast B := by
  rw [siegelConjAB, siegelAct_mul (siegelTransR_mem hB) (siegelRotR_mem hA) hZ,
    siegelAct_rotR hA, siegelAct_transR]

theorem siegelConjAB_rat (A A' B : Matrix (Fin g) (Fin g) ℚ) :
    siegelConjAB (A.map (Rat.cast : ℚ → ℝ)) (A'.map (Rat.cast : ℚ → ℝ))
      (B.map (Rat.cast : ℚ → ℝ)) = siegelRatCast (siegelTransR B * siegelRotR A A') := by
  show _ = (Rat.castHom ℝ).mapMatrix (siegelTransR B * siegelRotR A A')
  rw [siegelConjAB, map_mul]
  congr 1
  · simp only [siegelTransR, RingHom.mapMatrix_apply, fromBlocks_map]
    congr 1 <;> ext a b <;> by_cases h : a = b <;> simp [h, Matrix.one_apply]
  · simp only [siegelRotR, RingHom.mapMatrix_apply, fromBlocks_map]
    congr 1 <;> ext a b <;> simp

end ArithCoh.Siegel
