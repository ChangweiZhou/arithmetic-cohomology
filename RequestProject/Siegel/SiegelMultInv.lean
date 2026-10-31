import RequestProject.Siegel.SiegelSlice

/-! # Invariance up to unimodular multipliers

`IsSiegelMultInv N f`: for each `M ∈ Γ_g(N)` there is `‖c‖ = 1` with `f(M·Z) = c f(Z)`.
Exact invariance (N05) and, for zero-free holomorphic `f`, modulus invariance (N06,
`IsSiegelMultInv.of_norm`) both give it; it is stable under rational conjugation
(`IsSiegelMultInv.comp`). Also: iterated translations, and the conjugation identities of the
unipotents used to show translation multipliers are roots of unity.
-/

open Matrix Complex

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

/-- `f` is invariant under `Γ_g(N)` up to unimodular constants. -/
def IsSiegelMultInv (N : ℕ) (f : (Fin g → Fin g → ℂ) → ℂ) : Prop :=
  ∀ M ∈ siegelGamma g N, ∃ c : ℂ, ‖c‖ = 1 ∧
    ∀ Z ∈ siegelSpace g, f (siegelAct (siegelIntCast M) Z) = c * f Z

theorem IsSiegelMultInv.of_inv {N : ℕ} {f : (Fin g → Fin g → ℂ) → ℂ}
    (hf : ∀ M ∈ siegelGamma g N, ∀ Z ∈ siegelSpace g, f (siegelAct (siegelIntCast M) Z) = f Z) :
    IsSiegelMultInv N f :=
  fun M hM => ⟨1, by simp, fun Z hZ => by rw [hf M hM Z hZ, one_mul]⟩

theorem IsSiegelMultInv.of_norm {N : ℕ} {f : (Fin g → Fin g → ℂ) → ℂ} (hf : SiegelHolo f)
    (hne : ∀ Z ∈ siegelSpace g, f Z ≠ 0)
    (hn : ∀ M ∈ siegelGamma g N, ∀ Z ∈ siegelSpace g,
      ‖f (siegelAct (siegelIntCast M) Z)‖ = ‖f Z‖) : IsSiegelMultInv N f :=
  fun M hM => siegel_ratio_const hf (hf.comp (siegelIntCast_mem hM.1)) hne (hn M hM)

theorem IsSiegelMultInv.comp {N D : ℕ} {f : (Fin g → Fin g → ℂ) → ℂ} (hf : IsSiegelMultInv N f)
    {P : SiegelMat g} (hP : P ∈ symplecticGroup (Fin g) ℝ)
    (P₀ P₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (h₀ : siegelIntCast P₀ = (D : ℝ) • P) (h₁ : siegelIntCast P₁ = (D : ℝ) • P⁻¹) :
    IsSiegelMultInv (N * D * D) (fun Z => f (siegelAct P Z)) := by
  intro E hE
  obtain ⟨E'', hE'', hPE⟩ := siegel_conj_gamma hP P₀ P₁ h₀ h₁ hE
  obtain ⟨c, hc, hcf⟩ := hf E'' hE''
  refine ⟨c, hc, fun Z hZ => ?_⟩
  show f (siegelAct P (siegelAct (siegelIntCast E) Z)) = c * f (siegelAct P Z)
  rw [siegelAct_conj hP (siegelIntCast_mem hE.1) (siegelIntCast_mem hE''.1) hPE hZ]
  exact hcf _ (siegelAct_mem hP hZ)

/-- Translations by a real symmetric matrix preserve `𝔥_g`. -/
theorem siegelSpace_add_real {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Z ∈ siegelSpace g)
    {B : Matrix (Fin g) (Fin g) ℝ} (hB : Bᵀ = B) : Z + siegelCast B ∈ siegelSpace g := by
  have := siegelAct_mem (siegelTransR_mem hB) hZ
  rwa [siegelAct_transR] at this

/-- Multiplier of an integral translation, iterated. -/
theorem IsSiegelMultInv.trans_iter {N : ℕ} {f : (Fin g → Fin g → ℂ) → ℂ}
    (hf : IsSiegelMultInv N f) {B : Matrix (Fin g) (Fin g) ℤ} (hB : Bᵀ = B)
    (hN : ∀ i j, (N : ℤ) ∣ B i j) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ k : ℕ, ∀ Z ∈ siegelSpace g,
      f (Z + (k : ℂ) • siegelCast (B.map (Int.cast : ℤ → ℝ))) = c ^ k * f Z := by
  obtain ⟨c, hc, hcf⟩ := hf _ (siegelTransR_mem_gamma hB hN)
  rw [siegelIntCast_transR] at hcf
  have hBr : (B.map (Int.cast : ℤ → ℝ))ᵀ = B.map (Int.cast : ℤ → ℝ) := by
    ext a b; have := congrFun (congrFun hB a) b; simp only [Matrix.transpose_apply] at this
    simp [this]
  refine ⟨c, hc, fun k => ?_⟩
  induction k with
  | zero => intro Z _; simp
  | succ k ih =>
    intro Z hZ
    have hk : Z + (k : ℂ) • siegelCast (B.map (Int.cast : ℤ → ℝ)) ∈ siegelSpace g := by
      have : (k : ℂ) • siegelCast (B.map (Int.cast : ℤ → ℝ)) =
          siegelCast ((k : ℝ) • B.map (Int.cast : ℤ → ℝ)) := by ext; simp
      rw [this]; exact siegelSpace_add_real hZ (by rw [Matrix.transpose_smul, hBr])
    have := hcf _ hk
    rw [siegelAct_transR, add_assoc] at this
    have e : (k : ℂ) • siegelCast (B.map (Int.cast : ℤ → ℝ)) + siegelCast (B.map (Int.cast : ℤ → ℝ))
        = ((k + 1 : ℕ) : ℂ) • siegelCast (B.map (Int.cast : ℤ → ℝ)) := by
      push_cast; rw [add_smul, one_smul]
    rw [e] at this
    rw [this, ih Z hZ, pow_succ]; ring


theorem siegelAct_unipZ_gen {i j : Fin g} (hij : i ≠ j) (m : ℤ) (Z : Matrix (Fin g) (Fin g) ℂ) :
    siegelAct (siegelIntCast (siegelUnipZ i j m)) Z =
      (1 + (m : ℂ) • single i j 1) * Z * (1 + (m : ℂ) • single i j 1)ᵀ := by
  have : siegelIntCast (siegelUnipZ i j m) =
      siegelRotR (1 + (m : ℝ) • single i j (1:ℝ)) (1 - (m : ℝ) • single i j 1) := by
    rw [siegelUnipZ, siegelIntCast_rotR]
    congr 1 <;> ext a b <;> by_cases h : a = b <;> simp [h, single_apply]
  rw [this, siegelAct_rotR (siegel_unip_mul hij _), siegelCast_unip]; push_cast; rfl

/-- `(1 + s E_{ij}) (E_{ij} + E_{ji}) (1 + s E_{ij})ᵀ = E_{ij} + E_{ji} + 2s E_{ii}`. -/
theorem siegel_unip_conj_w {i j : Fin g} (hij : i ≠ j) (s t : ℂ) :
    (1 + s • single i j (1:ℂ)) * (t • (single i j 1 + single j i 1)) *
      (1 + s • single i j 1)ᵀ = t • (single i j 1 + single j i 1) + (2 * s * t) • single i i 1 := by
  have e1 : single i j (1:ℂ) * single i j 1 = 0 := single_mul_single_of_ne 1 i j i hij.symm 1
  have e2 : single j i (1:ℂ) * single j i 1 = 0 := single_mul_single_of_ne 1 j i j hij 1
  have e3 : single i i (1:ℂ) * single j i 1 = 0 := single_mul_single_of_ne 1 i i j hij 1
  simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, transpose_single,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, single_mul_single_same, mul_one, e1, e2, e3, smul_zero, add_zero]
  module

/-- `(1 + s E_{ji}) E_{ii} (1 + s E_{ji})ᵀ = E_{ii} + s (E_{ij} + E_{ji}) + s² E_{jj}`. -/
theorem siegel_unip_conj_z (i j : Fin g) (s t : ℂ) :
    (1 + s • single j i (1:ℂ)) * (t • single i i 1) * (1 + s • single j i 1)ᵀ =
      t • single i i 1 + (s * t) • (single i j 1 + single j i 1) + (s ^ 2 * t) • single j j 1 := by
  simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, transpose_single,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, single_mul_single_same, mul_one]
  module

theorem siegel_conj_add (A Z X : Matrix (Fin g) (Fin g) ℂ) :
    A * (Z + X) * Aᵀ = A * Z * Aᵀ + A * X * Aᵀ := by
  rw [Matrix.mul_add, Matrix.add_mul]

end ArithCoh.Siegel
