import RequestProject.Siegel.KoecherSlice
import RequestProject.Siegel.KoecherGenusOne

/-! # Constancy along rational modular curves

`siegel_curve_const`: if `f` is holomorphic and `Γ_g(N)`-multiplier-invariant (`g ≥ 2`) and
`P` is real symplectic with `D·P`, `D·P⁻¹` integral, then `τ ↦ f(P · base τ)` is constant.
Proof: `H σ := f ∘ (P ι(σ)) ∘ base` satisfies the hypotheses of `koecher_genusOne_const` at
level `N D²` (Koecher along the base curve for each `f ∘ (P ι(σ))`).
-/

open Matrix Complex UpperHalfPlane
open scoped MatrixGroups

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

/-- `D`-integrality of `P` and `P⁻¹`. -/
def SiegelDenom (D : ℕ) (P : SiegelMat g) : Prop :=
  0 < D ∧ (∃ P₀ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, siegelIntCast P₀ = (D : ℝ) • P) ∧
    ∃ P₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, siegelIntCast P₁ = (D : ℝ) • P⁻¹

theorem siegelIntCast_inv {E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hE : E ∈ symplecticGroup (Fin g) ℤ) :
    (siegelIntCast E)⁻¹ = siegelIntCast (-J (Fin g) ℤ * Eᵀ * J (Fin g) ℤ) := by
  rw [SymplecticGroup.inv_eq_symplectic_inv _ (siegelIntCast_mem hE)]
  show _ = (Int.castRingHom ℝ).mapMatrix (-J (Fin g) ℤ * Eᵀ * J (Fin g) ℤ)
  rw [map_mul, map_mul, map_neg]
  change _ = -siegelIntCast (J (Fin g) ℤ) * siegelIntCast Eᵀ * siegelIntCast (J (Fin g) ℤ)
  rw [siegelIntCast_J, siegelIntCast_transpose]

theorem SiegelDenom.mul_int {D : ℕ} {P : SiegelMat g} (hP : SiegelDenom D P)
    (hPs : P ∈ symplecticGroup (Fin g) ℝ) {E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hE : E ∈ symplecticGroup (Fin g) ℤ) : SiegelDenom D (P * siegelIntCast E) := by
  obtain ⟨hD, ⟨P₀, h₀⟩, ⟨P₁, h₁⟩⟩ := hP
  refine ⟨hD, ⟨P₀ * E, ?_⟩, ⟨(-J (Fin g) ℤ * Eᵀ * J (Fin g) ℤ) * P₁, ?_⟩⟩
  · show (Int.castRingHom ℝ).mapMatrix (P₀ * E) = _
    rw [map_mul]; change siegelIntCast P₀ * siegelIntCast E = _
    rw [h₀, Matrix.smul_mul]
  · show (Int.castRingHom ℝ).mapMatrix ((-J (Fin g) ℤ * Eᵀ * J (Fin g) ℤ) * P₁) = _
    have hu1 : IsUnit P.det := SymplecticGroup.symplectic_det hPs
    have hu2 : IsUnit (siegelIntCast E).det := SymplecticGroup.symplectic_det (siegelIntCast_mem hE)
    rw [map_mul]
    change siegelIntCast (-J (Fin g) ℤ * Eᵀ * J (Fin g) ℤ) * siegelIntCast P₁ = _
    rw [h₁, ← siegelIntCast_inv hE, Matrix.mul_inv_rev, Matrix.mul_smul]

/-- **Curve constancy.** For `D`-integral real symplectic `P`, `τ ↦ f(P · base τ)` is
constant on the upper half-plane. -/
theorem siegel_curve_const {N D : ℕ} (hN : 0 < N) {f : (Fin g → Fin g → ℂ) → ℂ}
    (hf : SiegelHolo f) (hm : IsSiegelMultInv N f) {i j : Fin g} (hij : i ≠ j)
    {P : SiegelMat g} (hPs : P ∈ symplecticGroup (Fin g) ℝ) (hP : SiegelDenom D P) :
    ∃ c : ℂ, ∀ τ : ℂ, 0 < τ.im → f (siegelAct P (siegelBase i τ)) = c := by
  have hD := hP.1
  haveI : NeZero (N * D * D) := ⟨by positivity⟩
  set Q : SL(2, ℤ) → SiegelMat g := fun σ => P * siegelIntCast (siegelIotaSL i σ)
  have hQs : ∀ σ, Q σ ∈ symplecticGroup (Fin g) ℝ := fun σ =>
    Submonoid.mul_mem _ hPs (siegelIntCast_mem (siegelIotaSL_mem i σ))
  have hQd : ∀ σ, SiegelDenom D (Q σ) := fun σ => hP.mul_int hPs (siegelIotaSL_mem i σ)
  have hQm : ∀ σ, IsSiegelMultInv (N * D * D) (fun Z => f (siegelAct (Q σ) Z)) := by
    intro σ
    obtain ⟨-, ⟨P₀, h₀⟩, ⟨P₁, h₁⟩⟩ := hQd σ
    exact hm.comp (hQs σ) P₀ P₁ h₀ h₁
  have hQh : ∀ σ, SiegelHolo (fun Z => f (siegelAct (Q σ) Z)) := fun σ => hf.comp (hQs σ)
  have hKB := fun σ => koecher_base (by positivity) (hQh σ) (hQm σ) hij
  set H : SL(2, ℤ) → ℂ → ℂ := fun σ z => f (siegelAct (Q σ) (siegelBase i z))
  have hbase : ∀ σ (τ : ℍ), siegelAct (Q σ) (siegelBase i τ) =
      siegelAct P (siegelBase i ((σ • τ : ℍ) : ℂ)) := by
    intro σ τ
    rw [siegelAct_mul hPs (siegelIntCast_mem (siegelIotaSL_mem i σ)) (siegelBase_mem i τ.im_pos),
      siegelAct_iotaSL_base]
  have hH1 : ∀ z : ℂ, 0 < z.im → H 1 z = f (siegelAct P (siegelBase i z)) := by
    intro z hz
    simp only [H]
    have := hbase 1 ⟨z, hz⟩
    rw [one_smul] at this
    exact congrArg f this
  obtain ⟨c, hc⟩ := koecher_genusOne_const (N * D * D) H
    (fun σ τ => by simp only [H]; rw [hbase σ τ, hbase 1 (σ • τ), one_smul])
    (fun σ => (hKB σ).1)
    (fun σ => ⟨_, by have := hN; have := hD; positivity, (hKB σ).2.1⟩)
    (fun σ => (hKB σ).2.2)
    (by
      intro γ hγ τ
      rw [hH1 _ (γ • τ).im_pos, hH1 _ τ.im_pos]
      obtain ⟨-, ⟨P₀, h₀⟩, ⟨P₁, h₁⟩⟩ := hP
      obtain ⟨c, hc, hcf⟩ := hm.comp hPs P₀ P₁ h₀ h₁ _ (siegelIotaSL_mem_gamma i hγ)
      have := hcf _ (siegelBase_mem i τ.im_pos)
      simp only at this
      rw [siegelAct_iotaSL_base] at this
      rw [this, norm_mul, hc, one_mul])
  exact ⟨c, fun τ hτ => (hH1 τ hτ).symm.trans (hc τ hτ)⟩

end ArithCoh.Siegel
