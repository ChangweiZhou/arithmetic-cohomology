import FaltingsRRResidueDualityBaseChange
import FaltingsRRResidueDualityFibre
import FaltingsRRResidueDualityDelta
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The actual polynomial presentation used by the diagonal fibre argument

This file connects the complete-intersection kernel to the special-fibre
presentation. In particular, no special-fibre kernel equality is postulated.
-/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Matrix

namespace ArithCoh.Faltings.ResidueDuality

variable {A B Λ σ : Type*} [CommRing A] [CommRing B] [CommRing Λ]
  [Algebra A B] [Algebra A Λ]

/-- Evaluate the first polynomial factor at the point of the fibre, keeping
the second factor polynomial. -/
noncomputable def diagonalFibrePolynomialMap
    (φ : MvPolynomial σ A →ₐ[A] B) (q : B →ₐ[A] Λ) :
    (MvPolynomial σ A ⊗[A] MvPolynomial σ A) →ₐ[A] MvPolynomial σ Λ :=
  Algebra.TensorProduct.lift
    (((Algebra.ofId Λ (MvPolynomial σ Λ)).restrictScalars A).comp (q.comp φ))
    (MvPolynomial.mapAlgHom (Algebra.ofId A Λ)) (fun _ _ => Commute.all _ _)

@[simp] theorem diagonalFibrePolynomialMap_tmul
    (φ : MvPolynomial σ A →ₐ[A] B) (q : B →ₐ[A] Λ)
    (p r : MvPolynomial σ A) :
    diagonalFibrePolynomialMap φ q (p ⊗ₜ[A] r) =
      MvPolynomial.C (q (φ p)) * MvPolynomial.map (algebraMap A Λ) r := by
  simp [diagonalFibrePolynomialMap, MvPolynomial.map]
  rfl

/-- The polynomial model maps to the genuine tensor fibre; the equality is
proved on actual pure tensors and extended additively. -/
theorem diagonalFibrePolynomialMap_comp
    (φ : MvPolynomial σ A →ₐ[A] B) (q : B →ₐ[A] Λ)
    (z : MvPolynomial σ A ⊗[A] MvPolynomial σ A) :
    baseChangedPresentation (Λ := Λ) φ (diagonalFibrePolynomialMap φ q z) =
      Algebra.TensorProduct.map q (AlgHom.id A B)
        (Algebra.TensorProduct.map φ φ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p r =>
    rw [diagonalFibrePolynomialMap_tmul, map_mul, baseChangedPresentation_map]
    have hC : baseChangedPresentation (Λ := Λ) φ (MvPolynomial.C (q (φ p))) =
        q (φ p) ⊗ₜ[A] (1 : B) :=
      (baseChangedPresentation (Λ := Λ) φ).commutes _
    rw [hC, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The original difference-matrix identity becomes the actual fibre
presentation identity used by the Artinian socle theorem. -/
theorem diagonalFibrePolynomialMap_difference
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : MvPolynomial σ A →ₐ[A] B) (q : B →ₐ[A] Λ)
    (e : ι ≃ σ) (f : ι → MvPolynomial σ A)
    (hf : ∀ i, φ (f i) = 0)
    (Δ : Matrix ι ι (MvPolynomial σ A ⊗[A] MvPolynomial σ A))
    (hΔ : ∀ i, (1 : MvPolynomial σ A) ⊗ₜ[A] f i - f i ⊗ₜ[A] 1 =
      ∑ j, Δ i j * ((1 : MvPolynomial σ A) ⊗ₜ[A] MvPolynomial.X (e j) -
        MvPolynomial.X (e j) ⊗ₜ[A] 1)) :
    (Δ.map (diagonalFibrePolynomialMap φ q)) *ᵥ
      (fun j => MvPolynomial.X (e j) - MvPolynomial.C (q (φ (MvPolynomial.X (e j))))) =
        fun i => MvPolynomial.map (algebraMap A Λ) (f i) := by
  funext i
  have h := congrArg (diagonalFibrePolynomialMap φ q) (hΔ i)
  simpa [Matrix.mulVec, dotProduct, hf] using h.symm

/-- The actual diagonal determinant has no annihilator in an Artinian
coefficient fibre. The complete-intersection kernel is derived by right
exactness, rather than supplied as an independent fibre interface. -/
theorem diagonalElement_fibre_injective
    [Module.Finite A B] [IsArtinianRing Λ]
    [Fintype σ] [DecidableEq σ]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : MvPolynomial σ A →ₐ[A] B) (hφ : Function.Surjective φ)
    (q : B →ₐ[A] Λ) (e : ι ≃ σ) (f : ι → MvPolynomial σ A)
    (hker : RingHom.ker φ = Ideal.span (Set.range f))
    (hf : ∀ i, φ (f i) = 0)
    (Δ : Matrix ι ι (MvPolynomial σ A ⊗[A] MvPolynomial σ A))
    (hΔ : ∀ i, (1 : MvPolynomial σ A) ⊗ₜ[A] f i - f i ⊗ₜ[A] 1 =
      ∑ j, Δ i j * ((1 : MvPolynomial σ A) ⊗ₜ[A] MvPolynomial.X (e j) -
        MvPolynomial.X (e j) ⊗ₜ[A] 1))
    (l : Λ)
    (hl : algebraMap Λ (Λ ⊗[A] B) l *
      Algebra.TensorProduct.map q (AlgHom.id A B) (diagonalElement Δ φ) = 0) :
    l = 0 := by
  letI : IsArtinianRing (Λ ⊗[A] B) := IsArtinianRing.of_finite Λ _
  let ψ := baseChangedPresentation (Λ := Λ) φ
  let θ := diagonalFibrePolynomialMap φ q
  let μ : Λ ⊗[A] B →ₐ[Λ] Λ :=
    Algebra.TensorProduct.lift (AlgHom.id Λ Λ) q (fun _ _ => Commute.all _ _)
  let T := Δ.map θ
  have hdet : ψ T.det =
      Algebra.TensorProduct.map q (AlgHom.id A B) (diagonalElement Δ φ) := by
    change ψ (Δ.map θ).det = _
    have hθdet : (Δ.map θ).det = θ Δ.det := (RingHom.map_det θ.toRingHom Δ).symm
    rw [hθdet]
    exact diagonalFibrePolynomialMap_comp φ q Δ.det
  apply eq_zero_of_smul_psi_det ψ (baseChangedPresentation_surjective φ hφ) μ e
    (fun i => MvPolynomial.map (algebraMap A Λ) (f i))
    (baseChangedPresentation_ker_span φ hφ f hker).le
    (fun s => q (φ (MvPolynomial.X s)))
    (fun s => by simp [ψ, μ]) T
    (diagonalFibrePolynomialMap_difference φ q e f hf Δ hΔ) l
  rw [hdet]
  exact hl

end ArithCoh.Faltings.ResidueDuality
