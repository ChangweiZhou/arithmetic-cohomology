import FaltingsRRResidueDualityUniformizer
import FaltingsRRResidueDualityTate

/-!
# Finite complete-intersection residue duality over a DVR

The trace-dual/Jacobian identity with the difference matrix and its special-fibre
primitivity produced from the actual square presentation. No primitivity or
trace-dual equality is a hypothesis of the theorem below.
-/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace ArithCoh.Faltings.ResidueDuality

variable {A K L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Algebra A K] [IsFractionRing A K]
  [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [Algebra A L] [IsScalarTower A K L]

/-- Tate's trace-dual identity for a finite order with an actual square
complete-intersection presentation, including all special-fibre multiplicity. -/
theorem traceDual_eq_jacobian_inv_of_completeIntersection
    (B : Subalgebra A L) [Module.Finite A B]
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (φ : MvPolynomial σ A →ₐ[A] B) (hφ : Function.Surjective φ)
    (e : ι ≃ σ) (f : ι → MvPolynomial σ A)
    (hker : RingHom.ker φ = Ideal.span (Set.range f))
    (hspan : Submodule.span K (B : Set L) = ⊤)
    (hJ : ((φ (jacobianMatrix f e).det : B) : L) ≠ 0)
    (c : L) :
    c ∈ Submodule.traceDual A K (1 : Submodule B L) ↔
      ((φ (jacobianMatrix f e).det : B) : L) * c ∈ (1 : Submodule B L) := by
  have hf : ∀ i, φ (f i) = 0 := by
    intro i
    apply RingHom.mem_ker.mp
    rw [hker]
    exact Ideal.subset_span (Set.mem_range_self i)
  obtain ⟨Δ, hΔ, hΔJ⟩ := exists_diffMatrix f e
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  exact traceDual_eq_jacobian_inv B φ e f Δ hφ hf hΔ hΔJ hspan hJ π hπ
    (diagonalElement_uniformizer_primitive φ hφ e f hker hf Δ hΔ π hπ) c

end ArithCoh.Faltings.ResidueDuality
