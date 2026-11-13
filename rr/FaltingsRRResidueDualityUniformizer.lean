import FaltingsRRResidueDualityFibrePresentation
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Finiteness.Quotient

/-!
# The actual uniformizer fibre for finite residue duality

A finite algebra over a DVR has an Artinian quotient by a uniformizer. The
fibre diagonal injectivity then produces the primitivity input of Tate's
trace-dual/Jacobian theorem.
-/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace ArithCoh.Faltings.ResidueDuality

variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [Algebra A B] [Module.Finite A B]

/-- The special fibre is Artinian, obtained as a finite algebra over the
actual residue field of the DVR. -/
theorem uniformizerQuotient_isArtinian (π : A) (hπ : Irreducible π) :
    IsArtinianRing (B ⧸ Ideal.span {algebraMap A B π}) := by
  let m := IsLocalRing.maximalIdeal A
  letI : m.IsMaximal := inferInstance
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  have hI : Ideal.span {algebraMap A B π} = m.map (algebraMap A B) := by
    rw [show m = Ideal.span {π} from hπ.maximalIdeal_eq,
      Ideal.map_span, Set.image_singleton]
  rw [hI]
  letI : Module.Finite (A ⧸ m) (B ⧸ m.map (algebraMap A B)) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ m) _
  exact IsArtinianRing.of_finite (A ⧸ m) _

/-- Primitivity of the genuine diagonal element modulo a uniformizer. This
is the hF input in the already checked Tate assembly, now derived from the
original complete-intersection presentation. -/
theorem diagonalElement_uniformizer_primitive
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (φ : MvPolynomial σ A →ₐ[A] B) (hφ : Function.Surjective φ)
    (e : ι ≃ σ) (f : ι → MvPolynomial σ A)
    (hker : RingHom.ker φ = Ideal.span (Set.range f))
    (hf : ∀ i, φ (f i) = 0)
    (Δ : Matrix ι ι (MvPolynomial σ A ⊗[A] MvPolynomial σ A))
    (hΔ : ∀ i, (1 : MvPolynomial σ A) ⊗ₜ[A] f i - f i ⊗ₜ[A] 1 =
      ∑ j, Δ i j * ((1 : MvPolynomial σ A) ⊗ₜ[A] MvPolynomial.X (e j) -
        MvPolynomial.X (e j) ⊗ₜ[A] 1))
    (π : A) (hπ : Irreducible π) (b : B) (Z : B ⊗[A] B)
    (hZ : (b ⊗ₜ[A] (1 : B)) * diagonalElement Δ φ = π • Z) :
    ∃ b' : B, b = π • b' := by
  let I : Ideal B := Ideal.span {algebraMap A B π}
  let Λ := B ⧸ I
  let q : B →ₐ[A] Λ := Ideal.Quotient.mkₐ A I
  let red := Algebra.TensorProduct.map q (AlgHom.id A B)
  letI : IsArtinianRing Λ := uniformizerQuotient_isArtinian π hπ
  have hπ0 : algebraMap A Λ π = 0 := by
    change Ideal.Quotient.mk I (algebraMap A B π) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hred : algebraMap Λ (Λ ⊗[A] B) (q b) *
      red (diagonalElement Δ φ) = 0 := by
    have h := congrArg red hZ
    rw [map_mul, map_smul, Algebra.TensorProduct.map_tmul, map_one] at h
    change algebraMap Λ (Λ ⊗[A] B) (q b) * red (diagonalElement Δ φ) =
      π • red Z at h
    rw [← algebraMap_smul (A := Λ) π, hπ0, zero_smul] at h
    exact h
  have hb0 := diagonalElement_fibre_injective φ hφ q e f hker hf Δ hΔ (q b) hred
  have hb : b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hb0
  obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton.mp hb
  exact ⟨b', by simpa only [Algebra.smul_def] using hb'⟩

end ArithCoh.Faltings.ResidueDuality
