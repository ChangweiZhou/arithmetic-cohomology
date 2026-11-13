import FaltingsRRActualResidueLocalFibre
import Mathlib.RingTheory.Localization.BaseChange

/-! Actual arithmetic horizontal principal-order Tate fibre primitivity.
Immediate consumer: localized Jacobian-inverse trace-dual lattice, hence the
SAME geometric residue determinant norm required by intrinsic Faltings–RR.
Private localization calculations only implement this actual producer. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.RelativeCanonical
open ArithCoh.Faltings.ResidueDuality
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Private base-change implementation: localizing the actual finite order
on an Artinian fibre preserves the Artinian tensor ring. -/
private theorem principalTensor_isArtinian {A B Λ : Type}
    [CommRing A] [CommRing B] [CommRing Λ] [Algebra A B] [Algebra A Λ]
    [Module.Finite A B] [IsArtinianRing Λ] (s : B) :
    IsArtinianRing (Λ ⊗[A] Localization.Away s) := by
  let f : B ⊗[A] Λ →ₐ[A] (Localization.Away s) ⊗[A] Λ :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B (Localization.Away s)) (AlgHom.id A Λ)
  letI : Algebra (B ⊗[A] Λ) ((Localization.Away s) ⊗[A] Λ) := f.toRingHom.toAlgebra
  letI : IsScalarTower B (B ⊗[A] Λ) ((Localization.Away s) ⊗[A] Λ) :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := B ⊗[A] Λ) (A := (Localization.Away s) ⊗[A] Λ) (fun b => by
      change (algebraMap B (Localization.Away s) b) ⊗ₜ[A] (1 : Λ) = f (b ⊗ₜ[A] (1 : Λ))
      simp [f])
  let M := Algebra.algebraMapSubmonoid (B ⊗[A] Λ) (.powers s)
  letI : IsLocalization M ((Localization.Away s) ⊗[A] Λ) :=
    IsLocalization.tensorProduct_tensorProduct A Λ (.powers s) (Localization.Away s) (by
      ext x
      change f ((1 : B) ⊗ₜ[A] x) = (1 : Localization.Away s) ⊗ₜ[A] x
      simp [f])
  letI : IsArtinianRing (Λ ⊗[A] B) := IsArtinianRing.of_finite Λ _
  letI : IsArtinianRing (B ⊗[A] Λ) :=
    (Algebra.TensorProduct.comm A Λ B).surjective.isArtinianRing
  letI : IsArtinianRing ((Localization.Away s) ⊗[A] Λ) := IsArtinianRing.localization_artinian M _
  exact (Algebra.TensorProduct.comm A (Localization.Away s) Λ).surjective.isArtinianRing

/-- Tate primitivity on a genuine principal-open localization of the actual
horizontal arithmetic order. The actual Artinian fibre and its tensor are
produced; finiteness over the DVR of the principal-open order is NOT assumed.
The polynomial map/kernel are natural local presentation data, not a
trace-dual or primitivity interface. -/
private theorem principalUniformizer_primitive {A B : Type}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    (s : B) (π : A)
    (hArtinian : IsArtinianRing (Localization.Away s ⧸
      Ideal.span {algebraMap A (Localization.Away s) π}))
    {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (φ : MvPolynomial σ A →ₐ[A] (Localization.Away s)) (hφ : Function.Surjective φ)
    (e : ι ≃ σ) (f : ι → MvPolynomial σ A)
    (hker : RingHom.ker φ = Ideal.span (Set.range f))
    (Δ : Matrix ι ι (MvPolynomial σ A ⊗[A] MvPolynomial σ A))
    (hΔ : ∀ i, (1 : MvPolynomial σ A) ⊗ₜ[A] f i - f i ⊗ₜ[A] 1 =
      ∑ j, Δ i j * ((1 : MvPolynomial σ A) ⊗ₜ[A] MvPolynomial.X (e j) -
        MvPolynomial.X (e j) ⊗ₜ[A] 1))
    (b : (Localization.Away s)) (Z : (Localization.Away s) ⊗[A] (Localization.Away s))
    (hZ : (b ⊗ₜ[A] (1 : (Localization.Away s))) *
      ArithCoh.Faltings.ResidueDuality.diagonalElement Δ φ = π • Z) :
    ∃ b' : (Localization.Away s), b = π • b' := by
  let I : Ideal (Localization.Away s) := Ideal.span {algebraMap A (Localization.Away s) π}
  let Λ := (Localization.Away s) ⧸ I
  let q : (Localization.Away s) →ₐ[A] Λ := Ideal.Quotient.mkₐ A I
  let red := Algebra.TensorProduct.map q (AlgHom.id A (Localization.Away s))
  letI : IsArtinianRing Λ := hArtinian
  letI : IsArtinianRing (Λ ⊗[A] (Localization.Away s)) := @principalTensor_isArtinian A B Λ _ _ _ _ _ _ _ s
  have hf : ∀ i, φ (f i) = 0 := by
    intro i
    apply RingHom.mem_ker.mp
    rw [hker]
    exact Ideal.subset_span (Set.mem_range_self i)
  have hπ0 : algebraMap A Λ π = 0 := by
    change Ideal.Quotient.mk I (algebraMap A (Localization.Away s) π) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hred : algebraMap Λ (Λ ⊗[A] (Localization.Away s)) (q b) * red (diagonalElement Δ φ) = 0 := by
    have h := congrArg red hZ
    rw [map_mul, map_smul, Algebra.TensorProduct.map_tmul, map_one] at h
    change algebraMap Λ (Λ ⊗[A] (Localization.Away s)) (q b) * red (diagonalElement Δ φ) = π • red Z at h
    rw [← algebraMap_smul (A := Λ) π, hπ0] at h
    exact h.trans (zero_smul Λ (red Z))
  have hb0 : q b = 0 := by
    let ψ := baseChangedPresentation (Λ := Λ) φ
    let θ := diagonalFibrePolynomialMap φ q
    let μ : Λ ⊗[A] (Localization.Away s) →ₐ[Λ] Λ :=
      Algebra.TensorProduct.lift (AlgHom.id Λ Λ) q (fun _ _ => Commute.all _ _)
    let D := Δ.map θ
    have hdet : ψ D.det = red (diagonalElement Δ φ) := by
      change ψ (Δ.map θ).det = _
      have hθdet : (Δ.map θ).det = θ Δ.det := (RingHom.map_det θ.toRingHom Δ).symm
      rw [hθdet]
      exact diagonalFibrePolynomialMap_comp φ q Δ.det
    apply eq_zero_of_smul_psi_det ψ (baseChangedPresentation_surjective φ hφ) μ e
      (fun i => MvPolynomial.map (algebraMap A Λ) (f i))
      (baseChangedPresentation_ker_span φ hφ f hker).le
      (fun j => q (φ (MvPolynomial.X j))) (fun j => by simp [ψ, μ]) D
      (diagonalFibrePolynomialMap_difference φ q e f hf Δ hΔ) (q b)
    rw [hdet]
    exact hred
  have hb : b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hb0
  obtain ⟨b',hb'⟩ := Ideal.mem_span_singleton.mp hb
  exact ⟨b', by simpa only [Algebra.smul_def] using hb'⟩


variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (P : Ideal (𝓞 K)) [P.IsPrime]
attribute [local instance] actualResidueLocalFibreCoordinateAlgebra
  actualResidueLocalFibreCoordinateFinite actualResiduePrincipalOrderCommRing

/-- Original horizontal principal-order Tate primitivity. Its full square
presentation statement is inferred from the proved private calculation, using
actual arithmetic-fibre Artinianness. No hF or B_s-finiteness is supplied. -/
def actualHorizontalPrincipalOrder_diagonal_uniformizer_primitive
    (s : Localization.AtPrime P ⊗[𝓞 K] Γ(E.D,⊤))
    (hP : P ≠ ⊥) (π : Localization.AtPrime P) (hπ : Irreducible π) :=
  @principalUniformizer_primitive (Localization.AtPrime P)
    (Localization.AtPrime P ⊗[𝓞 K] Γ(E.D,⊤)) _ _ _ _ s π
    (actualHorizontalPrincipalOrder_uniformizerFibre_isArtinian C E P hP s π hπ)

end ArithCoh.Faltings.RiemannRochConstruction
