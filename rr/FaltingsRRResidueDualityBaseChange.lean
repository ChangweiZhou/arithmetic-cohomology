import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The actual complete-intersection presentation after coefficient base change

The fibre argument needs the kernel of Λ[X] → Λ ⊗[A] B. Right exactness of
tensor products produces that kernel from the original presentation; no
flatness of Λ and no independently assumed special-fibre presentation is used.
-/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace ArithCoh.Faltings.ResidueDuality

variable {A Λ B σ : Type*} [CommRing A] [CommRing Λ] [CommRing B]
  [Algebra A Λ] [Algebra A B]

private theorem tensorExtension_ker {P : Type*} [CommRing P] [Algebra A P]
    (φ : P →ₐ[A] B) (hφ : Function.Surjective φ) :
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id A Λ) φ) =
      (RingHom.ker φ).map
        (Algebra.TensorProduct.includeRight : P →ₐ[A] Λ ⊗[A] P) := by
  exact Algebra.TensorProduct.lTensor_ker φ hφ

private theorem tensorExtension_scalarMap {P : Type*} [CommRing P] [Algebra A P]
    (φ : P →ₐ[A] B) (z : Λ ⊗[A] P) :
    Algebra.TensorProduct.map (AlgHom.id Λ Λ) φ z =
      Algebra.TensorProduct.map (AlgHom.id A Λ) φ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul l p => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem kernel_comp_equiv {R S T : Type*}
    [CommRing R] [CommRing S] [CommRing T]
    (g : R →+* T) (e : R ≃+* S) :
    RingHom.ker (g.comp e.symm.toRingHom) = (RingHom.ker g).map e.toRingHom := by
  change _ = (RingHom.ker g).map (e : R →+* S)
  rw [Ideal.map_comap_of_equiv]
  rfl

/-- Base change of the genuine polynomial presentation. -/
noncomputable def baseChangedPresentation (φ : MvPolynomial σ A →ₐ[A] B) :
    MvPolynomial σ Λ →ₐ[Λ] Λ ⊗[A] B :=
  (Algebra.TensorProduct.map (AlgHom.id Λ Λ) φ).comp
    (MvPolynomial.algebraTensorAlgEquiv (σ := σ) A Λ).symm.toAlgHom

@[simp] theorem baseChangedPresentation_map (φ : MvPolynomial σ A →ₐ[A] B)
    (p : MvPolynomial σ A) :
    baseChangedPresentation (Λ := Λ) φ (MvPolynomial.map (algebraMap A Λ) p) =
      (1 : Λ) ⊗ₜ[A] φ p := by
  simp [baseChangedPresentation]

@[simp] theorem baseChangedPresentation_X (φ : MvPolynomial σ A →ₐ[A] B)
    (s : σ) :
    baseChangedPresentation (Λ := Λ) φ (MvPolynomial.X s) =
      (1 : Λ) ⊗ₜ[A] φ (MvPolynomial.X s) := by
  simp [baseChangedPresentation]

theorem baseChangedPresentation_surjective (φ : MvPolynomial σ A →ₐ[A] B)
    (hφ : Function.Surjective φ) :
    Function.Surjective (baseChangedPresentation (Λ := Λ) φ) :=
  by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul l b =>
      obtain ⟨p, rfl⟩ := hφ b
      refine ⟨MvPolynomial.C l * MvPolynomial.map (algebraMap A Λ) p, ?_⟩
      rw [map_mul, baseChangedPresentation_map]
      have hC : baseChangedPresentation (Λ := Λ) φ (MvPolynomial.C l) =
          l ⊗ₜ[A] (1 : B) := (baseChangedPresentation (Λ := Λ) φ).commutes l
      rw [hC, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p + q, map_add _ _ _⟩

/-- Kernel transport through the actual polynomial/tensor equivalence. -/
theorem baseChangedPresentation_ker (φ : MvPolynomial σ A →ₐ[A] B)
    (hφ : Function.Surjective φ) :
    RingHom.ker (baseChangedPresentation (Λ := Λ) φ) =
      (RingHom.ker φ).map (MvPolynomial.map (algebraMap A Λ)) := by
  let e := (MvPolynomial.algebraTensorAlgEquiv (σ := σ) A Λ).toRingEquiv
  have hker := tensorExtension_ker (A := A) (Λ := Λ) (B := B) (P := MvPolynomial σ A) φ hφ
  have hcomp : (baseChangedPresentation (Λ := Λ) φ).toRingHom =
      (Algebra.TensorProduct.map (AlgHom.id A Λ) φ).toRingHom.comp e.symm.toRingHom := by
    apply RingHom.ext
    intro p
    exact tensorExtension_scalarMap (A := A) (Λ := Λ) (B := B) φ (e.symm p)
  have he : RingHom.ker (baseChangedPresentation (Λ := Λ) φ) =
      (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id A Λ) φ)).map e.toRingHom := by
    calc
      RingHom.ker (baseChangedPresentation (Λ := Λ) φ) =
          RingHom.ker (baseChangedPresentation (Λ := Λ) φ).toRingHom := rfl
      _ = RingHom.ker ((Algebra.TensorProduct.map (AlgHom.id A Λ) φ).toRingHom.comp
          e.symm.toRingHom) := congrArg RingHom.ker hcomp
      _ = _ := kernel_comp_equiv _ e
  rw [he, hker]
  have hm := Ideal.map_map
    (Algebra.TensorProduct.includeRight : MvPolynomial σ A →ₐ[A]
      Λ ⊗[A] MvPolynomial σ A).toRingHom e.toRingHom
      (I := RingHom.ker φ)
  calc
    _ = (RingHom.ker φ).map (e.toRingHom.comp
        (Algebra.TensorProduct.includeRight : MvPolynomial σ A →ₐ[A]
          Λ ⊗[A] MvPolynomial σ A).toRingHom) := hm
    _ = _ := by
      congr 1
      apply RingHom.ext
      intro p
      simp [e, Algebra.TensorProduct.includeRight]

/-- A complete-intersection generating family stays the complete kernel after
arbitrary coefficient base change, even in the nonreduced special fibre. -/
theorem baseChangedPresentation_ker_span {ι : Type*}
    (φ : MvPolynomial σ A →ₐ[A] B) (hφ : Function.Surjective φ)
    (f : ι → MvPolynomial σ A)
    (hker : RingHom.ker φ = Ideal.span (Set.range f)) :
    RingHom.ker (baseChangedPresentation (Λ := Λ) φ) =
      Ideal.span (Set.range fun i => MvPolynomial.map (algebraMap A Λ) (f i)) := by
  rw [baseChangedPresentation_ker φ hφ, hker, Ideal.map_span]
  congr 1
  exact (Set.range_comp' _ _).symm

end ArithCoh.Faltings.ResidueDuality
