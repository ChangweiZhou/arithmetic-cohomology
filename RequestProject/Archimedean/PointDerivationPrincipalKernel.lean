module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Analysis.Complex.Basic

/-! A genuine principal point ideal forces its equation to have nonzero
first derivative. This removes a separate cotangent-generation premise from
the later original Cartier-equation consumer. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean

/-- Every section differs from its actual point value by a multiple of the
Cartier equation. The Leibniz law then forbids a normalized point derivation
from vanishing on that equation. -/
theorem pointDerivation_ne_zero_on_principal_kernel
    {A : Type*} [CommRing A] [Algebra ℂ A]
    (ε : A →ₐ[ℂ] ℂ) (t x : A)
    (hker : RingHom.ker ε.toRingHom = Ideal.span {t}) :
    letI : Module A ℂ := ε.toRingHom.toModule
    ∀ D : Derivation ℂ A ℂ, D x = 1 → D t ≠ 0 := by
  letI : Module A ℂ := ε.toRingHom.toModule
  intro D hx hdt
  have ht : ε t = 0 := by
    change t ∈ RingHom.ker ε.toRingHom
    rw [hker]
    exact Ideal.subset_span (Set.mem_singleton t)
  have hdiff : x - algebraMap ℂ A (ε x) ∈ Ideal.span {t} := by
    rw [← hker]
    change ε (x - algebraMap ℂ A (ε x)) = 0
    simp
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hdiff
  have hd := congrArg D hb
  rw [D.leibniz, map_sub, D.map_algebraMap, sub_zero, hx] at hd
  change ε b * D t + ε t * D b = 1 at hd
  rw [hdt, ht, mul_zero, zero_mul, add_zero] at hd
  exact zero_ne_one hd

end ArithCoh.Archimedean
