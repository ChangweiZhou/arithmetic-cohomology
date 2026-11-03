import RequestProject.Parshin.PicardCanonicalPetri.ChartProducer
import Mathlib.RingTheory.Ideal.Colon
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardCanonicalPetri
variable {R A K : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup K] [Module R K]

/-- Finite generation is transported from the constructed cyclic quotient. -/
theorem petriLine_finite (e : A ≃ₗ[R] R) (f : K ≃ₗ[R] R)
    (j : A →ₗ[R] K) (u : Rˣ) (s : R)
    (h : ∀ x, f (j x) = (u : R) * s^2 * e x) :
    Module.Finite R (K ⧸ LinearMap.range j) :=
  Module.Finite.equiv (petriLineCokernelEquiv e f j u s h).symm

/-- The whole quotient is killed by the same s^2, not just pointwise torsion. -/
theorem petriLine_annihilated (e : A ≃ₗ[R] R) (f : K ≃ₗ[R] R)
    (j : A →ₗ[R] K) (u : Rˣ) (s : R)
    (h : ∀ x, f (j x) = (u : R) * s^2 * e x)
    (x : K ⧸ LinearMap.range j) : s^2 • x = 0 := by
  let q := petriLineCokernelEquiv e f j u s h
  have ha : s^2 ∈ Module.annihilator R (R ⧸ Ideal.span {s^2}) := by
    rw [Ideal.annihilator_quotient]
    exact Ideal.mem_span_singleton_self _
  apply q.injective
  simpa only [map_smul, map_zero] using (Module.mem_annihilator.mp ha) (q x)

/-- Generic nonvanishing gives an actual injective local line map. -/
theorem petriLine_injective [IsDomain R] (e : A ≃ₗ[R] R) (f : K ≃ₗ[R] R)
    (j : A →ₗ[R] K) (u : Rˣ) (s : R) (hs : s ≠ 0)
    (h : ∀ x, f (j x) = (u : R) * s^2 * e x) : Function.Injective j := by
  intro x y hxy
  apply e.injective
  have hh := congrArg f hxy
  rw [h x, h y] at hh
  exact mul_left_cancel₀ (mul_ne_zero u.ne_zero (pow_ne_zero _ hs)) hh
end ArithCoh.Parshin.PicardCanonicalPetri
