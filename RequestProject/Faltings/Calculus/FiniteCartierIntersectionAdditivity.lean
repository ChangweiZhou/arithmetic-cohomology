module

public import RequestProject.Faltings.Calculus.FiniteCartierIntersection
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Length
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Faltings 1984 §2 — local Cartier intersection is additive

This is a geometric, not numerical, step toward the finite part of the
Arakelov intersection pairing.  For three actual local Cartier equations
`f`, `g`, `d` on the same scheme chart, the relevant restriction sequence is

  0 → A/(f,d) -- ×g --> A/(fg,d) → A/(g,d) → 0.

It is *not* exact for arbitrary equations; injectivity needs `g` to be a
nonzerodivisor on `A/(d)`.  We establish that property from the given
regularity hypothesis rather than assuming exactness or the length formula.
The resulting equality of genuine module lengths is

  length_A A/(fg,d) = length_A A/(f,d) + length_A A/(g,d).

Global finite support, multiplication by log q_v, principal divisor
vanishing, and the archimedean pairing are separate §2 obligations.
-/

@[expose] public noncomputable section
open AlgebraicGeometry

namespace ArithCoh.Faltings.Calculus
open ArithCoh.Mumford.SurfaceCartierIntersection

variable (A : Type*) [CommRing A]

/-- Regularity modulo the actual second Cartier divisor gives the ideal
colon cancellation needed for divisor additivity. -/
theorem finiteCartier_cancel_mod_second (f g d a : A)
    (hg : IsRegular (Ideal.Quotient.mk (firstIdeal A d) g))
    (ha : g * a ∈ intersectionIdeal A (f * g) d) :
    a ∈ intersectionIdeal A f d := by
  obtain ⟨c, e, he⟩ := Ideal.mem_span_pair.mp ha
  let π : A →+* (A ⧸ firstIdeal A d) := Ideal.Quotient.mk (firstIdeal A d)
  have hπd : π d = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton d))
  have hπ : π (g * a) = π (c * (f * g)) := by
    rw [← he]
    simp only [map_add, map_mul, hπd, mul_zero, add_zero]
  have hcancel : π a = π (c * f) := by
    apply hg.left
    change π g * π a = π g * π (c * f)
    calc
      π g * π a = π (g * a) := (map_mul π g a).symm
      _ = π (c * (f * g)) := hπ
      _ = π (g * (c * f)) := by congr 1; ring
      _ = π g * π (c * f) := map_mul π g (c * f)
  have hdiff : a - c * f ∈ firstIdeal A d := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := congrArg (fun z : A ⧸ firstIdeal A d => z - π (c * f)) hcancel
    simpa only [← map_sub, sub_self] using h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hdiff
  exact Ideal.mem_span_pair.mpr ⟨c, b, by rw [hb]; ring⟩

/-- The first morphism of the *actual* two-divisor restriction sequence.
It is multiplication by the second added divisor equation `g` in the
quotient `A/(fg,d)`. -/
def finiteCartierProductMultiplication (f g d : A) :
    (A ⧸ intersectionIdeal A f d) →ₗ[A]
      (A ⧸ intersectionIdeal A (f * g) d) := by
  let J := intersectionIdeal A (f * g) d
  let h : A →ₗ[A] A ⧸ J := (Ideal.Quotient.mkₐ A J).toLinearMap.comp
    (g • LinearMap.id)
  have hm : (intersectionIdeal A f d : Submodule A A) ≤ LinearMap.ker h := by
    change Submodule.span A {f, d} ≤ LinearMap.ker h
    apply Submodule.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hfx | hdx
    · subst x
      change Ideal.Quotient.mk J (g * f) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_span_pair.mpr ⟨1, 0, by ring⟩
    · have : x = d := Set.mem_singleton_iff.mp hdx
      subst x
      change Ideal.Quotient.mk J (g * d) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_span_pair.mpr ⟨0, g, by ring⟩
  exact (intersectionIdeal A f d).liftQ h hm

@[simp] theorem finiteCartierProductMultiplication_mk (f g d a : A) :
    finiteCartierProductMultiplication A f g d
      (Ideal.Quotient.mk (intersectionIdeal A f d) a) =
      Ideal.Quotient.mk (intersectionIdeal A (f * g) d) (g * a) := rfl

/-- The ideal inclusion is proved from actual equations. -/
theorem finiteCartierProductIdeal_le (f g d : A) :
    intersectionIdeal A (f * g) d ≤ intersectionIdeal A g d := by
  apply Ideal.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with hfg | hd
  · subst x
    exact Ideal.mem_span_pair.mpr ⟨f, 0, by ring⟩
  · have : x = d := Set.mem_singleton_iff.mp hd
    subst x
    exact Ideal.mem_span_pair.mpr ⟨0, 1, by ring⟩

/-- The second morphism is the actual ring quotient projection. -/
def finiteCartierProductProjection (f g d : A) :
    (A ⧸ intersectionIdeal A (f * g) d) →ₗ[A]
      (A ⧸ intersectionIdeal A g d) :=
  (Ideal.Quotient.factorₐ A (finiteCartierProductIdeal_le A f g d)).toLinearMap

@[simp] theorem finiteCartierProductProjection_mk (f g d a : A) :
    finiteCartierProductProjection A f g d
      (Ideal.Quotient.mk (intersectionIdeal A (f * g) d) a) =
      Ideal.Quotient.mk (intersectionIdeal A g d) a := rfl

/-- The composite of the two actual quotient maps vanishes. -/
theorem finiteCartierProduct_comp_eq_zero (f g d : A) :
    (finiteCartierProductProjection A f g d).comp
      (finiteCartierProductMultiplication A f g d) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.comp_apply, finiteCartierProductMultiplication_mk,
    finiteCartierProductProjection_mk]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_pair.mpr ⟨a, 0, by ring⟩

/-- The multiplication map is injective, *proved from* regularity on the
original Cartier quotient.  We do not assume a short exact row. -/
theorem finiteCartierProductMultiplication_injective (f g d : A)
    (hg : IsRegular (Ideal.Quotient.mk (firstIdeal A d) g)) :
    Function.Injective (finiteCartierProductMultiplication A f g d) := by
  intro x y hxy
  have hsub : finiteCartierProductMultiplication A f g d (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x - y)
  have ham : g * a ∈ intersectionIdeal A (f * g) d := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh := congrArg (finiteCartierProductMultiplication A f g d) ha
    rw [finiteCartierProductMultiplication_mk] at hh
    exact hh.trans hsub
  have ha0 := finiteCartier_cancel_mod_second A f g d a hg ham
  have hzero : x - y = 0 := by
    rw [← ha]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha0
  exact sub_eq_zero.mp hzero

/-- The second quotient map is automatically surjective. -/
theorem finiteCartierProductProjection_surjective (f g d : A) :
    Function.Surjective (finiteCartierProductProjection A f g d) := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk (intersectionIdeal A (f * g) d) a,
    finiteCartierProductProjection_mk A f g d a⟩

/-- Exactness in the middle is proved directly from the generated ideal,
not from a supplied short-exact datum. -/
theorem finiteCartierProduct_exact (f g d : A) :
    Function.Exact (finiteCartierProductMultiplication A f g d)
      (finiteCartierProductProjection A f g d) := by
  rw [LinearMap.exact_iff]
  symm
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy⟩ := hx
    rw [← hy]
    exact LinearMap.mem_ker.mpr
      (LinearMap.congr_fun (finiteCartierProduct_comp_eq_zero A f g d) y)
  · intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have ha : a ∈ intersectionIdeal A g d := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact (finiteCartierProductProjection_mk A f g d a).symm.trans
        (LinearMap.mem_ker.mp hx)
    obtain ⟨c, e, hce⟩ := Ideal.mem_span_pair.mp ha
    refine ⟨Ideal.Quotient.mk (intersectionIdeal A f d) c, ?_⟩
    rw [finiteCartierProductMultiplication_mk]
    have hd : Ideal.Quotient.mk (intersectionIdeal A (f * g) d) (e * d) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_span_pair.mpr ⟨0, e, by ring⟩
    calc
      Ideal.Quotient.mk (intersectionIdeal A (f * g) d) (g * c) =
          Ideal.Quotient.mk (intersectionIdeal A (f * g) d) (c * g + e * d) := by
            rw [map_add, hd]
            simp [mul_comm]
      _ = Ideal.Quotient.mk (intersectionIdeal A (f * g) d) a := congrArg _ hce

/-- Actual length additivity, including the potentially infinite case.
This is the finite-intersection bilinearity law for a product of local
Cartier equations intersecting a fixed second divisor properly. -/
theorem finiteCartierIntersectionLength_mul_left (f g d : A)
    (hg : IsRegular (Ideal.Quotient.mk (firstIdeal A d) g)) :
    finiteCartierIntersectionLength A (f * g) d =
      finiteCartierIntersectionLength A f d + finiteCartierIntersectionLength A g d :=
  Module.length_eq_add_of_exact
    (finiteCartierProductMultiplication A f g d)
    (finiteCartierProductProjection A f g d)
    (finiteCartierProductMultiplication_injective A f g d hg)
    (finiteCartierProductProjection_surjective A f g d)
    (finiteCartierProduct_exact A f g d)

/-- Additivity in the other divisor follows from the *proved geometric
symmetry* of intersection quotients, not from an assumed symmetric pairing. -/
theorem finiteCartierIntersectionLength_mul_right (d f g : A)
    (hg : IsRegular (Ideal.Quotient.mk (firstIdeal A d) g)) :
    finiteCartierIntersectionLength A d (f * g) =
      finiteCartierIntersectionLength A d f + finiteCartierIntersectionLength A d g := by
  rw [finiteCartierIntersectionLength_swap A d (f * g),
    finiteCartierIntersectionLength_mul_left A f g d hg,
    finiteCartierIntersectionLength_swap A f d,
    finiteCartierIntersectionLength_swap A g d]

end ArithCoh.Faltings.Calculus
