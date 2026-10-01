module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Integer-degree pieces inside an actual localization

For an N-graded ring and a multiplicative set, the degree-n piece consists of zero
and actual fractions whose numerator degree minus denominator degree is n. It is
a module over Mathlib's existing degree-zero homogeneous localization. This is
an algebraic construction only: no sheaf or sheaf-cohomology claim is made.
-/

@[expose] public section

noncomputable section

open HomogeneousLocalization SetLike

namespace ArithCoh.ProjectiveTwists

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] (S : Submonoid A)

/-- The honest homogeneous-fraction condition in the ambient localization.
Zero is included in every degree, including negative degrees before inversion. -/
def IsLocalizedDegree (n : ℤ) (x : Localization S) : Prop :=
  x = 0 ∨ ∃ (a : A) (b : S) (i j : ℕ),
    a ∈ 𝒜 i ∧ (b : A) ∈ 𝒜 j ∧ (i : ℤ) - (j : ℤ) = n ∧ x = Localization.mk a b

/-- Closure under addition follows from common denominators and equal degree differences. -/
theorem isLocalizedDegree_add {n : ℤ} {x y : Localization S}
    (hx : IsLocalizedDegree 𝒜 S n x) (hy : IsLocalizedDegree 𝒜 S n y) :
    IsLocalizedDegree 𝒜 S n (x + y) := by
  rcases hx with rfl | ⟨a, b, i, j, ha, hb, hij, rfl⟩
  · simpa only [zero_add] using hy
  rcases hy with rfl | ⟨c, d, k, l, hc, hd, hkl, rfl⟩
  · simpa only [add_zero] using (Or.inr ⟨a, b, i, j, ha, hb, hij, rfl⟩ :
      IsLocalizedDegree 𝒜 S n (Localization.mk a b))
  have heq : l + i = j + k := by omega
  refine Or.inr ⟨(b : A) * c + (d : A) * a, b * d, j + k, j + l, ?_, ?_, ?_, ?_⟩
  · exact add_mem (GradedMul.mul_mem hb hc) (heq ▸ GradedMul.mul_mem hd ha)
  · exact GradedMul.mul_mem hb hd
  · omega
  · exact Localization.add_mk a b c d

/-- Multiplication adds the actual degree differences. -/
theorem isLocalizedDegree_mul {m n : ℤ} {x y : Localization S}
    (hx : IsLocalizedDegree 𝒜 S m x) (hy : IsLocalizedDegree 𝒜 S n y) :
    IsLocalizedDegree 𝒜 S (m + n) (x * y) := by
  rcases hx with rfl | ⟨a, b, i, j, ha, hb, hij, rfl⟩
  · exact Or.inl (zero_mul _)
  rcases hy with rfl | ⟨c, d, k, l, hc, hd, hkl, rfl⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨a * c, b * d, i + k, j + l,
    GradedMul.mul_mem ha hc, GradedMul.mul_mem hb hd, ?_, ?_⟩
  · omega
  · exact Localization.mk_mul a c b d

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- Mathlib's homogeneous localization embeds into the actual degree-zero piece. -/
theorem val_isLocalizedDegree_zero (r : HomogeneousLocalization 𝒜 S) :
    IsLocalizedDegree 𝒜 S 0 r.val := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective r
  exact Or.inr ⟨c.num, ⟨c.den, c.den_mem⟩, c.deg, c.deg,
    c.num.2, c.den.2, by omega, rfl⟩

/-- Actual degree-n fractions form a module over the existing degree-zero ring. -/
def localizedDegree (n : ℤ) :
    Submodule (HomogeneousLocalization 𝒜 S) (Localization S) where
  carrier := {x | IsLocalizedDegree 𝒜 S n x}
  zero_mem' := Or.inl rfl
  add_mem' := isLocalizedDegree_add 𝒜 S
  smul_mem' r x hx := by
    change IsLocalizedDegree 𝒜 S n (r.val * x)
    simpa only [zero_add] using
      isLocalizedDegree_mul 𝒜 S (val_isLocalizedDegree_zero 𝒜 S r) hx

@[simp]
theorem mem_localizedDegree {n : ℤ} {x : Localization S} :
    x ∈ localizedDegree 𝒜 S n ↔ IsLocalizedDegree 𝒜 S n x := Iff.rfl

/-- The canonical map from the pre-existing degree-zero localization. -/
def degreeZeroMap : HomogeneousLocalization 𝒜 S →ₗ[HomogeneousLocalization 𝒜 S]
    localizedDegree 𝒜 S 0 :=
  (Algebra.linearMap (HomogeneousLocalization 𝒜 S) (Localization S)).codRestrict
    (localizedDegree 𝒜 S 0) (val_isLocalizedDegree_zero 𝒜 S)

/-- This map is bijective: the new zero piece agrees with the existing ring,
including its canonical module action, rather than choosing an unrelated copy. -/
theorem degreeZeroMap_bijective : Function.Bijective (degreeZeroMap 𝒜 S) := by
  constructor
  · intro r s h
    exact HomogeneousLocalization.val_injective S (congrArg Subtype.val h)
  · intro x
    rcases x.2 with hx | ⟨a, b, i, j, ha, hb, hij, hx⟩
    · refine ⟨0, Subtype.ext ?_⟩
      change (0 : HomogeneousLocalization 𝒜 S).val = x.1
      simpa using hx.symm
    · have heq : i = j := by omega
      subst j
      let c : HomogeneousLocalization.NumDenSameDeg 𝒜 S :=
        { deg := i, num := ⟨a, ha⟩, den := ⟨b, hb⟩, den_mem := b.2 }
      refine ⟨HomogeneousLocalization.mk c, Subtype.ext ?_⟩
      change Localization.mk a b = x.1
      exact hx.symm

/-- The zero-degree component is canonically the existing homogeneous localization. -/
def degreeZeroEquiv : HomogeneousLocalization 𝒜 S ≃ₗ[HomogeneousLocalization 𝒜 S]
    localizedDegree 𝒜 S 0 :=
  LinearEquiv.ofBijective (degreeZeroMap 𝒜 S) (degreeZeroMap_bijective 𝒜 S)

end ArithCoh.ProjectiveTwists
