module

public import RequestProject.Jorgenson.ForwardHumbertThetaReindex
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Humbert theta splitting: complete, absolutely convergent infinite sums

In the period coordinates
  Omega = [[B,-B/2],[-B/2,(B+D)/4]],
with 0 < B.im and 0 < D.im, parity of the second integer index
splits the actual genus-two theta series into two products of
one-variable Jacobi theta series. No finite truncation or presumed
factorization is present as a hypothesis.

Mathlib's summable product and disjoint sum theorems supply Fubini
and index transport. This is uncompiled source: Lean/Lake unavailable.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHumbert

open Complex

/-- Integer-indexed genus-one theta 3 is summable on the upper half-plane. -/
theorem oneThetaThree_summable (Z : ℂ) (hZ : 0 < Z.im) :
    Summable (oneThetaThreeTerm Z) := by
  have hf : oneThetaThreeTerm Z =
      (fun n : ℤ => jacobiTheta₂_term n 0 Z) := by
    funext n
    exact oneThetaThreeTerm_jacobi Z n
  rw [hf]
  exact (summable_jacobiTheta₂_term_iff 0 Z).mpr hZ

/-- Half-characteristic theta 2 is summable on the upper half-plane. -/
theorem oneThetaTwo_summable (Z : ℂ) (hZ : 0 < Z.im) :
    Summable (oneThetaTwoTerm Z) := by
  have hf : oneThetaTwoTerm Z =
      (fun n : ℤ =>
        Complex.exp ((Real.pi : ℂ) * Complex.I * Z / 4) *
          jacobiTheta₂_term n (Z / 2) Z) := by
    funext n
    exact oneThetaTwoTerm_jacobi Z n
  rw [hf]
  exact ((summable_jacobiTheta₂_term_iff (Z / 2) Z).mpr hZ).mul_left _

/-- Absolute convergence of the even normal-Fourier sector. -/
theorem even_product_summable (B D : ℂ)
    (hB : 0 < B.im) (hD : 0 < D.im) :
    Summable (fun p : ℤ × ℤ =>
      oneThetaThreeTerm B p.1 * oneThetaThreeTerm D p.2) :=
  summable_mul_of_summable_norm
    (oneThetaThree_summable B hB).norm
    (oneThetaThree_summable D hD).norm

/-- Absolute convergence of the odd normal-Fourier sector. -/
theorem odd_product_summable (B D : ℂ)
    (hB : 0 < B.im) (hD : 0 < D.im) :
    Summable (fun p : ℤ × ℤ =>
      oneThetaTwoTerm B p.1 * oneThetaTwoTerm D p.2) :=
  summable_mul_of_summable_norm
    (oneThetaTwo_summable B hB).norm
    (oneThetaTwo_summable D hD).norm

/-- Restrictions of the original genus-two summand along the parity
equivalence are both summable. -/
theorem adaptedTheta_sector_summable (B D : ℂ)
    (hB : 0 < B.im) (hD : 0 < D.im) :
    Summable (fun p : ℤ × ℤ =>
      adaptedThetaTerm B D (parityLatticeEquiv (Sum.inl p))) ∧
    Summable (fun p : ℤ × ℤ =>
      adaptedThetaTerm B D (parityLatticeEquiv (Sum.inr p))) := by
  constructor
  · have hf :
        (fun p : ℤ × ℤ =>
          adaptedThetaTerm B D (parityLatticeEquiv (Sum.inl p))) =
        (fun p : ℤ × ℤ =>
          oneThetaThreeTerm B p.1 * oneThetaThreeTerm D p.2) := by
      funext p
      rcases p with ⟨l, k⟩
      simpa only [parityLatticeEquiv_even] using
        adaptedThetaTerm_even B D l k
    rw [hf]
    exact even_product_summable B D hB hD
  · have hf :
        (fun p : ℤ × ℤ =>
          adaptedThetaTerm B D (parityLatticeEquiv (Sum.inr p))) =
        (fun p : ℤ × ℤ =>
          oneThetaTwoTerm B p.1 * oneThetaTwoTerm D p.2) := by
      funext p
      rcases p with ⟨l, k⟩
      simpa only [parityLatticeEquiv_odd] using
        adaptedThetaTerm_odd B D l k
    rw [hf]
    exact odd_product_summable B D hB hD

/-- Equality of full absolutely convergent Z x Z theta sum
with two products of absolutely convergent one-dimensional sums. -/
theorem adaptedTheta_tsum_factorization (B D : ℂ)
    (hB : 0 < B.im) (hD : 0 < D.im) :
    adaptedTheta B D =
      (∑' n : ℤ, oneThetaThreeTerm B n) *
        (∑' n : ℤ, oneThetaThreeTerm D n) +
      (∑' n : ℤ, oneThetaTwoTerm B n) *
        (∑' n : ℤ, oneThetaTwoTerm D n) := by
  have he := (adaptedTheta_sector_summable B D hB hD).1
  have ho := (adaptedTheta_sector_summable B D hB hD).2
  have h3B := oneThetaThree_summable B hB
  have h3D := oneThetaThree_summable D hD
  have h2B := oneThetaTwo_summable B hB
  have h2D := oneThetaTwo_summable D hD
  calc
    adaptedTheta B D =
        ∑' s : Sum (ℤ × ℤ) (ℤ × ℤ),
          adaptedThetaTerm B D (parityLatticeEquiv s) := by
        unfold adaptedTheta
        rw [← Equiv.tsum_eq parityLatticeEquiv]
    _ = (∑' p : ℤ × ℤ,
          adaptedThetaTerm B D (parityLatticeEquiv (Sum.inl p))) +
        (∑' p : ℤ × ℤ,
          adaptedThetaTerm B D (parityLatticeEquiv (Sum.inr p))) := by
        exact he.tsum_sum ho
    _ = (∑' p : ℤ × ℤ,
          oneThetaThreeTerm B p.1 * oneThetaThreeTerm D p.2) +
        (∑' p : ℤ × ℤ,
          oneThetaTwoTerm B p.1 * oneThetaTwoTerm D p.2) := by
        congr 1
        · apply tsum_congr
          rintro ⟨l, k⟩
          simpa only [parityLatticeEquiv_even] using
            adaptedThetaTerm_even B D l k
        · apply tsum_congr
          rintro ⟨l, k⟩
          simpa only [parityLatticeEquiv_odd] using
            adaptedThetaTerm_odd B D l k
    _ = (∑' n : ℤ, oneThetaThreeTerm B n) *
          (∑' n : ℤ, oneThetaThreeTerm D n) +
        (∑' n : ℤ, oneThetaTwoTerm B n) *
          (∑' n : ℤ, oneThetaTwoTerm D n) := by
        rw [← tsum_mul_tsum_of_summable_norm h3B.norm h3D.norm,
          ← tsum_mul_tsum_of_summable_norm h2B.norm h2D.norm]

/-- Theta3 is Mathlib's actual Jacobi theta at zero. -/
theorem oneThetaThree_tsum_jacobi (Z : ℂ) :
    (∑' n : ℤ, oneThetaThreeTerm Z n) = jacobiTheta₂ 0 Z := by
  unfold jacobiTheta₂
  apply tsum_congr
  intro n
  exact oneThetaThreeTerm_jacobi Z n

/-- Theta2 is a shifted Jacobi theta, with the quarter factor. -/
theorem oneThetaTwo_tsum_jacobi (Z : ℂ) :
    (∑' n : ℤ, oneThetaTwoTerm Z n) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * Z / 4) *
        jacobiTheta₂ (Z / 2) Z := by
  simp_rw [oneThetaTwoTerm_jacobi]
  rw [tsum_mul_left]
  rfl

/-- Genus-two theta factorization, stated in genuine Mathlib Jacobi
functions. The geometric period-basis identification is not asserted. -/
theorem adaptedTheta_jacobi_factorization (B D : ℂ)
    (hB : 0 < B.im) (hD : 0 < D.im) :
    adaptedTheta B D =
      jacobiTheta₂ 0 B * jacobiTheta₂ 0 D +
      (Complex.exp ((Real.pi : ℂ) * Complex.I * B / 4) *
        jacobiTheta₂ (B / 2) B) *
      (Complex.exp ((Real.pi : ℂ) * Complex.I * D / 4) *
        jacobiTheta₂ (D / 2) D) := by
  rw [adaptedTheta_tsum_factorization B D hB hD]
  rw [oneThetaThree_tsum_jacobi B, oneThetaThree_tsum_jacobi D,
    oneThetaTwo_tsum_jacobi B, oneThetaTwo_tsum_jacobi D]

end ArithCoh.Jorgenson.ForwardHumbert
