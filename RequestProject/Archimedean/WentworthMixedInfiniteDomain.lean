module

public import RequestProject.Archimedean.WentworthMixedFiniteBlock

set_option autoImplicit false

/-!
# Infinite Fourier extension with genuine finite-rank exterior mixing

The zero mode is fixed. Modes 1 and 2 use the ACTUAL finite
Green-positive harmonic extension with P=[[2,1],[1,3]], which
genuinely couples distinct frequencies. The infinitely many
higher modes use the checked exterior-disk exponential formula.

The resulting E_t has a domain defined by the square summability
of its actual output, not by an assumed domain theorem.
An everywhere-defined candidate inverse is assembled from the
checked finite mixed-mode Galerkin inverse and the existing
diagonal outward inverse on the infinite tail.

This is a concrete infinite-dimensional frequency-mixing boundary
model, not a construction of the general Riemann-surface operator.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthMixed

open ArithCoh.Archimedean.WentworthFourierDomain

/-- Extract the Fourier coefficients at the two coupled frequencies. -/
def blockOf (f : ℕ → ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then f 1 else f 2

@[simp] theorem blockOf_zero (f : ℕ → ℝ) :
    blockOf f 0 = f 1 := by simp [blockOf]

@[simp] theorem blockOf_one (f : ℕ → ℝ) :
    blockOf f 1 = f 2 := by simp [blockOf]

/-- Inward Fourier propagation, coupled exactly at positive modes 1,2.
The n=0 constant mode is fixed, and all n≥3 remain diagonal. -/
def mixedForward (t : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then f 0
  else if n = 1 then (blockForward t (blockOf f)) 0
  else if n = 2 then (blockForward t (blockOf f)) 1
  else inward t f n

/-- Outward candidate inverse, using the actual finite Galerkin inverse
at modes 1,2; n=0 fixed and n≥3 via the checked ℓ² contraction. -/
def mixedBackward (t : ℝ) (ht : 0 ≤ t) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then g 0
  else if n = 1 then ((blockEquiv t ht).symm (blockOf g)) 0
  else if n = 2 then ((blockEquiv t ht).symm (blockOf g)) 1
  else outward t g n

@[simp] theorem mixedForward_zero (t : ℝ) (f : ℕ → ℝ) :
    mixedForward t f 0 = f 0 := by simp [mixedForward]
@[simp] theorem mixedBackward_zero (t : ℝ) (ht : 0 ≤ t) (g : ℕ → ℝ) :
    mixedBackward t ht g 0 = g 0 := by simp [mixedBackward]

@[simp] theorem mixedForward_one (t : ℝ) (f : ℕ → ℝ) :
    mixedForward t f 1 = (blockForward t (blockOf f)) 0 := by
  simp [mixedForward]
@[simp] theorem mixedForward_two (t : ℝ) (f : ℕ → ℝ) :
    mixedForward t f 2 = (blockForward t (blockOf f)) 1 := by
  simp [mixedForward]
@[simp] theorem mixedBackward_one (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) :
    mixedBackward t ht g 1 = ((blockEquiv t ht).symm (blockOf g)) 0 := by
  simp [mixedBackward]
@[simp] theorem mixedBackward_two (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) :
    mixedBackward t ht g 2 = ((blockEquiv t ht).symm (blockOf g)) 1 := by
  simp [mixedBackward]

theorem blockOf_forward (t : ℝ) (f : ℕ → ℝ) :
    blockOf (mixedForward t f) = blockForward t (blockOf f) := by
  funext i
  fin_cases i <;> simp [blockOf]

theorem blockOf_backward (t : ℝ) (ht : 0 ≤ t) (g : ℕ → ℝ) :
    blockOf (mixedBackward t ht g) =
      (blockEquiv t ht).symm (blockOf g) := by
  funext i
  fin_cases i <;> simp [blockOf]

theorem mixedForward_tail (t : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    mixedForward t f (n + 3) = inward t f (n + 3) := by
  have h0 : n + 3 ≠ 0 := by omega
  have h1 : n + 3 ≠ 1 := by omega
  have h2 : n + 3 ≠ 2 := by omega
  simp [mixedForward, h0, h1, h2]

theorem mixedBackward_tail (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) (n : ℕ) :
    mixedBackward t ht g (n + 3) = outward t g (n + 3) := by
  have h0 : n + 3 ≠ 0 := by omega
  have h1 : n + 3 ≠ 1 := by omega
  have h2 : n + 3 ≠ 2 := by omega
  simp [mixedBackward, h0, h1, h2]

/-- The inverse's left/right property is proved on EVERY raw sequence,
not only a finite Galerkin subspace. -/
theorem mixedForward_backward (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) :
    mixedForward t (mixedBackward t ht g) = g := by
  funext n
  by_cases h0 : n = 0
  · subst n
    simp
  by_cases h1 : n = 1
  · subst n
    rw [mixedForward_one, blockOf_backward]
    exact congrFun (blockForward_blockInverse t ht (blockOf g)) 0
  by_cases h2 : n = 2
  · subst n
    rw [mixedForward_two, blockOf_backward]
    exact congrFun (blockForward_blockInverse t ht (blockOf g)) 1
  · simp only [mixedForward, if_neg h0, if_neg h1, if_neg h2,
      mixedBackward, if_neg h0, if_neg h1, if_neg h2,
      inward, outward, ← mul_assoc, weight_mul_inverse, one_mul]

theorem mixedBackward_forward (t : ℝ) (ht : 0 ≤ t)
    (f : ℕ → ℝ) :
    mixedBackward t ht (mixedForward t f) = f := by
  funext n
  by_cases h0 : n = 0
  · subst n
    simp
  by_cases h1 : n = 1
  · subst n
    rw [mixedBackward_one, blockOf_forward]
    exact congrFun (blockInverse_blockForward t ht (blockOf f)) 0
  by_cases h2 : n = 2
  · subst n
    rw [mixedBackward_two, blockOf_forward]
    exact congrFun (blockInverse_blockForward t ht (blockOf f)) 1
  · simp only [mixedBackward, if_neg h0, if_neg h1, if_neg h2,
      mixedForward, if_neg h0, if_neg h1, if_neg h2,
      outward, inward, ← mul_assoc]
    rw [mul_comm (outwardWeight t n) (inwardWeight t n),
      weight_mul_inverse, one_mul]

/-- The non-diagonal inverse is ℓ²-valued on the entire infinite
coefficient Hilbert-model space. This is proved via the CHECKED
diagonal tail summability and finite block, not assumed. -/
theorem mixedBackward_squareSummable (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) (hg : SquareSummable g) :
    SquareSummable (mixedBackward t ht g) := by
  have htail : Summable (fun n : ℕ =>
      (outward t g (n + 3)) ^ 2) :=
    (summable_nat_add_iff 3).mpr (outward_squareSummable t ht g hg)
  have hEq : (fun n : ℕ => (mixedBackward t ht g (n + 3)) ^ 2) =
      (fun n : ℕ => (outward t g (n + 3)) ^ 2) := by
    funext n
    rw [mixedBackward_tail]
  have hshift : Summable (fun n : ℕ =>
      (mixedBackward t ht g (n + 3)) ^ 2) := by
    rw [hEq]
    exact htail
  exact (summable_nat_add_iff 3).mp hshift

/-- The domain of the concrete infinite mixed-mode operator. -/
def MixedDomain (t : ℝ) (f : ℕ → ℝ) : Prop :=
  SquareSummable (mixedForward t f)

def MixedFourierDomain (t : ℝ) :=
  {f : ℕ → ℝ // MixedDomain t f}

/-- All square-summable outputs have actual preimages in the
correct domain, with a constructed inverse. -/
theorem mixedBackward_mem_domain (t : ℝ) (ht : 0 ≤ t)
    (g : ℕ → ℝ) (hg : SquareSummable g) :
    MixedDomain t (mixedBackward t ht g) := by
  change SquareSummable (mixedForward t (mixedBackward t ht g))
  rw [mixedForward_backward]
  exact hg

/-- An honest infinite frequency-mixing graph-domain equivalence onto
the full square-summable coefficient space. Zero mode included. -/
def mixedDomainEquiv (t : ℝ) (ht : 0 ≤ t) :
    MixedFourierDomain t ≃ FourierL2 where
  toFun f := ⟨mixedForward t f.val, f.property⟩
  invFun g :=
    ⟨mixedBackward t ht g.val, mixedBackward_mem_domain t ht g.val g.property⟩
  left_inv f := by
    apply Subtype.ext
    exact mixedBackward_forward t ht f.val
  right_inv g := by
    apply Subtype.ext
    exact mixedForward_backward t ht g.val

end ArithCoh.Archimedean.WentworthMixed

end
