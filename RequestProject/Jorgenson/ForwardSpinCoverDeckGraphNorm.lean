module

public import RequestProject.Jorgenson.ForwardSpinCoverDeckFourierCore
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Positivity

/-!
# ORIGINAL scalar/spin cover: exact weighted Fourier GRAPH-domain splitting

The previous source constructs the true deck involution and its
positive/negative Fourier coefficient lifts, intertwined by the original
covering Laplacian eigenvalue multiplier. To bridge from algebraic
finite-frequency modes to CLOSED operators one also needs their
weighted graph-norm domain.

Here the scalar/spin graph mass is the LITERAL nonnegative Fourier
quantity
   (1+lambda(p)^2)*|coefficient(p)|^2.
Its finite tsum is exactly the squared Hilbert graph norm of the
spectral diagonal multiplier. No formal "graph norm equality"
is supplied by the caller.

An exact parity/shear reindex identifies the summability domain
of the original covering multiplier with the product of the base
scalar and matching nontrivial twisted Fourier graph domains.
The equality of their actual real graph-norm-squared tsums is
proved by the previous genuine cover/base and cover/spin
pointwise eigenvalue identities.

This provides an ORIGINAL weighted-l2 graph-domain producer.
It does not construct the geometric quotient/deck L2 isometry,
the closed twisted Dolbeault graph or the Quillen determinant
line; those remain explicit mathematical gaps.

Uncompiled source-level Lean only; NO Lean/Lake compilation or CI.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Reindexing the ACTUAL original cover integer lattice by its
previously constructed global x/y/diagonal parity equivalence. -/
theorem originalCoverParity_summable_iff
    (c : SpinDoubleCoverKind) (g : ℤ × ℤ → ℝ) :
    Summable g ↔
      Summable (fun p : ℤ × ℤ =>
        g (spinDoubleCoverParityEquiv c (.inl p))) ∧
      Summable (fun p : ℤ × ℤ =>
        g (spinDoubleCoverParityEquiv c (.inr p))) := by
  let E := spinDoubleCoverParityEquiv c
  constructor
  · intro hg
    constructor
    · apply hg.comp_injective
      intro p q he
      exact Sum.inl_injective (E.injective he)
    · apply hg.comp_injective
      intro p q he
      exact Sum.inr_injective (E.injective he)
  · rintro ⟨he,ho⟩
    have hsum : Summable
        (fun s : Sum (ℤ × ℤ) (ℤ × ℤ) => g (E s)) :=
      Summable.sum _ he ho
    have hOriginal := hsum.comp_injective E.symm.injective
    simpa only [Function.comp_def,E.symm_apply_apply] using hOriginal

/-- Exact actual two-sheeted covering infinite-series
decomposition for any summable real Fourier graph mass. -/
theorem originalCoverParity_tsum_split
    (c : SpinDoubleCoverKind) (g : ℤ × ℤ → ℝ)
    (hg : Summable g) :
    (∑' p : ℤ × ℤ, g p) =
      (∑' p : ℤ × ℤ,
        g (spinDoubleCoverParityEquiv c (.inl p))) +
      (∑' p : ℤ × ℤ,
        g (spinDoubleCoverParityEquiv c (.inr p))) := by
  let E := spinDoubleCoverParityEquiv c
  obtain ⟨he,ho⟩ :=
    (originalCoverParity_summable_iff c g).mp hg
  calc
    (∑' p : ℤ × ℤ, g p) =
        ∑' s : Sum (ℤ × ℤ) (ℤ × ℤ), g (E s) :=
      (E.tsum_eq g).symm
    _ = (∑' p : ℤ × ℤ, g (E (.inl p))) +
          (∑' p : ℤ × ℤ, g (E (.inr p))) := by
      simpa only [Function.comp_def] using he.tsum_sum ho

/-- Squared graph norm summand of the ORIGINAL Fourier-cover
Laplacian diagonal multiplier (not a newly postulated operator). -/
def originalCoverGraphMass (c : SpinDoubleCoverKind)
    (a b : ℝ) (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℝ :=
  (1 + (spinDoubleCoverIndexEigenvalue c a b p)^2)*‖f p‖^2

def originalScalarGraphMass (a b : ℝ)
    (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℝ :=
  (1 + (spinHalfEigenvalue a b false false p.1 p.2)^2)*‖f p‖^2

def originalTwistedGraphMass (c : SpinDoubleCoverKind)
    (a b : ℝ) (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℝ :=
  (1 + (spinHalfEigenvalue a b (spinCoverEpsilon c)
    (spinCoverDelta c) p.1 p.2)^2)*‖f p‖^2

theorem originalCoverGraphMass_nonneg
    (c : SpinDoubleCoverKind) (a b : ℝ)
    (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    0 ≤ originalCoverGraphMass c a b f p := by
  unfold originalCoverGraphMass
  positivity

/-- Graph mass on the ACTUAL even parity/shear lattice equals
the original untwisted scalar graph mass. -/
theorem originalCoverGraphMass_even
    (c : SpinDoubleCoverKind) (a b : ℝ)
    (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    originalCoverGraphMass c a b f
      (spinDoubleCoverParityEquiv c (.inl p)) =
      originalScalarGraphMass a b
        (originalCoverScalarCoeffRestriction c f) p := by
  simp only [originalCoverGraphMass,originalScalarGraphMass,
    originalCoverScalarCoeffRestriction,spinDoubleCoverIndexEigenvalue,
    spinDoubleCoverEven_mode c a b p]

/-- Graph mass on the ACTUAL odd parity/shear lattice equals
the correct ORIGINAL nontrivial half-characteristic graph mass. -/
theorem originalCoverGraphMass_odd
    (c : SpinDoubleCoverKind) (a b : ℝ)
    (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    originalCoverGraphMass c a b f
      (spinDoubleCoverParityEquiv c (.inr p)) =
      originalTwistedGraphMass c a b
        (originalCoverSpinCoeffRestriction c f) p := by
  simp only [originalCoverGraphMass,originalTwistedGraphMass,
    originalCoverSpinCoeffRestriction,spinDoubleCoverIndexEigenvalue,
    spinDoubleCoverOdd_mode c a b p]

/-- EXACT summability condition of the covering closed Fourier
graph carrier, decomposed into the two actual scalar and twisted
weighted-l2 graph carriers. -/
theorem originalCoverGraphDomain_summable_iff
    (c : SpinDoubleCoverKind) (a b : ℝ)
    (f : ℤ × ℤ → ℂ) :
    Summable (originalCoverGraphMass c a b f) ↔
      Summable (originalScalarGraphMass a b
        (originalCoverScalarCoeffRestriction c f)) ∧
      Summable (originalTwistedGraphMass c a b
        (originalCoverSpinCoeffRestriction c f)) := by
  rw [originalCoverParity_summable_iff c
    (originalCoverGraphMass c a b f)]
  simp_rw [originalCoverGraphMass_even,
    originalCoverGraphMass_odd]

/-- EXACT squared weighted Fourier graph-norm identity.
The original covering multiplier has ONE scalar zero mode,
and the twisted summand is zero-mode free; the graph sum
does not double-count either. -/
theorem originalCoverGraphNormSq_eq_scalar_add_spin
    (c : SpinDoubleCoverKind) (a b : ℝ)
    (f : ℤ × ℤ → ℂ)
    (hf : Summable (originalCoverGraphMass c a b f)) :
    (∑' p : ℤ × ℤ, originalCoverGraphMass c a b f p) =
      (∑' p : ℤ × ℤ,
        originalScalarGraphMass a b
          (originalCoverScalarCoeffRestriction c f) p) +
      (∑' p : ℤ × ℤ,
        originalTwistedGraphMass c a b
          (originalCoverSpinCoeffRestriction c f) p) := by
  have h := originalCoverParity_tsum_split
    c (originalCoverGraphMass c a b f) hf
  simpa only [originalCoverGraphMass_even,
    originalCoverGraphMass_odd] using h

end ArithCoh.Jorgenson.ForwardFlatTorus
