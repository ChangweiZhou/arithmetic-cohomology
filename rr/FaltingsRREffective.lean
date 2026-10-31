import FaltingsRRHaarChi
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-! # R07: Minkowski's step of the RR corollary (lane F, M12)

Faltings p. 407 (proof of the Corollary): a nonzero section `f ∈ Γ(X, L^n)` lying in the convex
symmetric body `B_n ⊂ Γ(X, L^n) ⊗ ℝ` exists as soon as
`vol(B_n) > 2^{dim} · (volume of a fundamental domain for Γ(X, L^n))`.

* `actualRRMinkowski`: for an `O_K`-module `M` with realization `j : M → E` (full lattice image),
  a Haar measure `μ` and a convex symmetric `s ⊂ E` with `2^{dim E} · covol(j M, μ) < μ(s)`,
  some `m ∈ M` has `j m ≠ 0` and `j m ∈ s`.
* `actualRRMinkowski_chi`: the same threshold written with the Euler characteristic X01:
  `covol(j M, μ) = #M_tors · exp(−χ(M) + rank(M)·log covol(O_K))`
  (`actualRRCovolume_eq_exp_chi`).

Scope: the instance `M = H⁰(X, L^n)` with `B_n` cut out by `∫ ‖f‖² dμ_v ≤ 1` needs the
realization of `H⁰` with its metrics (the `H⁰` lattice is private to the original Haar χ files)
and Theorem 2 (R10) for the volume bound; it is not done here.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Module NumberField
open scoped Classical

namespace ArithCoh.Faltings.RR

variable {K : Type*} [Field K] [NumberField K] {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (j : M →ₗ[ℤ] E) [DiscreteTopology (LinearMap.range j)] [IsZLattice ℝ (LinearMap.range j)]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- **R07 (Minkowski).** A convex symmetric body of volume `> 2^{dim} · covol` contains the image
of a nonzero element. -/
theorem actualRRMinkowski (s : Set E) (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s)
    (h : ENNReal.ofReal (ZLattice.covolume (LinearMap.range j) μ) * 2 ^ finrank ℝ E < μ s) :
    ∃ m : M, j m ≠ 0 ∧ j m ∈ s := by
  let b := Module.Free.chooseBasis ℤ (LinearMap.range j)
  have fund := ZLattice.isAddFundamentalDomain b μ
  have hF : μ (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) =
      ENNReal.ofReal (ZLattice.covolume (LinearMap.range j) μ) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ μ fund, measureReal_def,
      ENNReal.ofReal_toReal]
    exact (Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)).ne
  rw [← hF] at h
  haveI : Countable (LinearMap.range j).toAddSubgroup := by
    change Countable (LinearMap.range j)
    exact Countable.of_equiv _ b.equivFun.symm.toEquiv
  obtain ⟨x, hx0, hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (L := (LinearMap.range j).toAddSubgroup) fund h_symm h_conv h
  obtain ⟨m, hm⟩ := LinearMap.mem_range.mp x.2
  refine ⟨m, ?_, ?_⟩
  · rw [hm]; intro h0; exact hx0 (Subtype.ext h0)
  · rw [hm]; exact hxs

/-- The covolume in terms of the Euler characteristic X01. -/
theorem actualRRCovolume_eq_exp_chi [Finite (Submodule.torsion (𝓞 K) M)] :
    ZLattice.covolume (LinearMap.range j) μ =
      (Nat.card (Submodule.torsion (𝓞 K) M) : ℝ) *
        Real.exp (-actualRRHaarChi K j μ +
          (Module.finrank (𝓞 K) M : ℝ) * Real.log (actualRRBaseCovolume K)) := by
  have hc := ZLattice.covolume_pos (LinearMap.range j) μ
  have ht : (0 : ℝ) < Nat.card (Submodule.torsion (𝓞 K) M) := by
    exact_mod_cast Nat.card_pos
  rw [actualRRHaarChi_expand]
  have : -(-Real.log (ZLattice.covolume (LinearMap.range j) μ) +
        Real.log (Nat.card (Submodule.torsion (𝓞 K) M) : ℝ) +
        (Module.finrank (𝓞 K) M : ℝ) * Real.log (actualRRBaseCovolume K)) +
      (Module.finrank (𝓞 K) M : ℝ) * Real.log (actualRRBaseCovolume K) =
      Real.log (ZLattice.covolume (LinearMap.range j) μ) -
        Real.log (Nat.card (Submodule.torsion (𝓞 K) M) : ℝ) := by ring
  rw [this, Real.exp_sub, Real.exp_log hc, Real.exp_log ht]
  field_simp

/-- **R07, χ form** (p. 407): if `vol(s) > 2^{dim} · #M_tors · exp(−χ(M) + rank·log covol O_K)`
then `s` contains `j m` for some `m` with `j m ≠ 0`. -/
theorem actualRRMinkowski_chi [Finite (Submodule.torsion (𝓞 K) M)] (s : Set E)
    (h_symm : ∀ x ∈ s, -x ∈ s) (h_conv : Convex ℝ s)
    (h : ENNReal.ofReal ((Nat.card (Submodule.torsion (𝓞 K) M) : ℝ) *
        Real.exp (-actualRRHaarChi K j μ +
          (Module.finrank (𝓞 K) M : ℝ) * Real.log (actualRRBaseCovolume K))) *
        2 ^ finrank ℝ E < μ s) :
    ∃ m : M, j m ≠ 0 ∧ j m ∈ s := by
  rw [← actualRRCovolume_eq_exp_chi] at h
  exact actualRRMinkowski j μ s h_symm h_conv h

end ArithCoh.Faltings.RR
