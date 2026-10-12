import RequestProject.DRR.Noether.TorsionNodeDeterminant
import RequestProject.DRR.Noether.TorsionPresentationLattice
import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport
import RequestProject.DRR.Noether.Boundary
import RequestProject.Mumford.GenericLine

/-!
# Integral torsion determinant and its canonical generic section

The actual ideal presentation 0 -> I -> O_K -> O_K/I -> 0 has
determinant det(O_K) ⊗ det(I)^vee. Existing integral determinant
multiplication identifies it with I^(-1), before Picard classes.
The generic trivialization induced by the inclusion gives rational
section 1, whose order is ord_v(I), even for a principal nonunit.
The original nodal cotangent cokernel is R/(pi), by a proved
geometric equivalence. This file does not supply global sheaf gluing,
generic Mumford comparison, or true Quillen/Deligne metrics.
-/

noncomputable section

open NumberField IsDedekindDomain FractionalIdeal
open ArithCoh.SerreLambda ArithCoh.Mumford ArithCoh.Parshin
open scoped nonZeroDivisors BigOperators

namespace ArithCoh.DRR.Noether

variable {K : Type} [Field K] [NumberField K]

/-- Only a finite normalization with trivial infinite log metric;
this is not a geometric Quillen or Deligne metric construction. -/
def torsionQuotientFiniteLine (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    MetrizedFractionalLine K where
  lattice := (I : FractionalIdeal (𝓞 K)⁰ K)⁻¹
  lattice_ne_zero := inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hI)
  logMetric _ := 0

/-- The finite arithmetic degree comes from the ORIGINAL quotient and
the determinant inverse ideal norm, not an assigned node length. -/
theorem torsionQuotientFiniteLine_degree (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (torsionQuotientFiniteLine (K := K) I hI).degree =
      Real.log (Nat.card (𝓞 K ⧸ I)) := by
  unfold MetrizedFractionalLine.degree torsionQuotientFiniteLine
  rw [map_inv₀, Rat.cast_inv, Real.log_inv]
  simp only [mul_zero, Finset.sum_const_zero, sub_zero, neg_neg]
  rw [FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_apply,
    Submodule.cardQuot_apply]
  norm_cast

/-- Applied to the actual nodal map's cokernel (the existing
nodeDefectEquiv and nodeResidueEquiv identify it with O_K/(pi)). -/
theorem nodeCokernelDetSectionOrd (π : 𝓞 K)
    (hπ : ∀ r : 𝓞 K, π * r = 0 → r = 0)
    (v : HeightOneSpectrum (𝓞 K)) :
    sectionOrd K v
      (torsionQuotientDetLattice (K := K) (Ideal.span {π})) (1 : K) =
    FractionalIdeal.count K v
      (Ideal.span {π} : FractionalIdeal (𝓞 K)⁰ K) := by
  have hπne : π ≠ 0 := by
    intro hp
    have hh : (1 : 𝓞 K) = 0 := hπ 1 (by simp [hp])
    exact one_ne_zero hh
  have hideal : Ideal.span {π} ≠ ⊥ := by
    intro h
    apply hπne
    have hmem : π ∈ (⊥ : Ideal (𝓞 K)) := by
      rw [← h]
      exact Ideal.subset_span (Set.mem_singleton π)
    simpa using hmem
  exact torsionQuotientDetSectionOrd (K := K) (Ideal.span {π}) hideal v

end ArithCoh.DRR.Noether
