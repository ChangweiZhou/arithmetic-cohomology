import RequestProject.DRR.Noether.TorsionNodeDeterminant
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

/-- The actual integral ideal embedded as an invertible K-lattice. -/
noncomputable def quotientIdealUnit (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (Submodule (𝓞 K) K)ˣ :=
  FractionalIdeal.unitsMulEquivSubmodule
    (Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K)
      (FractionalIdeal.coeIdeal_ne_zero.mpr hI))

/-- Literal tensor determinant of the ideal inclusion presentation,
with quotient cohomology in degree zero. -/
abbrev quotientPresentationDetLine (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :=
  LambdaLine (1 : (Submodule (𝓞 K) K)ˣ) (quotientIdealUnit I hI)

/-- The original integral tensor/dual determinant becomes the inverse
actual ideal, not an arbitrary representative of the same Picard class. -/
def quotientPresentationDetLineEquiv (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    quotientPresentationDetLine I hI ≃ₗ[𝓞 K]
      (((quotientIdealUnit I hI)⁻¹ : (Submodule (𝓞 K) K)ˣ) : Submodule (𝓞 K) K) :=
  (lambdaLatticeEquiv (1 : (Submodule (𝓞 K) K)ˣ) (quotientIdealUnit I hI)).trans
    (LinearEquiv.ofEq _ _ (by rw [one_mul]))

/-- The original fractional ideal lattice, dualized. -/
def torsionQuotientDetLattice (I : Ideal (𝓞 K)) : Submodule (𝓞 K) K :=
  (((I : FractionalIdeal (𝓞 K)⁰ K)⁻¹ : FractionalIdeal (𝓞 K)⁰ K) :
    Submodule (𝓞 K) K)

/-- The unit underlying the actual ideal is the original ideal itself. -/
theorem quotientIdealUnit_val (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ((quotientIdealUnit (K := K) I hI : (Submodule (𝓞 K) K)ˣ) :
      Submodule (𝓞 K) K) =
      (I : FractionalIdeal (𝓞 K)⁰ K) := by
  rfl

/-- Its dual coordinate lattice is precisely the original inverse ideal. -/
theorem quotientIdealUnit_inverse_val (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (((quotientIdealUnit (K := K) I hI)⁻¹ : (Submodule (𝓞 K) K)ˣ) :
      Submodule (𝓞 K) K) = torsionQuotientDetLattice (K := K) I := by
  unfold quotientIdealUnit torsionQuotientDetLattice
  rw [← map_inv (FractionalIdeal.unitsMulEquivSubmodule)
    (Units.mk0 (I : FractionalIdeal (𝓞 K)⁰ K)
      (FractionalIdeal.coeIdeal_ne_zero.mpr hI))]
  rfl

/-- Coefficient lattice in the canonical generic frame 1. -/
private theorem lineSpan_one_eq_fractional (J : FractionalIdeal (𝓞 K)⁰ K) :
    lineSpan (J : Submodule (𝓞 K) K) (1 : K) = (J : Submodule (𝓞 K) K) := by
  ext x
  rw [mem_lineSpan]
  constructor
  · rintro ⟨a, ha, h⟩
    have hx : a = x := by simpa only [smul_eq_mul, mul_one] using h
    exact hx ▸ ha
  · intro hx
    exact ⟨x, hx, by simp only [smul_eq_mul, mul_one]⟩

/-- The presentation determinant's canonical rational section has the
actual finite divisor of I, which a Picard-class equality cannot see. -/
theorem torsionQuotientDetSectionOrd (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 K)) :
    sectionOrd K v (torsionQuotientDetLattice (K := K) I) (1 : K) =
      FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) := by
  unfold torsionQuotientDetLattice
  rw [← lineSpan_one_eq_fractional, sectionOrd_lineSpan v _ one_ne_zero,
    FractionalIdeal.count_inv]
  ring

/-- Multiplication of a node parameter by a unit changes neither
the original torsion determinant lattice nor its rational section. -/
theorem torsionQuotientDetLattice_unit_change (u : (𝓞 K)ˣ) (π : 𝓞 K) :
    torsionQuotientDetLattice (K := K) (Ideal.span {(u : 𝓞 K) * π}) =
      torsionQuotientDetLattice (K := K) (Ideal.span {π}) := by
  rw [Ideal.span_singleton_mul_left_unit (Units.isUnit u) π]

theorem torsionQuotientDetSectionOrd_unit_change (u : (𝓞 K)ˣ) (π : 𝓞 K)
    (v : HeightOneSpectrum (𝓞 K)) :
    sectionOrd K v
        (torsionQuotientDetLattice (K := K) (Ideal.span {(u : 𝓞 K) * π})) (1 : K) =
      sectionOrd K v
        (torsionQuotientDetLattice (K := K) (Ideal.span {π})) (1 : K) := by
  rw [torsionQuotientDetLattice_unit_change]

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
