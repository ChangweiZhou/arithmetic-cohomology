import RequestProject.SerreLambda.IntegralLambdaLine
import RequestProject.Mumford.GenericLine
import Mathlib.NumberTheory.NumberField.Basic

/-! The original ideal-presentation determinant, inverse-ideal lattice and
canonical generic-section orders. These declarations are extracted with
unchanged names and bodies from TorsionIntegralDeterminantLine. The finite
metric-degree facade is separate and is not imported here. -/

noncomputable section
open NumberField IsDedekindDomain FractionalIdeal
open ArithCoh.SerreLambda ArithCoh.Mumford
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
      ↥(((quotientIdealUnit I hI)⁻¹ : (Submodule (𝓞 K) K)ˣ) : Submodule (𝓞 K) K) := by
  have e := lambdaLatticeEquiv (1 : (Submodule (𝓞 K) K)ˣ) (quotientIdealUnit I hI)
  rw [one_mul] at e
  exact e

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

end ArithCoh.DRR.Noether
