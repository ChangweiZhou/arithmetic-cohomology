module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The actual H¹ torsion carrier in the arithmetic RR comparison

For the original two-term differential `d`, the full H¹ is the cokernel,
not its torsion-free quotient. Its torsion is exactly the quotient of the
saturated boundary lattice by the actual boundaries. The separate free
quotient is retained. These identifications are the finite-index input to
the required cohomology-volume formula; that formula is not asserted here.
-/

@[expose] public section
noncomputable section
open scoped nonZeroDivisors

namespace ArithCoh.Faltings.ActualRR

variable {R P0 P1 : Type*} [CommRing R]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  (d : P0 →ₗ[R] P1)

/-- The full degree-one integral cohomology of the actual differential. -/
abbrev integralH1 := P1 ⧸ LinearMap.range d

abbrev integralH1Torsion : Submodule R (integralH1 d) :=
  Submodule.torsion R (integralH1 d)

/-- Saturated boundaries are pulled back from the actual H¹ torsion. -/
def saturatedBoundaries : Submodule R P1 :=
  (integralH1Torsion d).comap (LinearMap.range d).mkQ

theorem mem_saturatedBoundaries (x : P1) :
    x ∈ saturatedBoundaries d ↔ ∃ a : R⁰, (a : R) • x ∈ LinearMap.range d := by
  change ((LinearMap.range d).mkQ x ∈ Submodule.torsion R (integralH1 d)) ↔ _
  rw [Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, (Submodule.Quotient.mk_eq_zero (LinearMap.range d)).mp ?_⟩
    simpa only [Submonoid.smul_def, map_smul] using ha
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    have h := (Submodule.Quotient.mk_eq_zero (LinearMap.range d)).mpr ha
    simpa only [Submonoid.smul_def, map_smul] using h

theorem range_le_saturatedBoundaries : LinearMap.range d ≤ saturatedBoundaries d := by
  intro x hx
  exact (mem_saturatedBoundaries d x).mpr ⟨1, by simpa using hx⟩

/-- The actual boundaries, viewed as a submodule of their saturation. -/
def boundariesInsideSaturation : Submodule R (saturatedBoundaries d) :=
  (LinearMap.range d).comap (saturatedBoundaries d).subtype

/-- The quotient map takes a saturated boundary to its actual torsion class. -/
def saturatedBoundaryClass : saturatedBoundaries d →ₗ[R] integralH1Torsion d where
  toFun x := ⟨(LinearMap.range d).mkQ x, x.2⟩
  map_add' x y := by apply Subtype.ext; exact map_add _ _ _
  map_smul' a x := by apply Subtype.ext; exact map_smul _ _ _

theorem saturatedBoundaryClass_surjective : Function.Surjective (saturatedBoundaryClass d) := by
  intro y
  obtain ⟨x, hx⟩ := (LinearMap.range d).mkQ_surjective (y : integralH1 d)
  refine ⟨⟨x, ?_⟩, ?_⟩
  · change (LinearMap.range d).mkQ x ∈ integralH1Torsion d
    rw [hx]
    exact y.2
  · exact Subtype.ext hx

theorem saturatedBoundaryClass_ker :
    LinearMap.ker (saturatedBoundaryClass d) = boundariesInsideSaturation d := by
  ext x
  change saturatedBoundaryClass d x = 0 ↔ (x : P1) ∈ LinearMap.range d
  rw [Subtype.ext_iff]
  exact Submodule.Quotient.mk_eq_zero (LinearMap.range d)

/-- Exact identification of the finite-index quotient with H¹ torsion.
The map is the original cokernel projection, not a cardinality witness. -/
def saturatedBoundaryQuotientEquivTorsion :
    (saturatedBoundaries d ⧸ boundariesInsideSaturation d) ≃ₗ[R] integralH1Torsion d := by
  rw [← saturatedBoundaryClass_ker d]
  exact (saturatedBoundaryClass d).quotKerEquivOfSurjective
    (saturatedBoundaryClass_surjective d)

theorem torsion_card_eq_boundary_index :
    Nat.card (integralH1Torsion d) =
      Nat.card (saturatedBoundaries d ⧸ boundariesInsideSaturation d) :=
  Nat.card_congr (saturatedBoundaryQuotientEquivTorsion d).symm.toEquiv

/-- H¹'s free quotient is retained as a distinct carrier. -/
abbrev integralH1Free := integralH1 d ⧸ integralH1Torsion d

def toIntegralH1Free : P1 →ₗ[R] integralH1Free d :=
  (integralH1Torsion d).mkQ ∘ₗ (LinearMap.range d).mkQ

theorem toIntegralH1Free_surjective : Function.Surjective (toIntegralH1Free d) :=
  (integralH1Torsion d).mkQ_surjective.comp (LinearMap.range d).mkQ_surjective

theorem toIntegralH1Free_ker : LinearMap.ker (toIntegralH1Free d) = saturatedBoundaries d := by
  ext x
  change (integralH1Torsion d).mkQ ((LinearMap.range d).mkQ x) = 0 ↔
    (LinearMap.range d).mkQ x ∈ integralH1Torsion d
  exact Submodule.Quotient.mk_eq_zero (integralH1Torsion d)

/-- Quotienting P¹ by saturated boundaries gives exactly H¹ modulo torsion;
it is not substituted for H¹ anywhere in the torsion comparison above. -/
def saturatedBoundaryQuotientEquivFree :
    (P1 ⧸ saturatedBoundaries d) ≃ₗ[R] integralH1Free d := by
  rw [← toIntegralH1Free_ker d]
  exact (toIntegralH1Free d).quotKerEquivOfSurjective (toIntegralH1Free_surjective d)

end ArithCoh.Faltings.ActualRR
