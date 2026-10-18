import RequestProject.DRR.Noether.NodeDiscriminantLine

/-!
# The actual nodal cotangent-correction packet equals the discriminant line

Reuse the already proved nodeDefect_length_thickness and the ACTUAL
Noether.boundaryCorrection of finite nodal cotangent cokernels.

The finite prime-ideal representation is derived, NOT assumed as
hBoundary. Identifying the chosen finite local node charts with every
singular point of the original global arithmetic surface is separate.
-/

set_option autoImplicit false
noncomputable section

open NumberField ArithCoh.Parshin ArithCoh.Mumford
open IsDedekindDomain FractionalIdeal
open scoped BigOperators nonZeroDivisors

namespace ArithCoh.DRR.Noether

variable {K : Type} [Field K] [NumberField K]
variable {Z : Type*} [Fintype Z]
  (v : Z → HeightOneSpectrum (𝓞 K))
  [∀ z, ((v z).asIdeal).IsMaximal]
  (S : Z → Type) [∀ z, CommRing (S z)] [∀ z, Algebra (𝓞 K) (S z)]
  (t : ∀ z, S z)
  (ht : ∀ z, ∀ s : S z, t z * s = 0 → s = 0)
  (e : Z → ℕ)
  [∀ z, Module (𝓞 K ⧸ (v z).asIdeal) (S z ⧸ Ideal.span {t z})]
  [∀ z, IsScalarTower (𝓞 K) (𝓞 K ⧸ (v z).asIdeal)
    (S z ⧸ Ideal.span {t z})]
  [∀ z, Module.Finite (𝓞 K ⧸ (v z).asIdeal)
    (S z ⧸ Ideal.span {t z})]

/-- Each node's multiplicity is its ACTUAL cotangent cokernel length:
thickness times residue degree, as proved in SemistableBookkeeping. -/
noncomputable def cotangentNodeMultiplicity : Z → ℕ :=
  fun z => e z * Module.finrank
    (𝓞 K ⧸ (v z).asIdeal) (S z ⧸ Ideal.span {t z})

include ht in
/-- The already-defined packet of actual nodal cotangent corrections
is the previously identified finite prime-correction product. -/
theorem cotangentBoundary_eq_nodeBoundary :
    boundaryCorrection (fun z => (v z).asIdeal)
      (fun z => (v z).ne_bot) S t e =
    nodeBoundaryLine v (cotangentNodeMultiplicity v S t e) := by
  unfold boundaryCorrection nodeBoundaryLine
  congr 1
  funext z
  simpa only [cotangentNodeMultiplicity] using
    (cotangentCorrection_eq (v z).asIdeal (v z).ne_bot (t z) (ht z) (e z))

include ht in
/-- **Actual local-model correction = O(Delta) at the integral lattice
level**, with no independent hBoundary input. -/
theorem cotangentBoundary_discriminant_lattice :
    (boundaryCorrection (fun z => (v z).asIdeal)
      (fun z => (v z).ne_bot) S t e).lattice =
      divisorIdeal K (-(nodeDiscriminantDivisor v
        (cotangentNodeMultiplicity v S t e))) := by
  rw [cotangentBoundary_eq_nodeBoundary v S t ht e]
  exact nodeBoundaryLine_lattice v (cotangentNodeMultiplicity v S t e)

include ht in
/-- Arithmetic degree of that same original cotangent correction packet,
with thickness and residue degree as computed in the algebraic local model. -/
theorem cotangentBoundary_discriminant_degree :
    (boundaryCorrection (fun z => (v z).asIdeal)
      (fun z => (v z).ne_bot) S t e).degree =
      ∑ z : Z, (cotangentNodeMultiplicity v S t e z : ℝ) *
        Real.log (Nat.card (𝓞 K ⧸ (v z).asIdeal)) := by
  rw [cotangentBoundary_eq_nodeBoundary v S t ht e]
  exact nodeBoundaryLine_degree v (cotangentNodeMultiplicity v S t e)

end ArithCoh.DRR.Noether
