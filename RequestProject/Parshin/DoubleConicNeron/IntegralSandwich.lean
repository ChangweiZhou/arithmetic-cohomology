import Mathlib.Tactic
import Mathlib.LinearAlgebra.Quotient.Basic

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.DoubleConicNeron

/-!
The integral algebraic consequence of actual Néron-model pullback/norm maps.

**Proof boundary:** the fields below are not claimed to *construct* the Néron
models or the Picard--dualizing comparison. The data must be instantiated from
actual morphisms of Néron models in the geometric producer. In particular,
none of the three trace maps or the Klein-four action can be supplied as a
rational matrix without proving integrality first.

No new axioms are introduced here; the proof is conditional on the displayed
maps and their geometric compatibility equations.
-/

universe u v w x y

variable {R : Type u} [CommRing R]
variable {L : Type v} [AddCommGroup L] [Module R L]
variable {E0 : Type w} [AddCommGroup E0] [Module R E0]
variable {Em : Type x} [AddCommGroup Em] [Module R Em]
variable {Ep : Type y} [AddCommGroup Ep] [Module R Ep]

/-- Interface for the *integral* maps induced by three degree-two Jacobian
norms and pullbacks. `pull*` is induced by the Jacobian **norm** on invariant
one-forms, whereas `trace*` is induced by pullback on Jacobians. -/
structure IntegralQuotientDatum where
  pull0 : E0 →ₗ[R] L
  pullMinus : Em →ₗ[R] L
  pullPlus : Ep →ₗ[R] L
  trace0 : L →ₗ[R] E0
  traceMinus : L →ₗ[R] Em
  tracePlus : L →ₗ[R] Ep
  tau : L →ₗ[R] L
  sigma : L →ₗ[R] L
  norm0 : ∀ z : L, pull0 (trace0 z) = z + tau z
  normMinus : ∀ z : L, pullMinus (traceMinus z) = z + sigma z
  normPlus : ∀ z : L, pullPlus (tracePlus z) = z + tau (sigma z)
  /-- The full Klein-four norm vanishes because the fourfold quotient has
  genus zero. This is proved generically by the residue-coordinate computation
  and then transported to the torsion-free Néron differential lattice. -/
  character_sum_zero : ∀ z : L, z + tau z + sigma z + tau (sigma z) = 0

/-- The actual image lattice once the geometric datum is instantiated. -/
def IntegralQuotientDatum.imageLattice (d : IntegralQuotientDatum (R := R)
    (L := L) (E0 := E0) (Em := Em) (Ep := Ep)) : Submodule R L :=
  (LinearMap.range d.pull0 ⊔ LinearMap.range d.pullMinus) ⊔
    LinearMap.range d.pullPlus

/-- Sum of the three degree-two pullback--trace projectors, without dividing
by two. This equality is integral, including in residue characteristic two. -/
theorem IntegralQuotientDatum.sum_pull_trace_two
    (d : IntegralQuotientDatum (R := R) (L := L)
      (E0 := E0) (Em := Em) (Ep := Ep)) (z : L) :
    d.pull0 (d.trace0 z) + d.pullMinus (d.traceMinus z) +
      d.pullPlus (d.tracePlus z) = (2 : R) • z := by
  rw [d.norm0 z, d.normMinus z, d.normPlus z]
  calc
    (z + d.tau z) + (z + d.sigma z) + (z + d.tau (d.sigma z)) =
        (z + d.tau z + d.sigma z + d.tau (d.sigma z)) + (z + z) := by
          abel
    _ = z + z := by rw [d.character_sum_zero z]; simp
    _ = (2 : R) • z := by simp only [two_smul]

/-- Exact integral sandwich: every element doubled lies in the sum of the
three actual quotient Hodge images. The converse inclusion in the Hodge
lattice is built into the codomains of the three integral morphisms. -/
theorem IntegralQuotientDatum.two_mem_imageLattice
    (d : IntegralQuotientDatum (R := R) (L := L)
      (E0 := E0) (Em := Em) (Ep := Ep)) (z : L) :
    (2 : R) • z ∈ d.imageLattice := by
  rw [← d.sum_pull_trace_two z]
  unfold IntegralQuotientDatum.imageLattice
  apply (Submodule.mem_sup).2
  refine ⟨d.pull0 (d.trace0 z) + d.pullMinus (d.traceMinus z), ?_,
    d.pullPlus (d.tracePlus z), ?_, rfl⟩
  · apply (Submodule.mem_sup).2
    exact ⟨d.pull0 (d.trace0 z), ⟨d.trace0 z, rfl⟩,
      d.pullMinus (d.traceMinus z), ⟨d.traceMinus z, rfl⟩, rfl⟩
  · exact ⟨d.tracePlus z, rfl⟩

/-!
The following coordinate check is on the actual **generic residue basis**
(η, yη, zη). It intentionally does not declare this basis integral at 2.
-/
namespace ResidueCoordinates

/-- Action of Y ↦ -Y on coefficients of η, yη, zη. -/
def tau (R : Type u) [CommRing R] (z : R × R × R) : R × R × R :=
  (-z.1, z.2.1, -z.2.2)

/-- Action of X ↔ Z, including the minus sign from the residue transition. -/
def sigma (R : Type u) [CommRing R] (z : R × R × R) : R × R × R :=
  (-z.2.2, -z.2.1, -z.1)

/-- Concrete proof of the vanishing full Klein-four norm. -/
theorem character_sum_zero (R : Type u) [CommRing R] (z : R × R × R) :
    z + tau R z + sigma R z + tau R (sigma R z) = 0 := by
  rcases z with ⟨a, b, c⟩
  dsimp [tau, sigma]
  ext <;> simp <;> abel

end ResidueCoordinates
end ArithCoh.Parshin.DoubleConicNeron
