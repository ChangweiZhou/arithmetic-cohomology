import Mathlib

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.DoubleConicNeron

/-!
The integral algebraic consequence of actual Neron-model pullback/norm maps.

PROOF BOUNDARY: this file does not construct the Neron models or their
Picard--dualizing comparison. The geometric producer must instantiate the
integral maps below from genuine Neron morphisms; a generic-fibre matrix
is not a substitute for integrality.
-/

universe u v w x y

variable {R : Type u} [CommRing R]
variable {L : Type v} [AddCommGroup L] [Module R L]
variable {E0 : Type w} [AddCommGroup E0] [Module R E0]
variable {Em : Type x} [AddCommGroup Em] [Module R Em]
variable {Ep : Type y} [AddCommGroup Ep] [Module R Ep]

/-- Three integral quotient Hodge pullbacks and traces. The pull maps on
invariant forms come from the Jacobian norm morphisms; the trace maps
come from pullback morphisms of Jacobians. -/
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
  /-- The full Klein-four norm vanishes because the fourfold quotient
  has genus zero. Prove on generic residues and transport integrally. -/
  character_sum_zero : ∀ z : L, z + tau z + sigma z + tau (sigma z) = 0

/-- The image lattice of the three actual quotient Hodge maps. -/
def IntegralQuotientDatum.imageLattice (d : IntegralQuotientDatum (R := R)
    (L := L) (E0 := E0) (Em := Em) (Ep := Ep)) : Submodule R L :=
  (LinearMap.range d.pull0 ⊔ LinearMap.range d.pullMinus) ⊔
    LinearMap.range d.pullPlus

/-- The integral norm relation, with no division by two. -/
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

/-- 2 times any actual Neron differential lies in the three-image lattice. -/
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

namespace ResidueCoordinates

/-- Y to -Y on the rational differential frame. -/
def tau (R : Type u) [CommRing R] (z : R × R × R) : R × R × R :=
  (-z.1, z.2.1, -z.2.2)

/-- X interchange Z, including the canonical residue-frame sign. -/
def sigma (R : Type u) [CommRing R] (z : R × R × R) : R × R × R :=
  (-z.2.2, -z.2.1, -z.1)

/-- Concrete character computation, not a claim that this frame is integral. -/
theorem character_sum_zero (R : Type u) [CommRing R] (z : R × R × R) :
    z + tau R z + sigma R z + tau R (sigma R z) = 0 := by
  rcases z with ⟨a, b, c⟩
  dsimp [tau, sigma]
  ext <;> abel

end ResidueCoordinates
end ArithCoh.Parshin.DoubleConicNeron
