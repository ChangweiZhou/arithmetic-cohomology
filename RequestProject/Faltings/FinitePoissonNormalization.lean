import RequestProject.Faltings.FinitePoissonExistence
import Mathlib.Tactic

/-!
# Independence of the pinned vertex in the finite graph Poisson solution

The graph Poisson potential is defined by inverting a Laplacian pinned
at an arbitrary anchor vertex. Its potential changes by a constant
when the anchor changes, but the actual electrical currents and
s-weighted cycle projection do not.

This file derives independence by the previously verified Poisson
uniqueness-mod-constants theorem, rather than assuming a canonical
pseudoinverse or any preferred vertex.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degeneration

open ArithCoh.Faltings
open ArithCoh.Parshin
open ArithCoh.Parshin.Envelope
open ArithCoh.Parshin.PrymCommonCover

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- On a connected finite weighted graph, two potentials with the same
Poisson right-hand side produce the same electrical current. -/
theorem finitePoisson_same_current
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ v w, EdgeReachable src dst v w)
    (anchor : V) (u v : V → ℝ)
    (hSame : ∀ w, laplacian src dst length u w =
      laplacian src dst length v w) :
    current src dst length u = current src dst length v := by
  obtain ⟨c, hc⟩ :=
    poisson_unique_mod_constants src dst length hLength hConnected
      anchor u v hSame
  funext e
  unfold current gradient
  rw [hc (src e), hc (dst e)]
  ring

/-- The Poisson currents built with two different pins are equal.
No compatibility of the pinned inverses is given as an assumption. -/
theorem finiteUnitPoissonPotential_current_anchor_independent
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ v w, EdgeReachable src dst v w)
    (anchor₁ anchor₂ p q : V) :
    current src dst length
        (finiteUnitPoissonPotential src dst length
          hLength hConnected anchor₁ p q) =
      current src dst length
        (finiteUnitPoissonPotential src dst length
          hLength hConnected anchor₂ p q) := by
  apply finitePoisson_same_current src dst length
    hLength hConnected anchor₁
  intro v
  rw [finiteUnitPoissonPotential_poisson src dst length
    hLength hConnected anchor₁ p q v,
    finiteUnitPoissonPotential_poisson src dst length
      hLength hConnected anchor₂ p q v]

/-- The full s-weighted cycle projection is independent of which vertex
was pinned to invert the Laplacian. This closes the arbitrary-anchor
choice from the constructed Poisson producer. -/
theorem connectedWeightedCycleLinear_anchor_independent
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ v w, EdgeReachable src dst v w)
    (anchor₁ anchor₂ : V) :
    connectedWeightedCycleLinear src dst length hLength hConnected anchor₁ =
      connectedWeightedCycleLinear src dst length hLength hConnected anchor₂ := by
  apply LinearMap.ext
  intro x
  funext a
  change
    (∑ e : E, x e * projectionBasisFlow src dst length
      (finiteUnitPoissonSystem_of_connected
        src dst length hLength hConnected anchor₁) e a) =
    (∑ e : E, x e * projectionBasisFlow src dst length
      (finiteUnitPoissonSystem_of_connected
        src dst length hLength hConnected anchor₂) e a)
  apply Finset.sum_congr rfl
  intro e _
  have hCurrent := congrFun
    (finiteUnitPoissonPotential_current_anchor_independent
      src dst length hLength hConnected
      anchor₁ anchor₂ (src e) (dst e)) a
  have hProj :
      projectionBasisFlow src dst length
        (finiteUnitPoissonSystem_of_connected
          src dst length hLength hConnected anchor₁) e a =
      projectionBasisFlow src dst length
        (finiteUnitPoissonSystem_of_connected
          src dst length hLength hConnected anchor₂) e a := by
    change edgeUnitFlow e a -
      current src dst length
        (finiteUnitPoissonPotential src dst length
          hLength hConnected anchor₁ (src e) (dst e)) a =
      edgeUnitFlow e a -
        current src dst length
          (finiteUnitPoissonPotential src dst length
            hLength hConnected anchor₂ (src e) (dst e)) a
    rw [hCurrent]
  rw [hProj]

end ArithCoh.Faltings.Degeneration
