import RequestProject.Faltings.WeightedProjectionOperator
import RequestProject.Faltings.GraphPoisson
import RequestProject.Parshin.PrymCommonCover.GraphEnergy
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Construct unit-charge Poisson solutions on every connected finite graph

The previous Faltings finite weighted projection used an explicit
`UnitPoissonSystem` carrying solved Poisson equations. Here that
interface is CONSTRUCTED from an oriented finite graph with positive
edge lengths and edge-path connectedness.

The finite-dimensional proof pins one vertex value to zero, constructs
a real linear endomorphism by replacing the pinned Laplacian equation
with that normalization, proves its injectivity by the *actual*
graph-energy kernel theorem, and obtains a linear inverse using
finite-dimensional injective-endomorphism equivalence. Total charge
zero and total Laplacian zero then restore the pinned equation.

No graph pseudoinverse, Poisson solution, or surjectivity of the
Laplacian is taken as an additional hypothesis. No analytic
Riemann-surface Green operator is constructed.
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

/-- The total electrical Laplacian charge is always zero. This is the
actual divergence/cut identity on the whole vertex set. -/
theorem finiteLaplacian_total_zero
    (src dst : E → V) (length : E → ℝ) (u : V → ℝ) :
    (∑ v : V, laplacian src dst length u v) = 0 := by
  have h := sum_divergence_eq_cut src dst
    (current src dst length u) (Finset.univ : Finset V)
  simpa [cutFlux, laplacian] using h

/-- Linearity of the *actual* incidence Laplacian under addition. -/
theorem finiteLaplacian_add
    (src dst : E → V) (length : E → ℝ)
    (u v : V → ℝ) (w : V) :
    laplacian src dst length (fun x => u x + v x) w =
      laplacian src dst length u w +
        laplacian src dst length v w := by
  have hc : current src dst length (fun x => u x + v x) =
      (fun e => current src dst length u e +
        current src dst length v e) := by
    funext e
    unfold current gradient
    ring
  unfold laplacian
  rw [hc]
  unfold divergence
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : src e = w <;> by_cases hd : dst e = w <;>
    simp [hs, hd] <;> ring

/-- Pinned graph Laplacian: replace the equation at the selected
vertex with the value-normalization `u(anchor) = 0`. -/
def pinnedLaplacianLinear
    (src dst : E → V) (length : E → ℝ) (anchor : V) :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := fun u v =>
    if v = anchor then u anchor else laplacian src dst length u v
  map_add' := by
    intro u v
    funext w
    by_cases hw : w = anchor
    · subst w
      simp
    · change
        (if w = anchor then (u + v) anchor
          else laplacian src dst length (u + v) w) =
        (if w = anchor then u anchor else laplacian src dst length u w) +
          (if w = anchor then v anchor else laplacian src dst length v w)
      simp only [if_neg hw]
      exact finiteLaplacian_add src dst length u v w
  map_smul' := by
    intro c u
    funext w
    by_cases hw : w = anchor
    · subst w
      simp
    · change
        (if w = anchor then (c • u) anchor
          else laplacian src dst length (c • u) w) =
        c • (if w = anchor then u anchor
          else laplacian src dst length u w)
      simp only [if_neg hw, Pi.smul_apply, smul_eq_mul]
      exact laplacian_scalar src dst length u c w

/-- If the graph is connected, pinned Laplacian injectivity follows
from the exact Dirichlet energy and the proved connected-fibre kernel. -/
theorem pinnedLaplacianLinear_injective
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ v w, EdgeReachable src dst v w)
    (anchor : V) :
    Function.Injective (pinnedLaplacianLinear src dst length anchor) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hu0 : pinnedLaplacianLinear src dst length anchor u = 0 :=
    LinearMap.mem_ker.mp hu
  have hAnchor : u anchor = 0 := by
    have h := congrFun hu0 anchor
    simpa [pinnedLaplacianLinear] using h
  have hAway : ∀ v, v ≠ anchor → laplacian src dst length u v = 0 := by
    intro v hv
    have h := congrFun hu0 v
    simpa [pinnedLaplacianLinear, hv] using h
  have hAnchorLap : laplacian src dst length u anchor = 0 := by
    have htotal := finiteLaplacian_total_zero src dst length u
    have hsum : (∑ v : V, laplacian src dst length u v) =
        laplacian src dst length u anchor := by
      calc
        _ = (∑ v : V, if v = anchor then
              laplacian src dst length u v else 0) := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases hv : v = anchor
          · simp [hv]
          · simp [hv, hAway v hv]
        _ = _ := by simp
    rw [hsum] at htotal
    exact htotal
  have hLap : ∀ v, laplacian src dst length u v = 0 := by
    intro v
    by_cases hv : v = anchor
    · subst v
      exact hAnchorLap
    · exact hAway v hv
  have hEnergy : potentialEnergy src dst length u = 0 := by
    rw [laplacian_energy src dst length
      (fun e => ne_of_gt (hLength e))]
    simp only [hLap, mul_zero, Finset.sum_const_zero]
  have hSquare : verticalIntersection src dst length u u = 0 := by
    rw [verticalIntersection_self, hEnergy]
    ring
  obtain ⟨c, hc⟩ :=
    (verticalIntersection_eq_zero_iff_constant src dst length
      hLength hConnected anchor u).mp hSquare
  have hcZero : c = 0 := by
    have ha := hc anchor
    linarith
  funext v
  have hv := hc v
  simpa [hcZero] using hv

/-- The pinned Laplacian has a constructive algebraic inverse
because it is an injective endomorphism of a finite-dimensional
real vector space. -/
noncomputable def pinnedLaplacianEquiv
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ v w, EdgeReachable src dst v w)
    (anchor : V) :
    (V → ℝ) ≃ₗ[ℝ] (V → ℝ) :=
  LinearEquiv.ofInjectiveEndo
    (pinnedLaplacianLinear src dst length anchor)
    (pinnedLaplacianLinear_injective src dst length
      hLength hConnected anchor)

/-- Real signed unit-charge vector between two actual vertices. -/
def finiteUnitCharge (p q : V) (v : V) : ℝ :=
  vertexCharge p v - vertexCharge q v

/-- A unit source and unit sink have exactly zero total charge. -/
theorem finiteUnitCharge_total_zero (p q : V) :
    (∑ v : V, finiteUnitCharge p q v) = 0 := by
  unfold finiteUnitCharge
  rw [Finset.sum_sub_distrib]
  have hs (z : V) : (∑ v : V, vertexCharge z v) = 1 := by
    simp [vertexCharge]
  rw [hs p, hs q]
  ring

/-- Replace the charge equation at the anchor by the equation
`u(anchor)=0`; the discarded equation is recovered from zero totals. -/
def pinnedCharge (anchor p q : V) (v : V) : ℝ :=
  if v = anchor then 0 else finiteUnitCharge p q v

/-- The ACTUAL Poisson potential is obtained by applying the inverse
pinned Laplacian to the signed unit-charge data. -/
noncomputable def finiteUnitPoissonPotential
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ v w, EdgeReachable src dst v w)
    (anchor p q : V) : V → ℝ :=
  (pinnedLaplacianEquiv src dst length
    hLength hConnected anchor).symm (pinnedCharge anchor p q)

/-- The constructed potential satisfies the FULL graph Poisson
equation, including the initially removed anchor equation. -/
theorem finiteUnitPoissonPotential_poisson
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ v w, EdgeReachable src dst v w)
    (anchor p q v : V) :
    laplacian src dst length
      (finiteUnitPoissonPotential src dst length
        hLength hConnected anchor p q) v =
      finiteUnitCharge p q v := by
  let u := finiteUnitPoissonPotential src dst length
    hLength hConnected anchor p q
  have hpinned : pinnedLaplacianLinear src dst length anchor u =
      pinnedCharge anchor p q := by
    exact (pinnedLaplacianEquiv src dst length
      hLength hConnected anchor).apply_symm_apply
      (pinnedCharge anchor p q)
  have hAway : ∀ w, w ≠ anchor →
      laplacian src dst length u w = finiteUnitCharge p q w := by
    intro w hw
    have h := congrFun hpinned w
    simpa [pinnedLaplacianLinear, pinnedCharge, hw] using h
  by_cases hv : v = anchor
  · subst v
    have hTotal : (∑ w : V,
        (laplacian src dst length u w -
          finiteUnitCharge p q w)) = 0 := by
      rw [Finset.sum_sub_distrib,
        finiteLaplacian_total_zero src dst length u,
        finiteUnitCharge_total_zero]
      ring
    have hSum : (∑ w : V,
        (laplacian src dst length u w -
          finiteUnitCharge p q w)) =
        laplacian src dst length u anchor -
          finiteUnitCharge p q anchor := by
      calc
        _ = ∑ w : V, if w = anchor then
              (laplacian src dst length u w -
                finiteUnitCharge p q w) else 0 := by
          apply Finset.sum_congr rfl
          intro w _
          by_cases hw : w = anchor
          · simp [hw]
          · simp [hw, hAway w hw]
        _ = _ := by simp
    rw [hSum] at hTotal
    exact sub_eq_zero.mp hTotal
  · exact hAway v hv

/-- Construct the previously conditional UnitPoissonSystem directly
from finite connectedness and positive edge lengths, with no extra
surjectivity or solvability premises. -/
noncomputable def finiteUnitPoissonSystem_of_connected
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ v w, EdgeReachable src dst v w)
    (anchor : V) : UnitPoissonSystem src dst length where
  potential := fun p q =>
    finiteUnitPoissonPotential src dst length
      hLength hConnected anchor p q
  poisson := by
    intro p q v
    exact finiteUnitPoissonPotential_poisson src dst length
      hLength hConnected anchor p q v

/-- From connected graph data alone, construct the same actual
s-orthogonal cycle projection as in the previously verified
Faltings Lemma 2 finite-graph theorem. -/
noncomputable def connectedWeightedCycleLinear
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ v w, EdgeReachable src dst v w)
    (anchor : V) :
    (E → ℝ) →ₗ[ℝ] (E → ℝ) :=
  weightedCycleLinear src dst length
    (finiteUnitPoissonSystem_of_connected
      src dst length hLength hConnected anchor)

/-- The newly constructed projection has exactly the whole cycle
subspace as its image; no UnitPoissonSystem is a theorem hypothesis. -/
theorem connectedWeightedCycleLinear_range_iff
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ v w, EdgeReachable src dst v w)
    (anchor : V) (y : E → ℝ) :
    y ∈ Set.range (connectedWeightedCycleLinear src dst length
      hLength hConnected anchor) ↔
    ∀ v, divergence src dst y v = 0 := by
  exact weightedCycleOperator_range_iff_cycle src dst length hLength
    (finiteUnitPoissonSystem_of_connected
      src dst length hLength hConnected anchor) y

/-- The connected-graph projection is idempotent, without presupposing
a Poisson producer as a structure-valued input. -/
theorem connectedWeightedCycleLinear_idempotent
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ v w, EdgeReachable src dst v w)
    (anchor : V) (x : E → ℝ) :
    connectedWeightedCycleLinear src dst length hLength hConnected anchor
      (connectedWeightedCycleLinear src dst length hLength hConnected anchor x) =
      connectedWeightedCycleLinear src dst length hLength hConnected anchor x := by
  exact weightedCycleOperator_idempotent src dst length hLength
    (finiteUnitPoissonSystem_of_connected
      src dst length hLength hConnected anchor) x

/-- Uniform finite-graph projection estimate with only positive
edge lengths and connectedness as inputs. -/
theorem connectedWeightedCycleLinear_abs_le
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ v w, EdgeReachable src dst v w)
    (anchor : V) (x : E → ℝ) (a : E) :
    |connectedWeightedCycleLinear src dst length hLength hConnected anchor x a| ≤
      2 * (∑ e : E, |x e|) := by
  exact weightedCycleOperator_abs_le src dst length hLength
    (finiteUnitPoissonSystem_of_connected
      src dst length hLength hConnected anchor) x a

end ArithCoh.Faltings.Degeneration
