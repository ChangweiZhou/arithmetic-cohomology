import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymMultiNode

/- A finite graph chain model for a double cover in which every vertex is
fixed by the deck involution and every edge has two exchanged lifts.
This models connected component covers; it does not construct geometric
covers, identify Prym toric lattices, or prove a Friedman--Smith theorem. -/
section GeneralChains
variable {R E V W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

def pairedEdgeSum : ((E × Bool) → W) →ₗ[R] (E → W) where
  toFun f e := f (e,false) + f (e,true)
  map_add' f g := by funext e; simp only [Pi.add_apply]; abel
  map_smul' a f := by funext e; simp [smul_add]

def edgeDeck : ((E × Bool) → W) →ₗ[R] ((E × Bool) → W) where
  toFun f eb := f (eb.1,!eb.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def liftedBoundary (β : (E → W) →ₗ[R] (V → W)) :
    ((E × Bool) → W) →ₗ[R] (V → W) := β.comp pairedEdgeSum

def AntiCoverCycles (β : (E → W) →ₗ[R] (V → W)) :
    Submodule R ((E × Bool) → W) :=
  LinearMap.ker (liftedBoundary β) ⊓ LinearMap.ker (edgeDeck + LinearMap.id)

theorem edgeDeck_involutive : Function.Involutive (edgeDeck : ((E × Bool) → W) →ₗ[R] _) := by
  intro f
  funext eb
  rcases eb with ⟨e,b⟩
  cases b <;> rfl

theorem pairedEdgeSum_deck (f : (E × Bool) → W) :
    pairedEdgeSum (R := R) (edgeDeck (R := R) f : (E × Bool) → W) =
      pairedEdgeSum (R := R) f := by
  funext e
  exact add_comm _ _

theorem liftedBoundary_deck (β : (E → W) →ₗ[R] (V → W)) (f : (E × Bool) → W) :
    liftedBoundary β (edgeDeck (R := R) f : (E × Bool) → W) = liftedBoundary β f := by
  change β (pairedEdgeSum (edgeDeck (R := R) f)) = β (pairedEdgeSum f)
  rw [pairedEdgeSum_deck]

theorem anti_cover_cycle_iff (β : (E → W) →ₗ[R] (V → W)) (f : (E × Bool) → W) :
    f ∈ AntiCoverCycles β ↔ ∀ e, f (e,true) = -f (e,false) := by
  constructor
  · intro hf e
    have h := congrFun hf.2 (e,false)
    change f (e,true) + f (e,false) = 0 at h
    exact eq_neg_of_add_eq_zero_left h
  · intro hf
    constructor
    · change β (pairedEdgeSum f) = 0
      have hz : pairedEdgeSum (R := R) f = 0 := by
        funext e
        change f (e,false) + f (e,true) = 0
        rw [hf e,add_neg_cancel]
      rw [hz,map_zero]
    · change edgeDeck f + f = 0
      funext eb
      rcases eb with ⟨e,b⟩
      cases b
      · change f (e,true) + f (e,false) = 0
        rw [hf e,neg_add_cancel]
      · change f (e,false) + f (e,true) = 0
        rw [hf e,add_neg_cancel]

/-- The edge coefficients construct every anti-invariant cycle, rather
than taking its dimension as an assumption. No inversion of two is needed. -/
def antiCoverCycleCoordinates (β : (E → W) →ₗ[R] (V → W)) :
    (E → W) ≃ₗ[R] AntiCoverCycles β where
  toFun a := ⟨fun eb => if eb.2 then -a eb.1 else a eb.1,
    (anti_cover_cycle_iff β _).mpr (fun e => by simp)⟩
  invFun f e := f.val (e,false)
  left_inv a := rfl
  right_inv f := by
    apply Subtype.ext
    have hf := (anti_cover_cycle_iff β f.val).mp f.property
    funext eb
    rcases eb with ⟨e,b⟩
    cases b
    · rfl
    · exact (hf e).symm
  map_add' a b := by
    apply Subtype.ext
    funext eb
    rcases eb with ⟨e,t⟩
    cases t <;> simp [add_comm]
  map_smul' c a := by
    apply Subtype.ext
    funext eb
    rcases eb with ⟨e,t⟩
    cases t <;> simp

end GeneralChains

theorem antiCoverCycle_finrank {K E V W : Type*} [Field K] [Fintype E]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (β : (E → W) →ₗ[K] (V → W)) :
    Module.finrank K (AntiCoverCycles β) = Fintype.card E * Module.finrank K W := by
  rw [← (antiCoverCycleCoordinates β).finrank_eq]
  simp [Module.finrank_pi_fintype]

/-- Incidence map for n parallel edges directed from vertex0 to vertex1. -/
def parallelBoundary (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun a := ![-∑ i, a i, ∑ i, a i]
  map_add' a b := by
    funext j; fin_cases j <;> simp [Finset.sum_add_distrib,add_comm]
  map_smul' c a := by
    funext j; fin_cases j <;> simp [Finset.mul_sum]

theorem parallel_anti_cycle_rank (n : ℕ) :
    Module.finrank ℚ (AntiCoverCycles (parallelBoundary n)) = n := by
  rw [antiCoverCycle_finrank]
  simp

/-- A separating base edge can lift to a two-edge cycle when both
component covers are connected, despite trivial base-graph monodromy. -/
theorem separating_connected_component_anti_rank :
    Module.finrank ℚ (AntiCoverCycles (parallelBoundary 1)) = 1 :=
  parallel_anti_cycle_rank 1

/-- A two-node banana with connected component covers has two independent
anti cycles in this explicit lifted incidence model. -/
theorem banana_connected_component_anti_rank :
    Module.finrank ℚ (AntiCoverCycles (parallelBoundary 2)) = 2 :=
  parallel_anti_cycle_rank 2

end ArithCoh.Parshin.PrymMultiNode
