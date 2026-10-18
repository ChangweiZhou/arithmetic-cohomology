import ActualCompletionTower
import Iut.Concrete.LocalConstruct.Arithmetic
import Iut.Cor312.ThetaData.PlaceUnder

/-!
# Source weights on actual chosen places and actual completion extensions

III Remark3.1.1(iii), p96 specifies V as a product, indexed by the capsule,
of the chosen place sets over one rational prime, each identified with the
places of Fmod over that prime. N_v is the product of the actual extension
degrees [K_(v^alpha):(Fmod)_(v_alpha)]. We construct precisely this arithmetic
indexing and these degrees from genuine chosen lifts of finite places. The
chosen lifts/lies-over maps are part of the source initial arithmetic data;
no desired comparison or bound is an input here.

The weights below are NOT arbitrary labels: they are denominator-clearing
products of the dimensions of the actual completionAlgebra extensions.
This file does not assert that the full source tensor-packet summand assembly,
its M-th-root system, or the global cQ3 collection has been constructed.
-/

noncomputable section
universe u v
namespace Iut.SourceFaithful.ActualSourceDeterminantWeights

open NumberField Module Iut.LocalConstruct
open Iut.SourceFaithful.ActualCompletionTower

variable {F : Type u} [Field F] [NumberField F]
variable {L : Type v} [Field L] [NumberField L] [Algebra F L]
variable (p : Nat.Primes)
variable {A : Type} [Fintype A]

/-- The actual base-field finite places over this rational prime. -/
abbrev BaseFiber := {w : FinitePlace F // residueChar w = p}

instance baseFiber_finite : Finite (BaseFiber (F := F) p) := fiber_finite (K := F) p

noncomputable instance baseFiber_fintype : Fintype (BaseFiber (F := F) p) :=
  Fintype.ofFinite _

/-- Exact product indexing of III Remark3.1.1(iii), through the chosen place bijections. -/
abbrev PacketIndex := A → BaseFiber (F := F) p

noncomputable instance packetIndex_fintype : Fintype (PacketIndex (A := A) (F := F) p) :=
by
  classical
  unfold PacketIndex
  infer_instance

variable (chosen : A → BaseFiber (F := F) p → FinitePlace L)
variable [liesOver : ∀ α w, Fact (FinitePlace.LiesOver (chosen α w) w.val)]
include liesOver

/-- The original selected finite place in every tensor factor, with no anonymous substitute. -/
def packetPlaces (v : PacketIndex (A := A) (F := F) p) (α : A) : Place L :=
  Place.finite (chosen α (v α))

theorem chosen_residueChar (α : A) (w : BaseFiber (F := F) p) :
    residueChar (chosen α w) = p :=
  (Iut.residueChar_eq_of_liesOver (liesOver α w).out).trans w.property

local instance baseIsOver (v : PacketIndex (A := A) (F := F) p) (α : A) :
    Fact (residueChar (v α).val = p) := ⟨(v α).property⟩

local instance chosenIsOver (v : PacketIndex (A := A) (F := F) p) (α : A) :
    Fact (residueChar (chosen α (v α)) = p) :=
  ⟨chosen_residueChar p chosen α (v α)⟩

local instance chosenLiesOver (v : PacketIndex (A := A) (F := F) p) (α : A) :
    Fact (FinitePlace.LiesOver (chosen α (v α)) (v α).val) := liesOver α (v α)

/-- This extension is the actual embedding of completions along F -> L. -/
noncomputable def sourceCompletionAlgebra
    (v : PacketIndex (A := A) (F := F) p) (α : A) :
    Algebra (completionAt F (v α).val) (completionAt L (chosen α (v α))) :=
  completionAlgebra (v α).val (chosen α (v α))

/-- The exact local field-extension degree prescribed by the source. -/
noncomputable def sourceDegree (v : PacketIndex (A := A) (F := F) p) (α : A) : ℕ :=
  localDegree (v α).val (chosen α (v α))

include liesOver

theorem sourceDegree_pos (v : PacketIndex (A := A) (F := F) p) (α : A) :
    0 < sourceDegree p chosen v α :=
  localDegree_pos p (v α).val (chosen α (v α))

/-- Exactly N_v = product_alpha [K_(v^alpha):(Fmod)_(v_alpha)], not a free weight. -/
def sourceNv (v : PacketIndex (A := A) (F := F) p) : ℕ :=
  ∏ α, sourceDegree p chosen v α

theorem sourceNv_pos (v : PacketIndex (A := A) (F := F) p) :
    0 < sourceNv p chosen v :=
  Finset.prod_pos (fun α _ => sourceDegree_pos p chosen v α)

/-- The exact positive exponent on this chosen arithmetic summand. -/
noncomputable def sourceWeight (v : PacketIndex (A := A) (F := F) p) : ℕ := by
  classical
  exact ∏ w ∈ Finset.univ.erase v, sourceNv p chosen w

/-- The genuine common denominator N_E in III Remark3.1.1(iv). -/
def sourceDenominator : ℕ := ∏ v, sourceNv p chosen v

theorem sourceWeight_pos (v : PacketIndex (A := A) (F := F) p) :
    0 < sourceWeight p chosen v := by
  classical
  exact Finset.prod_pos (fun w _ => sourceNv_pos p chosen w)

theorem sourceWeight_clears (v : PacketIndex (A := A) (F := F) p) :
    sourceNv p chosen v * sourceWeight p chosen v =
      sourceDenominator p chosen := by
  classical
  exact Finset.mul_prod_erase Finset.univ (sourceNv p chosen) (Finset.mem_univ v)

theorem sourceDenominator_pos : 0 < sourceDenominator p chosen :=
  Finset.prod_pos (fun v _ => sourceNv_pos p chosen v)

end Iut.SourceFaithful.ActualSourceDeterminantWeights
