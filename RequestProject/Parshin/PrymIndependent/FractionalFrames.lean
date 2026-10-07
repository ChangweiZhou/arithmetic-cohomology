module
public import RequestProject.Parshin.PrymIndependent.GeneralFrames
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Order.AddGroupWithTop
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymIndependent

variable {K Γ : Type*} [Field K] [LinearOrderedAddCommGroupWithTop Γ]
variable {r m : ℕ}

/-- Additive valuations of finite products, retaining infinite values.
The ordered target can be `WithTop ℤ`, so finite values may be negative. -/
theorem fractional_valuation_product {ι : Type*} [Fintype ι]
    (ν : AddValuation K Γ) (c : ι → K) :
    ν (∏ i, c i) = ∑ i, ν (c i) := by
  classical
  have hall (s : Finset ι) : ν (∏ i ∈ s, c i) = ∑ i ∈ s, ν (c i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ν.map_mul, ih]
  exact hall Finset.univ

/-- Minimum order of the complete maximal-minor system of a matrix over
the field. This is a finite minimum, not an integral ideal order. Repeated
column selections are retained and have determinant zero. -/
def fractionalPacketOrder [Nonempty (Fin r → Fin m)]
    (ν : AddValuation K Γ) (A : Matrix (Fin r) (Fin m) K) : Γ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s : Fin r → Fin m =>
    ν (A.submatrix id s).det)

/-- The finite minimum is attained, also when every maximal minor is zero. -/
theorem fractional_packet_order_attained [Nonempty (Fin r → Fin m)]
    (ν : AddValuation K Γ) (A : Matrix (Fin r) (Fin m) K) :
    ∃ s : Fin r → Fin m,
      fractionalPacketOrder ν A = ν (A.submatrix id s).det ∧
      ∀ t, ν (A.submatrix id s).det ≤ ν (A.submatrix id t).det := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Fin r → Fin m))) Finset.univ_nonempty
    (fun s : Fin r → Fin m => ν (A.submatrix id s).det)
  refine ⟨s, hs, ?_⟩
  intro t
  rw [← hs]
  exact Finset.inf'_le _ (Finset.mem_univ t)

/-- Fractional row-column frame law. All matrices and frame factors live
in the field, not in its valuation ring. No nonzero or full-rank hypotheses
are needed for this equality with infinite values. -/
theorem fractional_frame_minor_order
    (ν : AddValuation K Γ) (T : Matrix (Fin r) (Fin r) K)
    (raw stable : Matrix (Fin r) (Fin m) K) (c : Fin m → K)
    (h : T * stable = raw * Matrix.diagonal c) (s : Fin r → Fin m) :
    ν T.det + ν (stable.submatrix id s).det =
      ν (raw.submatrix id s).det + ∑ j, ν (c (s j)) := by
  have hh := congrArg ν (PrymUniversal.frame_minor_identity T raw stable c h s)
  simpa only [AddValuation.map_mul, fractional_valuation_product] using hh

/-- The optimized field-valued frame law allows negative source weights.
It uses addition and stays valid for singular target transformations;
the coordinate identity is an input, not a stable geometric realization. -/
theorem fractional_weighted_packet_minimum [Nonempty (Fin r → Fin m)]
    (ν : AddValuation K Γ) (T : Matrix (Fin r) (Fin r) K)
    (raw stable : Matrix (Fin r) (Fin m) K) (c : Fin m → K)
    (h : T * stable = raw * Matrix.diagonal c) :
    ∃ s : Fin r → Fin m,
      ν T.det + fractionalPacketOrder ν stable =
        ν (raw.submatrix id s).det + ∑ j, ν (c (s j)) ∧
      ∀ u, ν (raw.submatrix id s).det + ∑ j, ν (c (s j)) ≤
        ν (raw.submatrix id u).det + ∑ j, ν (c (u j)) := by
  obtain ⟨s, hs, hmin⟩ := fractional_packet_order_attained ν stable
  refine ⟨s, ?_, ?_⟩
  · rw [hs, fractional_frame_minor_order ν T raw stable c h s]
  · intro u
    rw [← fractional_frame_minor_order ν T raw stable c h s,
      ← fractional_frame_minor_order ν T raw stable c h u]
    exact add_le_add (le_refl _) (hmin u)

/-- Recovering the stable minimum by subtraction is valid only when the
target determinant has finite valuation. No finiteness of the selected
raw minor or source weights is assumed. No integral lattices are constructed. -/
theorem fractional_packet_order_subtraction [Nonempty (Fin r → Fin m)]
    (ν : AddValuation K Γ) (T : Matrix (Fin r) (Fin r) K)
    (raw stable : Matrix (Fin r) (Fin m) K) (c : Fin m → K)
    (h : T * stable = raw * Matrix.diagonal c) (hT : ν T.det ≠ ⊤) :
    ∃ s : Fin r → Fin m,
      fractionalPacketOrder ν stable =
        (ν (raw.submatrix id s).det + ∑ j, ν (c (s j))) - ν T.det ∧
      ∀ u, ν (raw.submatrix id s).det + ∑ j, ν (c (s j)) ≤
        ν (raw.submatrix id u).det + ∑ j, ν (c (u j)) := by
  obtain ⟨s, he, hmin⟩ := fractional_weighted_packet_minimum ν T raw stable c h
  refine ⟨s, ?_, hmin⟩
  calc
    fractionalPacketOrder ν stable =
        -ν T.det + (ν T.det + fractionalPacketOrder ν stable) :=
      (LinearOrderedAddCommGroupWithTop.neg_add_cancel_left_of_ne_top hT _).symm
    _ = -ν T.det + (ν (raw.submatrix id s).det + ∑ j, ν (c (s j))) := by rw [he]
    _ = (ν (raw.submatrix id s).det + ∑ j, ν (c (s j))) - ν T.det := by
      rw [sub_eq_add_neg, add_comm]

end ArithCoh.Parshin.PrymIndependent
