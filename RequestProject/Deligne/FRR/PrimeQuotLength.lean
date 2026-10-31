import Mathlib.RingTheory.OrderOfVanishing
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.AtPrime.Basic
import RequestProject.Deligne.Noether.LengthResidue


/-! # FRR M5b, R3 (worker wF2): length additivity along a prime

For an ideal `P` of a commutative ring `O` (in the application `P = I_p`, the ideal of the horizontal
prime at a closed point `x`, and `O = 𝒪_{X,x}`):
* `length_quot_sup_span_eq_ord`: `ℓ_O(O/(P + (g))) = Ring.ord (O/P) ḡ`;
* `length_quot_sup_span_mul`: for `P` prime and `h ∉ P`,
  `ℓ(O/(P + (gh))) = ℓ(O/(P + (g))) + ℓ(O/(P + (h)))` (`Ring.ord_mul` on the domain `O/P`);
* `length_quot_sup_span_prod`: `ℓ(O/(P + (u ∏ s))) = Σ_{q ∈ s} ℓ(O/(P + (q)))`;
* `ring_ord_atPrime_of_span_eq`, `ring_ord_atPrime_of_not_mem`: `Ring.ord` in `O_Q` of a generator
  of `Q` is `1`, of an element outside `Q` is `0`.
-/

set_option autoImplicit false

open IsLocalRing

namespace ArithCoh.Deligne.FRR

variable {O : Type*} [CommRing O]

/-- An `ℕ∞`-valued function that is additive on products with good right factor and vanishes on
units is additive along `u · ∏ s`. -/
theorem multiset_prod_additive (F : O → ℕ∞) (T : O → Prop)
    (hmul : ∀ g h : O, T h → F (g * h) = F g + F h) (hunit : ∀ u : O, IsUnit u → F u = 0)
    (u : O) (hu : IsUnit u) (s : Multiset O) (hs : ∀ q ∈ s, T q) :
    F (u * s.prod) = (s.map F).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [hunit u hu]
  | cons q s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      show u * (q * s.prod) = (u * s.prod) * q by ring,
      hmul _ _ (hs q (Multiset.mem_cons_self q s)),
      ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr)), add_comm]

/-- `Ring.ord` of a unit is `0`. -/
theorem ring_ord_of_isUnit {R : Type*} [CommRing R] {u : R} (hu : IsUnit u) : Ring.ord R u = 0 := by
  unfold Ring.ord
  rw [Ideal.span_singleton_eq_top.mpr hu]
  haveI : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Module.length_eq_zero

/-- `ℓ_O(O/(P + (g))) = ord_{O/P}(ḡ)`. -/
theorem length_quot_sup_span_eq_ord (P : Ideal O) (g : O) :
    Module.length O (O ⧸ (P ⊔ Ideal.span {g})) =
      Ring.ord (O ⧸ P) (Ideal.Quotient.mk P g) := by
  rw [ArithCoh.Deligne.Noether.length_quot_sup_eq, Ideal.map_span, Set.image_singleton]
  rfl

/-- **Length additivity along a prime**: for `h ∉ P`,
`ℓ(O/(P + (gh))) = ℓ(O/(P + (g))) + ℓ(O/(P + (h)))`. -/
theorem length_quot_sup_span_mul (P : Ideal O) [P.IsPrime] (g h : O) (hh : h ∉ P) :
    Module.length O (O ⧸ (P ⊔ Ideal.span {g * h})) =
      Module.length O (O ⧸ (P ⊔ Ideal.span {g})) + Module.length O (O ⧸ (P ⊔ Ideal.span {h})) := by
  simp only [length_quot_sup_span_eq_ord, map_mul]
  apply Ring.ord_mul
  exact mem_nonZeroDivisors_of_ne_zero (fun h0 => hh (Ideal.Quotient.eq_zero_iff_mem.mp h0))

/-- A unit cuts out the empty locus. -/
theorem length_quot_sup_span_unit (P : Ideal O) (u : O) (hu : IsUnit u) :
    Module.length O (O ⧸ (P ⊔ Ideal.span {u})) = 0 := by
  rw [length_quot_sup_span_eq_ord]
  exact ring_ord_of_isUnit (hu.map _)

/-- `ℓ(O/(P + (u ∏ s))) = Σ_{q ∈ s} ℓ(O/(P + (q)))` when no `q ∈ s` lies in `P`. -/
theorem length_quot_sup_span_prod (P : Ideal O) [P.IsPrime] (u : O) (hu : IsUnit u)
    (s : Multiset O) (hs : ∀ q ∈ s, q ∉ P) :
    Module.length O (O ⧸ (P ⊔ Ideal.span {u * s.prod})) =
      (s.map fun q => Module.length O (O ⧸ (P ⊔ Ideal.span {q}))).sum :=
  multiset_prod_additive (fun g => Module.length O (O ⧸ (P ⊔ Ideal.span {g}))) (· ∉ P)
    (fun g h hh => length_quot_sup_span_mul P g h hh)
    (fun u hu => length_quot_sup_span_unit P u hu) u hu s hs

variable (Q : Ideal O) [Q.IsPrime]

/-- The order at `Q` of a generator of `Q` is `1`. -/
theorem ring_ord_atPrime_of_span_eq {q : O} (hq : Ideal.span {q} = Q) :
    Ring.ord (Localization.AtPrime Q) (algebraMap O (Localization.AtPrime Q) q) = 1 := by
  unfold Ring.ord
  have hm : Ideal.span {algebraMap O (Localization.AtPrime Q) q} =
      maximalIdeal (Localization.AtPrime Q) := by
    rw [show Ideal.span {algebraMap O (Localization.AtPrime Q) q} =
      (Ideal.span {q}).map (algebraMap O (Localization.AtPrime Q)) by
        rw [Ideal.map_span, Set.image_singleton], hq,
      IsLocalization.AtPrime.map_eq_maximalIdeal Q]
  rw [hm, Module.length_eq_one_iff, isSimpleModule_iff_isCoatom]
  exact (maximalIdeal.isMaximal _).out

/-- The order at `Q` of an element outside `Q` is `0`. -/
theorem ring_ord_atPrime_of_not_mem {q : O} (hq : q ∉ Q) :
    Ring.ord (Localization.AtPrime Q) (algebraMap O (Localization.AtPrime Q) q) = 0 :=
  ring_ord_of_isUnit (IsLocalization.map_units (Localization.AtPrime Q) (⟨q, hq⟩ : Q.primeCompl))

end ArithCoh.Deligne.FRR
