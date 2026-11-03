import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.PrymPetriEtale
open scoped BigOperators
abbrev Branch := Fin 8
/-- The part containing branch 0 is the unique representative of each
unordered balanced partition. -/
def balanced : Finset (Finset Branch) :=
  ((Finset.univ : Finset Branch).powersetCard 4).filter (fun S => (0:Branch) ∈ S)
def unbalanced : Finset (Finset Branch) :=
  (Finset.univ : Finset Branch).powersetCard 2

theorem balanced_count : balanced.card=35 := by decide
theorem unbalanced_count : unbalanced.card=28 := by decide
theorem all_channel_count : balanced.card+unbalanced.card=63 := by decide

def pairs : Finset (Branch × Branch) :=
  Finset.univ.filter (fun p => p.1<p.2)
def together (S : Finset Branch) (p : Branch × Branch) : Prop :=
  (p.1 ∈ S ↔ p.2 ∈ S)
instance (S : Finset Branch) (p : Branch × Branch) : Decidable (together S p) :=
  inferInstanceAs (Decidable (p.1 ∈ S ↔ p.2 ∈ S))

theorem pair_count : pairs.card=28 := by decide
/-- Every unordered pair lies in a common block in exactly fifteen channels. -/
theorem pair_multiplicity : ∀ p ∈ pairs,
    (balanced.filter (fun S => together S p)).card=15 := by decide

/-- Exact all-channel product for arbitrary pair weights. No nonzero,
characteristic or distinctness hypotheses are required for this identity. -/
theorem all_channel_product {R : Type*} [CommMonoid R]
    (weight : Branch × Branch → R) :
    (∏ S ∈ balanced, ∏ p ∈ pairs, if together S p then weight p else 1)=
      (∏ p ∈ pairs, weight p)^15 := by
  rw [Finset.prod_comm]
  calc
    _ = ∏ p ∈ pairs, (weight p)^15 := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [←Finset.prod_filter,Finset.prod_const,pair_multiplicity p hp]
    _ = _ := by rw [Finset.prod_pow]

/-- Root-form discriminant identity for the thirty-five balanced partitions.
Each channel product is Disc(A)*Disc(B) for its two monic root polynomials. -/
theorem discriminant_product {R : Type*} [CommRing R] (a : Branch → R) :
    (∏ S ∈ balanced, ∏ p ∈ pairs,
      if together S p then (a p.1-a p.2)^2 else 1)=
      (∏ p ∈ pairs, (a p.1-a p.2)^2)^15 :=
  all_channel_product _
/-- Root-form discriminant of one monic branch factor. -/
def rootDisc {R : Type*} [CommRing R] (S : Finset Branch) (a : Branch → R) : R :=
  ∏ p ∈ pairs with p.1 ∈ S ∧ p.2 ∈ S, (a p.1-a p.2)^2

theorem channel_discriminants {R : Type*} [CommRing R]
    (S : Finset Branch) (a : Branch → R) :
    rootDisc S a*rootDisc (Finset.univ\S) a=
      ∏ p ∈ pairs, if together S p then (a p.1-a p.2)^2 else 1 := by
  unfold rootDisc
  rw [Finset.prod_filter,Finset.prod_filter,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S <;>
    simp [together,h1,h2]

theorem all_discriminants {R : Type*} [CommRing R] (a : Branch → R) :
    (∏ S ∈ balanced, rootDisc S a*rootDisc (Finset.univ\S) a)=
      (rootDisc Finset.univ a)^15 := by
  simp_rw [channel_discriminants]
  simpa [rootDisc] using discriminant_product a

/-- Every nonempty proper even subset has one of the stated block sizes.
This is the partition combinatorics, not an identification with J[2]. -/
theorem even_block_sizes (S : Finset Branch) (hn : 0<S.card)
    (hp : S.card<8) (he : Even S.card) : S.card=2 ∨ S.card=4 ∨ S.card=6 := by
  rcases he with ⟨k,hk⟩
  omega
end ArithCoh.Parshin.PrymPetriEtale

#print axioms ArithCoh.Parshin.PrymPetriEtale.balanced_count
#print axioms ArithCoh.Parshin.PrymPetriEtale.unbalanced_count
#print axioms ArithCoh.Parshin.PrymPetriEtale.all_channel_count
#print axioms ArithCoh.Parshin.PrymPetriEtale.pair_count
#print axioms ArithCoh.Parshin.PrymPetriEtale.pair_multiplicity
#print axioms ArithCoh.Parshin.PrymPetriEtale.all_channel_product
#print axioms ArithCoh.Parshin.PrymPetriEtale.discriminant_product

#print axioms ArithCoh.Parshin.PrymPetriEtale.channel_discriminants
#print axioms ArithCoh.Parshin.PrymPetriEtale.all_discriminants
#print axioms ArithCoh.Parshin.PrymPetriEtale.even_block_sizes
