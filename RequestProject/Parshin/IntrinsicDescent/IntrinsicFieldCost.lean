import RequestProject.Parshin.IntrinsicDescent.EvenRamification
import RequestProject.Parshin.IntrinsicDescent.OddDiscriminant
import RequestProject.Parshin.AbsoluteBudgetCorestriction.AggregatedCost
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.IntrinsicDescent.IntrinsicCost
open ArithCoh.Parshin.AbsoluteBudgetCorestriction

/-- The corestricted odd norm gives absolute odd-place mass at least two.
This sums EACH Gaussian prime; an even norm down to Q is never used. -/
theorem norm_forces_odd_mass {J I : Type*} (s : Finset J) (above : J → Finset I)
    (bdeg : J → ℝ) (f : J → I → ℕ) (ordP : J → I → ℤ) (n : J → ℤ)
    (hb : ∀ j ∈ s, 0 ≤ bdeg j) (hs : ∑ j ∈ s, bdeg j=2)
    (hnorm : ∀ j ∈ s, n j=∑ P ∈ above j, (f j P:ℤ)*ordP j P)
    (hodd : ∀ j ∈ s, n j%2=1) :
    2 ≤ ∑ j ∈ s, bdeg j*(∑ P ∈ above j, (((f j P:ℤ)*(ordP j P%2):ℤ):ℝ)) := by
  apply Aggregation.quadratic_prime_mass s above bdeg _ f ordP n hb hs hnorm hodd
  intro j hj
  exact le_rfl

/-- A lower bound for an ARBITRARY stable field F, not just the chosen
reconstruction tower. r is its actual relative degree after adjoining i.
Containment of L in F' is supplied by the moduli argument; even local indices
are supplied by the no-form-cancellation argument. The discriminant-account
realizations and unramified odd transfer remain explicit arithmetic inputs. -/
theorem intrinsic_field_cost {P V W : Type*} [DecidableEq P]
    (F F' L : Type*) [Field F] [Field F'] [Field L]
    [NumberField F] [NumberField F'] [NumberField L] [Algebra L F']
    (cusp contact : Finset P) (logp coeffMass : P → ℝ)
    (oddPlaces : P → Finset V) (above : P → V → Finset W)
    (fbase : P → V → ℕ) (e f d : P → V → W → ℕ)
    (relative : ℝ)
    (hlog : ∀ p ∈ cusp ∪ contact, 0 ≤ logp p)
    (hcubic : ∀ p ∈ cusp, 16 ≤ coeffMass p)
    (hcoeff : (∑ p ∈ cusp, coeffMass p*logp p/24) ≤ OddDiscriminant.normalizedOdd L)
    (hmass : ∀ p ∈ contact, 2 ≤ ∑ P ∈ oddPlaces p, fbase p P)
    (heven : ∀ p ∈ contact, ∀ P ∈ oddPlaces p, ∀ w ∈ above p P,
      0<e p P w ∧ Even (e p P w))
    (hdiff : ∀ p ∈ contact, ∀ P ∈ oddPlaces p, ∀ w ∈ above p P,
      e p P w-1 ≤ d p P w)
    (hdegree : ∀ p ∈ contact, ∀ P ∈ oddPlaces p,
      ∑ w ∈ above p P, e p P w*f p P w=Module.finrank L F')
    (hrelative :
      (∑ p ∈ contact,
        (∑ P ∈ oddPlaces p, (fbase p P:ℝ)*(∑ w ∈ above p P, (f p P w:ℝ)*(d p P w:ℝ)))/
          (24*(Module.finrank L F':ℝ))*logp p) ≤ relative)
    (htower : OddDiscriminant.normalizedOdd L+relative ≤ OddDiscriminant.normalizedOdd F')
    (hodd : OddDiscriminant.normalizedOdd F'=OddDiscriminant.normalizedOdd F) :
    (2/3)*(∑ p ∈ cusp, logp p)+(1/24)*(∑ p ∈ contact, logp p) ≤
      Tower.normalizedDiscriminant F := by
  have hc : (2/3)*(∑ p ∈ cusp, logp p) ≤ OddDiscriminant.normalizedOdd L := by
    apply le_trans ?_ hcoeff
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => Different.coefficient_prime_cost _ _ (hcubic p hp) (hlog p (Finset.mem_union_left _ hp)))
  have hr : (1/24)*(∑ p ∈ contact, logp p) ≤ relative := by
    apply le_trans ?_ hrelative
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hh := Ramification.intrinsic_prime_cost (oddPlaces p) (above p) (fbase p) (e p) (f p) (d p)
      (Module.finrank L F') (Module.finrank_pos (R:=L) (M:=F'))
      (hmass p hp) (heven p hp) (hdiff p hp) (hdegree p hp)
    exact mul_le_mul_of_nonneg_right hh (hlog p (Finset.mem_union_right _ hp))
  apply OddDiscriminant.intrinsic_transfer F F' _ ?_ hodd
  linarith
end ArithCoh.Parshin.IntrinsicDescent.IntrinsicCost
