import RequestProject.Faltings.Calculus.ForwardVerticalComponentCartierLength
import Mathlib.Data.ENat.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Faltings §2: finite integer intersection multiplicities from vertical Cartier factors

The local component identity is first obtained in ℕ∞:
  L(e,π) = Σ_i m_i · L(e,t_i).

Converting this immediately by toNat would be UNSOUND if the
summed length were ⊤, because toNat(⊤)=0. This module derives
the precise finite-normalization theorem:

If the original WHOLE-FIBRE intersection length is finite,
then the ENat sum can be converted term by term, giving

   L(e,π).toNat = Σ_i m_i * L(e,t_i).toNat.

Each factor with positive multiplicity automatically has finite
length; zero-multiplicity factors make zero contribution even
if their standalone length has no reason to be finite.

The whole-fibre finiteness will be provided by the actual
finite DRR horizontal fibre, via the previous hKernel/Artinian
geometry, not asserted as a standalone arithmetic pairing law.

No new intersection model, numerical pairing, or
residue-degree-one shortcut is used.
Lean source-only WIP; no kernel proof receipt.
-/

set_option autoImplicit false
noncomputable section

open ArithCoh.Mumford.SurfaceCartierIntersection
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

/-- A FINITE ℕ∞ finset sum can be transported to the natural
numbers termwise. Finiteness of the whole sum is essential;
none of the summands is silently truncated at ⊤. -/
theorem enat_toNat_sum_of_ne_top
    {ι : Type*} (s : Finset ι) (f : ι → ℕ∞)
    (hFinite : (∑ i ∈ s, f i) ≠ ⊤) :
    (∑ i ∈ s, f i).toNat = ∑ i ∈ s, (f i).toNat := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      have hFi : f i ≠ ⊤ := by
        intro h
        apply hFinite
        simp [Finset.sum_insert hi, h]
      have hTail : (∑ j ∈ s, f j) ≠ ⊤ := by
        intro h
        apply hFinite
        simp [Finset.sum_insert hi, h]
      simp only [Finset.sum_insert hi]
      rw [ENat.toNat_add hFi hTail, ih hTail]

variable {A : Type*} [CommRing A]

/-- Original local fibre factorization gives an EXACT natural
number multiplicity identity once the whole genuine intersection
algebra has finite module length.

The proof uses the nontruncated ℕ∞ identity from the previous
exact-sequence computation, then the derived finite-sum lemma. -/
theorem finiteCartierIntersectionLength_verticalComponentSum_toNat
    {ι : Type*} (e π : A)
    (s : Finset ι) (t : ι → A) (m : ι → ℕ)
    (u : Aˣ)
    (hπ : π = (u : A) * ∏ i ∈ s, t i ^ m i)
    (hπRegular : IsRegular (Ideal.Quotient.mk (firstIdeal A e) π))
    (hFinite :
      finiteCartierIntersectionLength A e π ≠ ⊤) :
    (finiteCartierIntersectionLength A e π).toNat =
      ∑ i ∈ s,
        m i * (finiteCartierIntersectionLength A e (t i)).toNat := by
  have hEq :
      finiteCartierIntersectionLength A e π =
        ∑ i ∈ s, (m i : ℕ∞) *
          finiteCartierIntersectionLength A e (t i) :=
    finiteCartierIntersectionLength_verticalComponentSum
      e π s t m u hπ hπRegular
  have hSum : (∑ i ∈ s, (m i : ℕ∞) *
      finiteCartierIntersectionLength A e (t i)) ≠ ⊤ := by
    rw [← hEq]
    exact hFinite
  rw [hEq, enat_toNat_sum_of_ne_top s
    (fun i => (m i : ℕ∞) *
      finiteCartierIntersectionLength A e (t i)) hSum]
  simp only [ENat.toNat_mul, ENat.toNat_coe]

/-- A positive-multiplicity component factor has finite
intersection length whenever the genuine WHOLE fibre does.
This is a derived non-circular consequence of nonnegative
extended-natural summands, important before using per-component
natural-number arithmetic weights. -/
theorem finiteCartierIntersectionLength_component_finite
    {ι : Type*} (e π : A)
    (s : Finset ι) (t : ι → A) (m : ι → ℕ)
    (u : Aˣ)
    (hπ : π = (u : A) * ∏ i ∈ s, t i ^ m i)
    (hπRegular : IsRegular (Ideal.Quotient.mk (firstIdeal A e) π))
    (hFinite : finiteCartierIntersectionLength A e π ≠ ⊤)
    (i : ι) (hi : i ∈ s) (hmi : 0 < m i) :
    finiteCartierIntersectionLength A e (t i) ≠ ⊤ := by
  have hEq :=
    finiteCartierIntersectionLength_verticalComponentSum
      e π s t m u hπ hπRegular
  have hTerm :
      (m i : ℕ∞) * finiteCartierIntersectionLength A e (t i) ≠ ⊤ := by
    have hLe :
        (m i : ℕ∞) * finiteCartierIntersectionLength A e (t i) ≤
          ∑ j ∈ s, (m j : ℕ∞) *
            finiteCartierIntersectionLength A e (t j) :=
      Finset.single_le_sum (fun j hj => bot_le) hi
    exact ne_top_of_le_ne_top hLe (by rw [← hEq]; exact hFinite)
  intro hTop
  have hm : (m i : ℕ∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hmi)
  simpa only [hTop, ENat.mul_top, hm, if_neg hm] using hTerm

end ArithCoh.Faltings.Calculus
