module
public import RequestProject.Parshin.Absorption.Quotients
set_option autoImplicit false
set_option maxHeartbeats 8000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Absorption

/-- Deck fixation and the other two characters force their coefficients to
vanish. Slope-two exclusion is a conclusion, not a graph input. -/
theorem slope_two_exclusion {E : Type*} (b : Fin 3 → E → ℤ) (deck : Fin 3 → E → E)
    (hfix : ∀ i e, |b i e| = 2 → deck i e = e)
    (hchar : ∀ i j e, i ≠ j → b j (deck i e) = -b j e)
    {i : Fin 3} {e : E} (hi : |b i e| = 2) : ∀ j, j ≠ i → b j e = 0 := by
  intro j hj
  have hh := hchar i j e (Ne.symm hj)
  rw [hfix i e hi] at hh
  omega

theorem edge_square_budget (b : Fin 3 → ℤ) (hb : ∀ i, |b i| ≤ 2)
    (hex : ∀ i, |b i| = 2 → ∀ j, j ≠ i → b j = 0) :
    (∑ i, (b i:ℝ)^2) ≤ 4 := by
  classical
  by_cases h : ∃ i, |b i| = 2
  · obtain ⟨i,hi⟩ := h
    have he : ∀ j, j ≠ i → (b j:ℝ)^2 = 0 := by intro j hj; rw [hex i hi j hj]; norm_num
    rw [Finset.sum_eq_single i]
    · have hsq : (b i:ℝ)^2 = 4 := by
        have hR : |(b i:ℝ)| = 2 := by exact_mod_cast hi
        nlinarith [sq_abs (b i:ℝ)]
      exact hsq.le
    · intro j _ hj; exact he j hj
    · simp
  · have hsq (i : Fin 3) : (b i:ℝ)^2 ≤ 1 := by
      have hne : |b i| ≠ 2 := fun hi => h ⟨i,hi⟩
      have ha : |b i| ≤ 1 := by have hh := hb i; omega
      have hi := abs_le.mp ha
      have hl : (-1:ℝ) ≤ b i := by exact_mod_cast hi.1
      have hu : (b i:ℝ) ≤ 1 := by exact_mod_cast hi.2
      nlinarith
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hsq i)
    norm_num at hs
    linarith

/-- The energy above each target edge follows from expansion, length and
signed-flow rules. Both trees and the unique cycle are present. -/
theorem pullback_energy {E J : Type*} [Fintype E] [Fintype J] [DecidableEq J]
    (f : E → J) (m length : E → ℝ) (ell : J → ℝ) (cycle : J → Prop) [DecidablePred cycle]
    (b : E → ℝ) (d : ℝ)
    (hdegree : ∀ j, ∑ e : E with f e = j, m e = d)
    (hlength : ∀ e, ell (f e) = m e*length e)
    (hflow : ∀ e, b e^2 = if cycle (f e) then m e^2 else 0) :
    (∑ e, length e*b e^2) = d*∑ j, if cycle j then ell j else 0 := by
  classical
  have hfiber (j : J) : (∑ e : E with f e = j, length e*b e^2) =
      d*(if cycle j then ell j else 0) := by
    by_cases hc : cycle j
    · calc (∑ e : E with f e = j, length e*b e^2) =
            ∑ e : E with f e = j, ell j*m e := by
              apply Finset.sum_congr rfl
              intro e he
              have hfe := (Finset.mem_filter.mp he).2
              rw [hflow e,hfe,if_pos hc,← hfe,hlength e]; ring
           _ = ell j*(∑ e : E with f e = j, m e) := by rw [Finset.mul_sum]
           _ = d*(if cycle j then ell j else 0) := by rw [hdegree j,if_pos hc]; ring
    · have hz : (∑ e : E with f e = j, length e*b e^2) = 0 := by
        apply Finset.sum_eq_zero
        intro e he
        rw [hflow e,(Finset.mem_filter.mp he).2,if_neg hc,mul_zero]
      rw [hz,if_neg hc,mul_zero]
  calc (∑ e, length e*b e^2) = ∑ j, ∑ e : E with f e = j, length e*b e^2 := by
         symm; simpa using Finset.sum_fiberwise_eq_sum_filter Finset.univ Finset.univ f (fun e => length e*b e^2)
       _ = ∑ j, d*(if cycle j then ell j else 0) := by simp_rw [hfiber]
       _ = d*∑ j, if cycle j then ell j else 0 := by rw [Finset.mul_sum]

/-- Energy plus bridge vanishing and deck characters give factor two.
`nonbridge` is the refined stable core; its total length is identified below
only after the estimate is proved. -/
theorem simultaneous_local {E : Type*} [Fintype E]
    (b : Fin 3 → E → ℤ) (deck : Fin 3 → E → E) (length : E → ℝ)
    (nonbridge : Finset E) (ell : Fin 3 → ℝ)
    (hlen : ∀ e, 0 ≤ length e) (hb : ∀ i e, |b i e| ≤ 2)
    (hfix : ∀ i e, |b i e| = 2 → deck i e = e)
    (hchar : ∀ i j e, i ≠ j → b j (deck i e) = -b j e)
    (hbridge : ∀ e ∉ nonbridge, ∀ i, b i e = 0)
    (henergy : ∀ i, ∑ e, length e*(b i e:ℝ)^2 = 2*ell i) :
    (∑ i, ell i) ≤ 2*∑ e ∈ nonbridge, length e := by
  classical
  have hedge (e : E) : (∑ i, (b i e:ℝ)^2) ≤ 4 :=
    edge_square_budget (fun i => b i e) (fun i => hb i e)
      (fun i hi j hj => slope_two_exclusion b deck hfix hchar hi j hj)
  have hz : ∀ e ∉ nonbridge, length e*(∑ i, (b i e:ℝ)^2) = 0 := by
    intro e he; simp [hbridge e he]
  have hs : (∑ e, length e*(∑ i, (b i e:ℝ)^2)) ≤ 4*∑ e ∈ nonbridge, length e := by
    rw [← Finset.sum_subset (Finset.subset_univ nonbridge) (fun e _ he => hz e he),Finset.mul_sum]
    exact Finset.sum_le_sum (fun e _ => by simpa [mul_comm] using mul_le_mul_of_nonneg_left (hedge e) (hlen e))
  have he : (∑ e, length e*(∑ i, (b i e:ℝ)^2)) = 2*∑ i, ell i := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [henergy]
  rw [he] at hs; linarith

/-- Arithmetic normalization is a positive weighted sum, including all
finite primes and all places in a stable-reduction extension. -/
theorem simultaneous_global {W : Type*} (places : Finset W) (weight : W → ℝ)
    (ell : Fin 3 → W → ℝ) (δ : W → ℝ) {degree : ℝ} (hd : 0 < degree)
    (hw : ∀ w ∈ places, 0 ≤ weight w) (hl : ∀ w ∈ places, (∑ i, ell i w) ≤ 2*δ w) :
    (∑ i, (∑ w ∈ places, weight w*ell i w)/degree) ≤
      2*((∑ w ∈ places, weight w*δ w)/degree) := by
  simp_rw [div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hs := Finset.sum_le_sum (fun w hw' => mul_le_mul_of_nonneg_left (hl w hw') (hw w hw'))
  simp_rw [mul_left_comm (weight _) 2,← Finset.mul_sum] at hs
  nlinarith [inv_pos.mpr hd]

/-- An expansion equal to the full degree has exactly one source edge in
its fiber. This proves deck fixation from the finite map data. -/
theorem full_slope_unique {E J : Type*} [Fintype E] [DecidableEq E] [DecidableEq J]
    (f : E → J) (m : E → ℝ) (hm : ∀ e, 0 < m e)
    (hdegree : ∀ j, ∑ e : E with f e = j, m e = 2)
    {e e' : E} (he : m e = 2) (hf : f e' = f e) : e' = e := by
  classical
  by_contra hne
  let S := Finset.univ.filter (fun x => f x = f e)
  have hmem : e ∈ S := by simp [S]
  have hother : e' ∈ S.erase e := by simp [S,hf,hne]
  have hs : (∑ x ∈ S.erase e, m x) = 0 := by
    have hh := Finset.sum_erase_add S m hmem
    have hd : (∑ x ∈ S, m x) = 2 := hdegree (f e)
    rw [he,hd] at hh
    linarith
  have hle := Finset.single_le_sum (fun x (_ : x ∈ S.erase e) => (hm x).le) hother
  rw [hs] at hle
  linarith [hm e']

structure CircleCover (E : Type*) [Fintype E] (length : E → ℝ) where
  target : Type
  finite : Fintype target
  decEq : DecidableEq target
  f : E → target
  expansion : E → ℝ
  expansion_pos : ∀ e, 0 < expansion e
  degree : letI := decEq; ∀ j, ∑ e : E with f e = j, expansion e = 2
  ell : target → ℝ
  cycle : Finset target
  b : E → ℤ
  length_rule : ∀ e, ell (f e) = expansion e*length e
  flow_rule : letI := decEq; ∀ e, (b e:ℝ)^2 = if f e ∈ cycle then (expansion e)^2 else 0

attribute [instance] CircleCover.finite CircleCover.decEq

def CircleCover.circleLength {E : Type*} [Fintype E] {length : E → ℝ}
    (c : CircleCover E length) : ℝ := ∑ j, if j ∈ c.cycle then c.ell j else 0

theorem cover_energy {E : Type*} [Fintype E] {length : E → ℝ}
    (c : CircleCover E length) : (∑ e, length e*(c.b e:ℝ)^2) = 2*c.circleLength := by
  exact pullback_energy c.f c.expansion length c.ell (fun j => j ∈ c.cycle)
    (fun e => (c.b e:ℝ)) 2 c.degree c.length_rule c.flow_rule

theorem cover_coefficient_bound {E : Type*} [Fintype E] {length : E → ℝ}
    (c : CircleCover E length) (e : E) : |c.b e| ≤ 2 := by
  classical
  have he : c.expansion e ≤ 2 := by
    have hh := Finset.single_le_sum (fun x (_ : x ∈ Finset.univ.filter (fun x => c.f x = c.f e)) => (c.expansion_pos x).le)
      (show e ∈ Finset.univ.filter (fun x => c.f x = c.f e) by simp)
    rwa [c.degree] at hh
  have hf := c.flow_rule e
  have hb : (c.b e:ℝ)^2 ≤ 4 := by
    split_ifs at hf <;> nlinarith [c.expansion_pos e]
  have ha : |(c.b e:ℝ)| ≤ 2 := by nlinarith [sq_abs (c.b e:ℝ),abs_nonneg (c.b e:ℝ)]
  exact_mod_cast ha

theorem cover_deck_fix {E : Type*} [Fintype E] [DecidableEq E] {length : E → ℝ}
    (c : CircleCover E length) (deck : E → E) (hinvariant : ∀ e, c.f (deck e) = c.f e)
    {e : E} (h : |c.b e| = 2) : deck e = e := by
  have hR : |(c.b e:ℝ)| = 2 := by exact_mod_cast h
  have hb : (c.b e:ℝ)^2 = 4 := by nlinarith [sq_abs (c.b e:ℝ)]
  have hf := c.flow_rule e
  have he : c.expansion e = 2 := by split_ifs at hf <;> nlinarith [c.expansion_pos e]
  exact full_slope_unique c.f c.expansion c.expansion_pos c.degree he (hinvariant e)

/-- All new cover-to-energy and full-degree uniqueness deductions are composed
before the local inequality. Compatible skeleta and the characters remain
standard geometric realization inputs. -/
theorem simultaneous_from_covers {E : Type*} [Fintype E] [DecidableEq E]
    (length : E → ℝ) (covers : Fin 3 → CircleCover E length) (deck : Fin 3 → E → E)
    (nonbridge : Finset E) (hlen : ∀ e, 0 ≤ length e)
    (hinvariant : ∀ i e, (covers i).f (deck i e) = (covers i).f e)
    (hchar : ∀ i j e, i ≠ j → (covers j).b (deck i e) = -(covers j).b e)
    (hbridge : ∀ e ∉ nonbridge, ∀ i, (covers i).b e = 0) :
    (∑ i, (covers i).circleLength) ≤ 2*∑ e ∈ nonbridge, length e := by
  exact simultaneous_local (fun i => (covers i).b) deck length nonbridge
    (fun i => (covers i).circleLength) hlen
    (fun i e => cover_coefficient_bound (covers i) e)
    (fun i _ h => cover_deck_fix (covers i) (deck i) (hinvariant i) h)
    hchar hbridge (fun i => cover_energy (covers i))

end ArithCoh.Parshin.Absorption
