import Mathlib.Tactic

/-! Exact weighted optimization of a finite ramification profile.
The geometric Riemann--Hurwitz and fibre-degree identities remain explicit
producer obligations, not asserted facts about a constructed rational map. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.IterationThirtyTwo

def nodeWeights : Fin 8 → ℝ := ![6,6,4,4,2,2,1,1]
def reducedBoundary (d : ℝ) (r : Fin 8→ℝ) : ℝ := ∑ i, nodeWeights i*(d-r i)
def profileMass (r : Fin 8→ℝ) : ℝ := ∑ i, r i

theorem boundary_expansion (d : ℝ) (r : Fin 8→ℝ) :
    reducedBoundary d r=26*d-6*r 0-6*r 1-4*r 2-4*r 3-2*r 4-2*r 5-r 6-r 7 := by
  simp [reducedBoundary,nodeWeights,Fin.sum_univ_succ]
  ring

theorem profile_expansion (r : Fin 8→ℝ) :
    profileMass r=r 0+r 1+r 2+r 3+r 4+r 5+r 6+r 7 := by
  simp [profileMass,Fin.sum_univ_succ]
  ring

/-- Sharp bound from the actual weighted linear functional and RH budget. -/
theorem weighted_ramification_bound {d : ℝ} {r : Fin 8→ℝ}
    (hr : ∀ i, 0≤r i) (hb : profileMass r≤2*d-2) :
    14*d+12≤reducedBoundary d r := by
  rw [boundary_expansion]
  rw [profile_expansion] at hb
  linarith [hr 0,hr 1,hr 2,hr 3,hr 4,hr 5,hr 6,hr 7]

/-- Equality forces the entire profile onto the two six-node fibres and
saturates each fibre deficit. The converse is also proved. -/
theorem weighted_ramification_equality {d : ℝ} {r : Fin 8→ℝ}
    (hr : ∀ i, 0≤r i) (hcap : ∀ i, r i≤d-1)
    (hb : profileMass r≤2*d-2) :
    reducedBoundary d r=14*d+12 ↔
      r 0=d-1 ∧ r 1=d-1 ∧ (∀ (i : Fin 8), 2 ≤ (i : ℕ) → r i = 0) := by
  rw [boundary_expansion]
  rw [profile_expansion] at hb
  constructor
  · intro h
    have h2 : r 2=0 := by linarith [hr 2,hr 3,hr 4,hr 5,hr 6,hr 7]
    have h3 : r 3=0 := by linarith [hr 2,hr 3,hr 4,hr 5,hr 6,hr 7]
    have h4 : r 4=0 := by linarith [hr 2,hr 3,hr 4,hr 5,hr 6,hr 7]
    have h5 : r 5=0 := by linarith [hr 2,hr 3,hr 4,hr 5,hr 6,hr 7]
    have h6 : r 6=0 := by linarith [hr 2,hr 3,hr 4,hr 5,hr 6,hr 7]
    have h7 : r 7=0 := by linarith [hr 2,hr 3,hr 4,hr 5,hr 6,hr 7]
    refine ⟨by linarith [hcap 0,hcap 1],by linarith [hcap 0,hcap 1],?_⟩
    intro i hi
    fin_cases i <;> simp_all
  · rintro ⟨h0,h1,hh⟩
    have h2 := hh 2 (by decide)
    have h3 := hh 3 (by decide)
    have h4 := hh 4 (by decide)
    have h5 := hh 5 (by decide)
    have h6 := hh 6 (by decide)
    have h7 := hh 7 (by decide)
    rw [h0,h1,h2,h3,h4,h5,h6,h7]
    ring

/-- The extremal profile is exhibited, rather than assumed to exist. -/
def extremalProfile (d : ℝ) : Fin 8→ℝ := ![d-1,d-1,0,0,0,0,0,0]

theorem extremal_profile_feasible {d : ℝ} (hd : 1≤d) :
    (∀ i, 0≤extremalProfile d i) ∧ (∀ i, extremalProfile d i≤d-1) := by
  constructor <;> intro i <;> fin_cases i <;> simp [extremalProfile] <;> linarith

theorem extremal_profile_budget (d : ℝ) : profileMass (extremalProfile d)=2*d-2 := by
  simp [profileMass,extremalProfile,Fin.sum_univ_succ]
  ring

theorem extremal_profile_boundary (d : ℝ) : reducedBoundary d (extremalProfile d)=14*d+12 := by
  rw [boundary_expansion]
  simp [extremalProfile]
  ring

end ArithCoh.Parshin.IterationThirtyTwo
