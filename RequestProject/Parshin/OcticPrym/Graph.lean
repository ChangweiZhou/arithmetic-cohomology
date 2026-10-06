module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.OcticPrym

/-- Boundary of d edges oriented between the same two vertices. -/
def edgeBoundary {d : ℕ} (v : Fin d → ℂ) : Fin 2 → ℂ :=
  ![-∑ i, v i, ∑ i, v i]

theorem augmentation_kernel {d : ℕ} (v : Fin d → ℂ) :
    edgeBoundary v = 0 ↔ ∑ i, v i=0 := by
  constructor
  · intro h; have hh := congrFun h 1; simpa [edgeBoundary] using hh
  · intro h; ext i; fin_cases i <;> simp [edgeBoundary,h]

def swapEdges (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![v 1,v 0]

theorem collision_character {v : Fin 2 → ℂ} (h : edgeBoundary v=0) :
    swapEdges v = -v := by
  have hh := (augmentation_kernel v).mp h
  simp only [Fin.sum_univ_two] at hh
  ext i; fin_cases i <;> simp [swapEdges] <;> linear_combination hh

theorem deck_four (v : Fin 2 → ℂ) :
    swapEdges (swapEdges (swapEdges (swapEdges v)))=v := by
  ext i; fin_cases i <;> simp [swapEdges]

theorem primitive_projection_zero {v : Fin 2 → ℂ}
    (h : swapEdges (swapEdges (swapEdges (swapEdges v))) = -v) : v=0 := by
  rw [deck_four] at h
  ext i
  have hh := congrFun h i
  simp only [Pi.neg_apply] at hh
  change v i=0
  linear_combination hh / 2

/-- A faithful character cannot factor through a proper quotient of order d.
`ρ` is the scalar deck character, with its exact order N. -/
theorem faithful_filter {N d : ℕ} {ρ : ℂ} (horder : orderOf ρ=N)
    (hperiod : ρ^d=1) (hd : d ∣ N) : d=N := by
  have hNd : N ∣ d := by rw [← horder]; exact orderOf_dvd_of_pow_eq_one hperiod
  exact Nat.dvd_antisymm hd hNd

/-- Iterating the edge action forces its eigenvalue to have quotient order. -/
theorem eigen_period {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] V) {v : V} {ρ : ℂ} {d : ℕ}
    (h : T v=ρ • v) (hperiod : (T^d) v=v) (hv : v ≠ 0) : ρ^d=1 := by
  have hi (n : ℕ) : (T^n) v = ρ^n • v := by
    induction n with
    | zero => simp
    | succ n hn => rw [pow_succ',Module.End.mul_apply,hn,map_smul,h,smul_smul,pow_succ]
  have hh : (ρ^d-1) • v=0 := by rw [sub_smul,one_smul,← hi,hperiod,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hv)

/-- Every displayed nontrivial quotient character has the common factor
N/d with N. This is the index form of the faithful-character filter. -/
theorem character_index_filter {N d k : ℕ} (hd : d ∣ N)
    (hfaithful : Nat.Coprime ((N/d)*k) N) : d=N := by
  have hmul : N/d*d=N := Nat.div_mul_cancel hd
  have hr : N/d ∣ N := ⟨d,hmul.symm⟩
  have hg : N/d ∣ Nat.gcd ((N/d)*k) N := Nat.dvd_gcd (dvd_mul_right _ _) hr
  rw [hfaithful.gcd_eq_one] at hg
  have he : N/d=1 := Nat.eq_one_of_dvd_one hg
  rw [he,one_mul] at hmul
  exact hmul

/-- The entire two-edge augmentation kernel, with its unique nontrivial
character, is explicitly parametrized by one complex number. -/
theorem collision_cycle_coordinates {v : Fin 2 → ℂ} :
    edgeBoundary v=0 ↔ ∃ c : ℂ, v=![c,-c] := by
  constructor
  · intro h
    have hh := (augmentation_kernel v).mp h
    simp only [Fin.sum_univ_two] at hh
    refine ⟨v 0,?_⟩
    ext i; fin_cases i <;> simp <;> linear_combination hh
  · rintro ⟨c,rfl⟩
    apply (augmentation_kernel _).mpr
    simp [Fin.sum_univ_two]

theorem collision_cycle_character (c : ℂ) : swapEdges ![c,-c] = -(![c,-c]) := by
  ext i; fin_cases i <;> simp [swapEdges]

theorem octic_collision_labels : Nat.gcd 8 2=2 ∧ Nat.gcd 8 6=2 ∧
    (8/2:ℕ)*1=4 ∧ (4:ℕ)%2=0 := by norm_num
end ArithCoh.Parshin.OcticPrym
