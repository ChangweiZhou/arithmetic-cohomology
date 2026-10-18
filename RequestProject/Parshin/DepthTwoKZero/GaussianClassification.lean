import RequestProject.Parshin.DepthTwoKZero.IntegerEnumeration
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.DepthTwoKZero

def binaryEnlargement (v : Fin 6 → ZMod 2) : ℕ :=
 (Finset.univ.filter (fun t : Fin 4 =>
 (((t.val%2:ℕ):ZMod 2) • v+((t.val/2:ℕ):ZMod 2) • binaryI v)∈glue)).card

theorem binary_enlargement_bound : ∀ v : Fin 6 → ZMod 2,
 ¬ (v 0=v 1 ∧ v 2=v 3 ∧ v 4=v 5) → binaryEnlargement v≤2 := by decide +kernel

theorem enlargement_binary (r : Fin 6 → ℤ) : enlargementOf r=binaryEnlargement (parityVector r) := by
 unfold enlargementOf binaryEnlargement
 congr 1
 apply Finset.filter_congr
 intro t _
 have he : parityVector (((t.val%2:ℕ):ℤ) • r+((t.val/2:ℕ):ℤ) • gaussianI r)=
  ((t.val%2:ℕ):ZMod 2) • parityVector r+((t.val/2:ℕ):ZMod 2) • binaryI (parityVector r) := by
  fin_cases t <;> funext k <;> fin_cases k <;>
   simp [parityVector,gaussianI,binaryI,zsmul_eq_mul] <;> ring
 rw [he]

theorem enlargement_bound_all (r : Fin 6 → ℤ) (hp : primitiveParity r) : enlargementOf r≤2 := by
 rw [enlargement_binary]
 apply binary_enlargement_bound
 intro h
 apply hp
 exact ⟨(ZMod.intCast_eq_intCast_iff' _ _ 2).mp h.1,
 (ZMod.intCast_eq_intCast_iff' _ _ 2).mp h.2.1,
 (ZMod.intCast_eq_intCast_iff' _ _ 2).mp h.2.2⟩

theorem line_enlargement : ∀ l, enlargementOf (lineVector l)=enlargement l := by decide +kernel

theorem unit_rotations_nonprincipal : ∀ l u,
 2*norm (rotate u (lineVector l))≠enlargementOf (rotate u (lineVector l)) := by decide +kernel

theorem unit_representatives_unique : ∀ l m u,
 lineVector l=rotate u (lineVector m) → l=m := by decide +kernel

theorem principal_degree_options (d m : ℕ) (hd : 0<d)
 (hp : 4*d=m) (hm : m∣16) : d=1 ∨ d=2 ∨ d=4 := by
 have hdiv : d∣4 := by
  obtain ⟨q,hq⟩ := hm
  refine ⟨q,?_⟩
  rw [← hp] at hq
  nlinarith
 have hle : d≤4 := Nat.le_of_dvd (by norm_num) hdiv
 interval_cases d <;> norm_num at *

/-- Every principal-image candidate is forced into the finite list. Divisibility
of the intersection order by sixteen is essential; a mere upper bound would
not exclude source degree three. -/
theorem principal_reduces_to_sixty_three (r : Fin 6 → ℤ)
 (h0 : 0<norm r) (hprim : primitiveParity r) (d m : ℕ)
 (hnorm : 2*norm r=(enlargementOf r:ℤ)*(d:ℤ))
 (hpull : 4*d=m) (hdiv : m∣16) : ∃ l u, r=rotate u (lineVector l) := by
 have hd : 0<d := by
  by_contra h
  have he : d=0 := by omega
  simp only [he,Nat.cast_zero,mul_zero] at hnorm
  omega
 have hoptions := principal_degree_options d m hd hpull hdiv
 have hdeg : (d:ℤ)≤4 := by rcases hoptions with h|h|h <;> simp [h]
 have he : (enlargementOf r:ℤ)≤2 := by exact_mod_cast enlargement_bound_all r hprim
 have hprod := mul_le_mul_of_nonneg_right he (by positivity : (0:ℤ)≤d)
 have h4 : norm r≤4 := by nlinarith
 have hc : candidateDegree r := by
  rcases hoptions with h|h|h
  · left; simpa [h] using hnorm
  · right; left; simpa [h,mul_comm] using hnorm
  · right; right; simpa [h,mul_comm] using hnorm
 exact all_integer_candidates r h0 h4 hprim hc

theorem source_no_principal (r : Fin 6 → ℤ) (h0 : 0<norm r) (hp : primitiveParity r) :
 2*norm r≠enlargementOf r := by
 intro hd
 have hh := enlargement_bound_all r hp
 have h4 : norm r≤4 := by omega
 have hc : candidateDegree r := Or.inl hd
 obtain ⟨l,u,he⟩ := all_integer_candidates r h0 h4 hp hc
 rw [he] at hd
 exact unit_rotations_nonprincipal l u hd

end ArithCoh.Parshin.DepthTwoKZero
