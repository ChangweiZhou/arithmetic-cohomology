import RequestProject.Parshin.DepthTwoKZero.Completeness
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.DepthTwoKZero

def encodeBounded (a : Fin 6 → Fin 5) : Fin 15625 :=
 ⟨(a 0).val+5*(a 1).val+25*(a 2).val+125*(a 3).val+625*(a 4).val+3125*(a 5).val,by omega⟩

theorem decode_encode (a : Fin 6 → Fin 5) (k : Fin 6) :
 boundedVector (encodeBounded a) k=((a k).val:ℤ)-2 := by
 fin_cases k
 · change ((((encodeBounded a).val/1%5:ℕ):ℤ)-2)=((a 0).val:ℤ)-2
   dsimp only [encodeBounded]
   omega
 · change ((((encodeBounded a).val/5%5:ℕ):ℤ)-2)=((a 1).val:ℤ)-2
   dsimp only [encodeBounded]
   omega
 · change ((((encodeBounded a).val/25%5:ℕ):ℤ)-2)=((a 2).val:ℤ)-2
   dsimp only [encodeBounded]
   omega
 · change ((((encodeBounded a).val/125%5:ℕ):ℤ)-2)=((a 3).val:ℤ)-2
   dsimp only [encodeBounded]
   omega
 · change ((((encodeBounded a).val/625%5:ℕ):ℤ)-2)=((a 4).val:ℤ)-2
   dsimp only [encodeBounded]
   omega
 · change ((((encodeBounded a).val/3125%5:ℕ):ℤ)-2)=((a 5).val:ℤ)-2
   dsimp only [encodeBounded]
   omega

theorem integer_bounded_enumeration (r : Fin 6 → ℤ)
 (hr : ∀ k, -2≤r k ∧ r k≤2) : ∃ c, boundedVector c=r := by
 let a : Fin 6 → Fin 5 := fun k => ⟨(r k+2).toNat,by have h := hr k; omega⟩
 refine ⟨encodeBounded a,?_⟩
 funext k
 rw [decode_encode]
 change (((r k+2).toNat:ℕ):ℤ)-2=r k
 have h := hr k
 omega

theorem small_norm_coordinates (r : Fin 6 → ℤ) (h4 : norm r≤4) :
 ∀ k, -2≤r k ∧ r k≤2 := by
 intro k
 have hh : (r k)^2≤norm r := Finset.single_le_sum (fun j _ => sq_nonneg (r j)) (Finset.mem_univ k)
 constructor <;> nlinarith

/-- Completeness for all integer Gaussian vectors satisfying the necessary
primitive parity condition and degree filter, not only an enumerated sample. -/
theorem all_integer_candidates (r : Fin 6 → ℤ) (h0 : 0<norm r)
 (h4 : norm r≤4) (hp : primitiveParity r) (hd : candidateDegree r) :
 ∃ l u, r=rotate u (lineVector l) := by
 obtain ⟨c,hc⟩ := integer_bounded_enumeration r (small_norm_coordinates r h4)
 refine ⟨(locate c).1,(locate c).2,?_⟩
 have hh := bounded_complete c (hc.symm ▸ h0) (hc.symm ▸ h4) (hc.symm ▸ hp) (hc.symm ▸ hd)
 simpa only [hc] using hh

end ArithCoh.Parshin.DepthTwoKZero
