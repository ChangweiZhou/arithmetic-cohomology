import RequestProject.Parshin.IterationThirtyNine.BranchAlgebra
import RequestProject.Parshin.IterationThirtyEight.OddUnits
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyNine
open ArithCoh.Parshin.IterationThirtySeven ArithCoh.Parshin.IterationThirtyEight
variable {K : Type*} [Field K] [CharZero K]

theorem odd_shift_1728 {j : ℤ} (hj : Odd j) : Odd (j-1728) := by
  obtain ⟨k,hk⟩:=hj;exact ⟨k-864,by omega⟩

theorem cubic_discriminant_value (v : AddValuation K (WithTop ℚ))
    (h2 : v 2=1) {j : ℤ} (hj : Odd j) : v (cubicDiscriminant (j:K))=8 := by
  have h3 : v (3:K)=0 := by simpa using odd_int_value_zero v h2 (by decide : Odd (3:ℤ))
  have hu : v ((j:K)-1728)=0 := by simpa using odd_int_value_zero v h2 (odd_shift_1728 hj)
  have hj0 := odd_int_value_zero v h2 hj
  rw [cubic_discriminant,show (2:K)^8=256 by norm_num]
  simpa only [v.map_mul,v.map_pow,Int.cast_sub,Int.cast_ofNat,h3,hu,hj0,
    normalized_256 v h2,nsmul_zero,add_zero] using (rfl : (8:WithTop ℚ)=8)

theorem quadratic_discriminant_value (v : AddValuation K (WithTop ℚ))
    (h2 : v 2=1) {j : ℤ} (hj : Odd j) {r : K} {a : ℚ}
    (hr : cubic (j:K) r=0) (hra : v r=(a:WithTop ℚ)) (ha : 0<a) :
    v (rootDerivative (j:K) r)=0 ∧ v (quadraticDiscriminant (j:K) r)=8 := by
  have hA : v (coefficientA (j:K))=0 := by
    have hodd : Odd (coefficientA j) := by
      exact ((by decide : Odd (-3:ℤ)).mul hj).mul (odd_shift_1728 hj)
    have he := odd_int_value_zero v h2 hodd
    simpa [coefficientA] using he
  have h3 : v (3:K)=0 := by simpa using odd_int_value_zero v h2 (by decide : Odd (3:ℤ))
  have hD : v (rootDerivative (j:K) r)=0 := by
    unfold rootDerivative
    rw [v.map_add_eq_of_lt_right (by
      rw [hA,v.map_mul,h3,zero_add,v.map_pow,hra,←WithTop.coe_nsmul]
      exact_mod_cast (by simpa only [nsmul_eq_mul] using (show (0:ℚ)<2*a by linarith))),hA]
  refine ⟨hD,?_⟩
  have he := congrArg (fun x=>v x) (quadratic_discriminant_identity hr)
  simpa only [v.map_mul,v.map_pow,hD,nsmul_zero,add_zero,
    cubic_discriminant_value v h2 hj] using he

theorem split_root_distances (v : AddValuation K (WithTop ℚ))
    (h2 : v 2=1) {j : ℤ} (hj : Odd j) {r r₁ r₂ : K} {a : ℚ}
    (hr : cubic (j:K) r=0) (hra : v r=(a:WithTop ℚ)) (ha : 0<a)
    (hs : r₁+r₂=-r) (hp : r₁*r₂=coefficientA (j:K)+r^2) :
    v (r-r₁)=0 ∧ v (r-r₂)=0 ∧ v (r₁-r₂)=4 := by
  have hd := quadratic_discriminant_value v h2 hj hr hra ha
  have hA : v (coefficientA (j:K))=0 := by
    have he := odd_int_value_zero v h2
      (((by decide : Odd (-3:ℤ)).mul hj).mul (odd_shift_1728 hj))
    simpa [coefficientA] using he
  have hconst : v (coefficientA (j:K)+r^2)=0 := by
    rw [v.map_add_eq_of_lt_left (by
      rw [hA,v.map_pow,hra,←WithTop.coe_nsmul]
      exact_mod_cast (by simpa only [nsmul_eq_mul] using (show (0:ℚ)<2*a by linarith))),hA]
  have hprod0 : r₁*r₂≠0 := by
    intro he
    have hv : v (r₁*r₂)=0 := by rw [hp,hconst]
    rw [he,v.map_zero] at hv
    exact WithTop.top_ne_coe hv
  obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp
    ((v.ne_top_iff).mpr (mul_ne_zero_iff.mp hprod0).1)
  obtain ⟨c,hc⟩ := WithTop.ne_top_iff_exists.mp
    ((v.ne_top_iff).mpr (mul_ne_zero_iff.mp hprod0).2)
  have hbc : b+c=0 := by
    have hv := congrArg (fun x=>v x) hp
    dsimp only at hv
    rw [v.map_mul,←hb,←hc,hconst,←WithTop.coe_add] at hv
    exact_mod_cast hv
  have hb0 : b=0 := by
    rcases lt_trichotomy b c with h | h | h
    · have hv := v.map_add_eq_of_lt_left (show v r₁<v r₂ by rw [←hb,←hc];exact_mod_cast h)
      rw [hs,v.map_neg,hra,←hb] at hv
      have he : a=b := by exact_mod_cast hv
      linarith
    · linarith
    · have hv := v.map_add_eq_of_lt_right (show v r₂<v r₁ by rw [←hb,←hc];exact_mod_cast h)
      rw [hs,v.map_neg,hra,←hc] at hv
      have he : a=c := by exact_mod_cast hv
      linarith
  have hc0 : c=0 := by linarith
  have hv₁ : v r₁=0 := by rw [←hb,hb0];rfl
  have hv₂ : v r₂=0 := by rw [←hc,hc0];rfl
  have hdiff := (branch_differences hs hp).1
  have hne : r₁-r₂≠0 := by
    intro he
    have hv := congrArg (fun x=>v x) hdiff
    dsimp only at hv
    rw [he,zero_pow (by decide),v.map_zero,hd.2] at hv
    exact WithTop.top_ne_coe hv
  obtain ⟨d,hdd⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hne)
  have hd4 : d=4 := by
    have hv := congrArg (fun x=>v x) hdiff
    dsimp only at hv
    rw [v.map_pow,←hdd,←WithTop.coe_nsmul,hd.2,←WithTop.coe_ofNat] at hv
    have he : 2*d=8 := by exact_mod_cast hv
    linarith
  refine ⟨?_,?_,?_⟩
  · rw [v.map_sub_eq_of_lt_right (by rw [hv₁,hra];exact_mod_cast ha),hv₁]
  · rw [v.map_sub_eq_of_lt_right (by rw [hv₂,hra];exact_mod_cast ha),hv₂]
  · rw [←hdd,hd4];rfl
/-- The cross-ratio of the actual split cubic roots has depth four; no
cross-ratio valuation is supplied as a hypothesis. -/
theorem split_cross_ratio_value (v : AddValuation K (WithTop ℚ))
    (h2 : v 2=1) {j : ℤ} (hj : Odd j) {r r₁ r₂ : K} {a : ℚ}
    (hr : cubic (j:K) r=0) (hra : v r=(a:WithTop ℚ)) (ha : 0<a)
    (hs : r₁+r₂=-r) (hp : r₁*r₂=coefficientA (j:K)+r^2) :
    v ((r₂-r₁)/(r-r₁))=4 := by
  have hd := split_root_distances v h2 hj hr hra ha hs hp
  have hdiff : v (r₂-r₁)=4 := by
    rw [show r₂-r₁=-(r₁-r₂) by ring,v.map_neg,hd.2.2]
  rw [v.map_div,hdiff,hd.1,sub_zero]
end ArithCoh.Parshin.IterationThirtyNine
