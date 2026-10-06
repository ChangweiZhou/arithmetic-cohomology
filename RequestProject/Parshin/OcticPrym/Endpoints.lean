module
public import RequestProject.Parshin.OcticPrym.Closing
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace ArithCoh.Parshin.OcticPrym

def upperSequence (n : ℕ) : Parameter where
  u := (n:ℤ)+2
  v := 1
  v_pos := by norm_num
  u_ne := by omega
  different := by omega
  primitive := by simp

def lowerSequence (n : ℕ) : Parameter where
  u := (n:ℤ)+1
  v := 2*((n:ℤ)+1)+1
  v_pos := by omega
  u_ne := by omega
  different := by omega
  primitive := Int.isCoprime_iff_gcd_eq_one.mp ⟨-2,1,by ring⟩

theorem upper_height (n : ℕ) : H (upperSequence n)=Real.log ((n:ℝ)+2) := by
  simp [H,M,upperSequence,abs_of_pos (show (0:ℝ)<(n:ℝ)+2 by positivity),max_eq_left (show (1:ℝ) ≤ (n:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) n])]

theorem lower_height (n : ℕ) : H (lowerSequence n)=Real.log (2*((n:ℝ)+1)+1) := by
  simp [H,M,lowerSequence,abs_of_pos (show (0:ℝ)<(n:ℝ)+1 by positivity),max_eq_right (show (n:ℝ)+1 ≤ 2*((n:ℝ)+1)+1 by linarith [Nat.cast_nonneg (α := ℝ) n])]

theorem upper_boundary_offset (n : ℕ) :
    |Real.log (|(B (upperSequence n).u (upperSequence n).v:ℝ)|)-2*H (upperSequence n)| ≤ Real.log 2 := by
  have hl := (log_bounds (upperSequence n)).1
  have hb : |(B (upperSequence n).u (upperSequence n).v:ℝ)| ≤ (M (upperSequence n).u (upperSequence n).v)^2 := by
    simp [B,M,upperSequence,abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)+2 by positivity),max_eq_left (show (1:ℝ) ≤ (n:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) n])]
    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    nlinarith
  have hn : 0 < |(B (upperSequence n).u (upperSequence n).v:ℝ)| := abs_pos.mpr (by exact_mod_cast product_nonzero (upperSequence n))
  have hu := Real.log_le_log hn hb
  rw [Real.log_pow] at hu
  apply abs_le.mpr
  exact ⟨by linarith,by dsimp [H] at *; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]⟩

theorem lower_boundary_offset (n : ℕ) :
    |Real.log (|(B (lowerSequence n).u (lowerSequence n).v:ℝ)|)-3*H (lowerSequence n)| ≤ Real.log 9 := by
  let z := lowerSequence n
  have hpoly : (M z.u z.v)^3/9 ≤ |(B z.u z.v:ℝ)| := by
    dsimp [z,lowerSequence,M,B]
    push_cast
    rw [abs_of_pos (by positivity : (0:ℝ)<(n:ℝ)+1),max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    have he : ((n:ℝ)+1)*(2*((n:ℝ)+1)+1)*((n:ℝ)+1-(2*((n:ℝ)+1)+1)) = -(((n:ℝ)+1)*((n:ℝ)+2)*(2*((n:ℝ)+1)+1)) := by ring
    rw [he,abs_neg,abs_of_nonneg (by positivity)]
    have ht : 0 ≤ 9*(((n:ℝ)+1)*((n:ℝ)+2)*(2*((n:ℝ)+1)+1))-(2*((n:ℝ)+1)+1)^3 := by
      ring_nf; positivity
    linarith
  have hm : 0 < M z.u z.v := lt_of_lt_of_le (by exact_mod_cast z.v_pos) (le_max_right _ _)
  have hl := Real.log_le_log (by positivity : 0 < (M z.u z.v)^3/9) hpoly
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at hl
  have hu := (log_bounds z).2
  have h29 : Real.log (2:ℝ) ≤ Real.log 9 := Real.log_le_log (by norm_num) (by norm_num)
  apply abs_le.mpr
  dsimp [H] at *
  exact ⟨by linarith,by linarith⟩

theorem upper_height_atTop : Tendsto (fun n => H (upperSequence n)) atTop atTop := by
  simp_rw [upper_height]
  exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)

theorem lower_height_atTop : Tendsto (fun n => H (lowerSequence n)) atTop atTop := by
  simp_rw [lower_height]
  exact Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop 1
    ((tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)))

theorem sequence_endpoints {hP δ0 : Parameter → ℝ} {CP CD : ℝ}
    (hp : ∀ z, |hP z-H z/4| ≤ CP)
    (hd : ∀ z, |δ0 z-Real.log (|(B z.u z.v:ℝ)|)| ≤ CD) :
    Tendsto (fun n => hP (upperSequence n)/δ0 (upperSequence n)) atTop (𝓝 (1/8:ℝ)) ∧
    Tendsto (fun n => hP (lowerSequence n)/δ0 (lowerSequence n)) atTop (𝓝 (1/12:ℝ)) ∧
    Tendsto (fun n => δ0 (upperSequence n)) atTop atTop ∧
    Tendsto (fun n => δ0 (lowerSequence n)) atTop atTop := by
  have hu (n : ℕ) : |δ0 (upperSequence n)-2*H (upperSequence n)| ≤ CD+Real.log 2 := by
    calc
      _ = |(δ0 (upperSequence n)-Real.log (|(B (upperSequence n).u (upperSequence n).v:ℝ)|))+(Real.log (|(B (upperSequence n).u (upperSequence n).v:ℝ)|)-2*H (upperSequence n))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (hd _) (upper_boundary_offset n)
  have hl (n : ℕ) : |δ0 (lowerSequence n)-3*H (lowerSequence n)| ≤ CD+Real.log 9 := by
    calc
      _ = |(δ0 (lowerSequence n)-Real.log (|(B (lowerSequence n).u (lowerSequence n).v:ℝ)|))+(Real.log (|(B (lowerSequence n).u (lowerSequence n).v:ℝ)|)-3*H (lowerSequence n))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (hd _) (lower_boundary_offset n)
  refine ⟨?_,?_,Transition.denominator_atTop upper_height_atTop (by norm_num) hu,
    Transition.denominator_atTop lower_height_atTop (by norm_num) hl⟩
  · convert Transition.bounded_ratio_limit upper_height_atTop (by norm_num : (2:ℝ) ≠ 0)
      (a := 1/4) (F := fun n => hP (upperSequence n)) (fun n => by simpa [div_eq_mul_inv,mul_comm] using hp (upperSequence n)) hu using 1 <;> norm_num
  · convert Transition.bounded_ratio_limit lower_height_atTop (by norm_num : (3:ℝ) ≠ 0)
      (a := 1/4) (F := fun n => hP (lowerSequence n)) (fun n => by simpa [div_eq_mul_inv,mul_comm] using hp (lowerSequence n)) hl using 1 <;> norm_num

def heightFilter : Filter Parameter := comap H atTop

theorem upper_cofinal : Tendsto upperSequence atTop heightFilter := tendsto_comap_iff.mpr upper_height_atTop

theorem lower_cofinal : Tendsto lowerSequence atTop heightFilter := tendsto_comap_iff.mpr lower_height_atTop

theorem liminf_endpoint {X : Type*} {l : Filter X} {F D : X → ℝ} {c C : ℝ}
    {seq : ℕ → X} (hD : Tendsto D l atTop)
    (hbound : ∀ x, c*D x-C ≤ F x) (hseq : Tendsto seq atTop l)
    (hlimit : Tendsto (fun n => F (seq n)/D (seq n)) atTop (𝓝 c)) :
    Filter.liminf (fun x => F x/D x) l = c := by
  have hC := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall (fun _ => le_refl C)) (Eventually.of_forall (fun _ => le_refl C)) hD
  have hg : Tendsto (fun x => c-C/D x) l (𝓝 c) := by simpa using tendsto_const_nhds.sub hC
  have lower : ∀ b < c, ∀ᶠ x in l, b ≤ F x/D x := by
    intro b hb
    filter_upwards [hD.eventually (eventually_gt_atTop 0),hg.eventually (eventually_gt_nhds hb)] with x hx hgx
    have hh : c-C/D x ≤ F x/D x := by
      apply (le_div_iff₀ hx).mpr
      rw [sub_mul,div_mul_cancel₀ _ hx.ne']
      exact hbound x
    exact hgx.le.trans hh
  have hbounded : l.IsBoundedUnder (· ≥ ·) (fun x => F x/D x) := ⟨c-1,lower (c-1) (by linarith)⟩
  have upper (b : ℝ) (hb : ∀ᶠ x in l, b ≤ F x/D x) : b ≤ c :=
    ge_of_tendsto hlimit (hseq.eventually hb)
  have hcobounded : l.IsCoboundedUnder (· ≥ ·) (fun x => F x/D x) := ⟨c,upper⟩
  exact le_antisymm (liminf_le_of_le hbounded upper)
    ((le_liminf_iff' hcobounded hbounded).mpr lower)

/-- Literal endpoints over all primitive rational parameters ordered by H. -/
theorem family_endpoints {hP δ0 : Parameter → ℝ} {CP CD : ℝ}
    (hp : ∀ z, |hP z-H z/4| ≤ CP)
    (hd : ∀ z, |δ0 z-Real.log (|(B z.u z.v:ℝ)|)| ≤ CD) :
    Filter.liminf (fun z => hP z/δ0 z) heightFilter = (1/12:ℝ) ∧
    Filter.limsup (fun z => hP z/δ0 z) heightFilter = (1/8:ℝ) := by
  have hD : Tendsto δ0 heightFilter atTop := by
    have ht := tendsto_atTop_add_const_right heightFilter (-Real.log 2-CD)
        (tendsto_comap.const_mul_atTop (by norm_num : (0:ℝ)<2))
    apply tendsto_atTop_mono (fun z => ?_) ht
    have hh := (relative_bounds z (hp z) (hd z)).2.2
    linarith
  have hs := sequence_endpoints hp hd
  constructor
  · apply liminf_endpoint (c := 1/12) (C := CP+(CD+Real.log 2)/12) hD
      (fun z => by have h := (relative_bounds z (hp z) (hd z)).1; linarith) lower_cofinal hs.2.1
  · apply Transition.limsup_endpoint (c := 1/8) (C := CP+(CD+Real.log 2)/8) hD
      (fun z => by have h := (relative_bounds z (hp z) (hd z)).2.1; linarith) upper_cofinal hs.1

theorem no_larger_coefficient {F D : ℕ → ℝ} {c k C : ℝ}
    (hD : Tendsto D atTop atTop) (hr : Tendsto (fun n => F n/D n) atTop (𝓝 c))
    (hbound : ∀ n, k*D n-C ≤ F n) : k ≤ c := by
  have hC := tendsto_bdd_div_atTop_nhds_zero (Eventually.of_forall (fun _ => le_refl C))
    (Eventually.of_forall (fun _ => le_refl C)) hD
  have hk : Tendsto (fun n => k-C/D n) atTop (𝓝 k) := by simpa using tendsto_const_nhds.sub hC
  apply le_of_tendsto_of_tendsto hk hr
  filter_upwards [hD.eventually (eventually_gt_atTop 0)] with n hn
  apply (le_div_iff₀ hn).mpr
  rw [sub_mul,div_mul_cancel₀ _ hn.ne']
  exact hbound n

theorem sharp_coefficients {hP δ0 : Parameter → ℝ} {CP CD k C : ℝ}
    (hp : ∀ z, |hP z-H z/4| ≤ CP)
    (hd : ∀ z, |δ0 z-Real.log (|(B z.u z.v:ℝ)|)| ≤ CD) :
    ((∀ z, hP z ≤ k*δ0 z+C) → 1/8 ≤ k) ∧
    ((∀ z, k*δ0 z-C ≤ hP z) → k ≤ 1/12) := by
  have hs := sequence_endpoints hp hd
  constructor
  · intro h
    exact Transition.no_smaller_coefficient hs.2.2.1 hs.1 (fun n => h (upperSequence n))
  · intro h
    exact no_larger_coefficient hs.2.2.2 hs.2.1 (fun n => h (lowerSequence n))
end ArithCoh.Parshin.OcticPrym
