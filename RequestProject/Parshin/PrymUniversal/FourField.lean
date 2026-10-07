module
public import RequestProject.Parshin.PrymUniversal.FourPolynomial
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymUniversal
open Polynomial
variable {K : Type*} [Field K] {t : ℕ}

theorem apart (a : Fin (t+8) → K) (h : AtMostTwo a)
    (i j : Fin (t+8)) (hij : i≠j) (he : a i=a j)
    (k : Fin (t+8)) (hik : i≠k) (hjk : j≠k) : a i-a k≠0 :=
  sub_ne_zero.mpr (h i j k hij hik hjk he)

theorem tail_eval_ne (a : Fin (t+8) → K) (h : AtMostTwo a)
    (i j : Fin (t+8)) (hij : i≠j) (he : a i=a j)
    (hi : i.val < 6) (hj : j.val < 6) : (tailForm t a).eval (a i)≠0 := by
  simp only [tailForm,eval_prod,eval_sub,eval_X,eval_C]
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  apply apart a h i j hij he
  · intro he; have hv := congrArg Fin.val he; simp at hv; omega
  · intro he; have hv := congrArg Fin.val he; simp at hv; omega

/-- Seven collision charts prove the same four-block coverage in every
genus. No full-rank or desired surjectivity hypothesis is used. -/
theorem four_field_coverage (t : ℕ) (a : Fin (t+8) → K) (h : AtMostTwo a) :
    fourEven t a=degreeLT K (t+5) := by
  have hval (k : ℕ) (hk : k<6) : k % (t+8)=k := Nat.mod_eq_of_lt (by omega)
  have h0 : 0 % (t+8)=0 := hval 0 (by decide)
  have h1 : 1 % (t+8)=1 := hval 1 (by decide)
  have h2 : 2 % (t+8)=2 := hval 2 (by decide)
  have h3 : 3 % (t+8)=3 := hval 3 (by decide)
  have h4 : 4 % (t+8)=4 := hval 4 (by decide)
  have h5 : 5 % (t+8)=5 := hval 5 (by decide)
  obtain ⟨hq1,hq2,hf1,hg1,hf2,hg2⟩ := four_members t a
  have hd := four_degree t a
  apply le_antisymm hd
  have cover (hab : a 0≠a 1) (F G : K[X]) (hF : F∈fourEven t a) (hG : G∈fourEven t a)
      (hdet : F.eval (a 0)*G.eval (a 1)-F.eval (a 1)*G.eval (a 0)≠0) :
      degreeLT K (t+5) ≤ fourEven t a := by
    exact evaluation_cover (a 0) (a 1) (t+2) hab _ hq1 F G hF hG (hd hF) (hd hG) hdet
  have hq : q (a 2) (a 5)∈fourEven t a := by
    simpa using hq2 (multiple_mem _ (t+2) 0 (by omega))
  by_cases h02 : a 0=a 2
  · have h01 : a 0≠a 1 := h 0 2 1 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h02
    have hg10 : (G₁ t a).eval (a 0)≠0 := by
      simp only [G₁,eval_mul,q_eval]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h01)
        (apart a h 0 2 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h02 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5])))
        (tail_eval_ne a h 0 2 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h02 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]))
    by_cases h15 : a 1=a 5
    · have hf11 : (F₁ t a).eval (a 1)≠0 := by
        simp only [F₁,eval_mul,q_eval]
        exact mul_ne_zero (mul_ne_zero (apart a h 1 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h15 0 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]))
          (apart a h 1 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h15 2 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5])))
          (mul_ne_zero (apart a h 1 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h15 3 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]))
            (apart a h 1 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h15 4 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5])))
      apply cover h01 _ _ hf1 hg1
      simpa [F₁,q_eval,h02] using neg_ne_zero.mpr (mul_ne_zero hf11 hg10)
    · have hq11 : (q (a 2) (a 5)).eval (a 1)≠0 := by
        rw [q_eval]
        exact mul_ne_zero (apart a h 2 0 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h02.symm 1 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) |> fun hn =>
          sub_ne_zero.mpr (sub_ne_zero.mp hn).symm) (sub_ne_zero.mpr h15)
      apply cover h01 _ _ hq hg1
      simpa [q_eval,h02] using neg_ne_zero.mpr (mul_ne_zero hq11 hg10)
  · by_cases h05 : a 0=a 5
    · have h01 : a 0≠a 1 := h 0 5 1 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h05
      have hf20 : (F₂ t a).eval (a 0)≠0 := by
        simp only [F₂,eval_mul,q_eval]
        exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h01)
          (apart a h 0 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h05 2 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5])))
          (mul_ne_zero (apart a h 0 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h05 3 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]))
            (apart a h 0 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h05 4 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5])))
      by_cases h12 : a 1=a 2
      · have hg21 : (G₂ t a).eval (a 1)≠0 := by
          simp only [G₂,eval_mul,q_eval]
          exact mul_ne_zero (mul_ne_zero (apart a h 1 2 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h12 0 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]))
            (apart a h 1 2 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h12 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5])))
            (tail_eval_ne a h 1 2 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h12 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]))
        apply cover h01 _ _ hf2 hg2
        simpa [F₂,G₂,eval_mul,q_eval,h12] using mul_ne_zero hf20 hg21
      · have hq11 : (q (a 2) (a 5)).eval (a 1)≠0 := by
          rw [q_eval]
          exact mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr (by rw [←h05]; exact h01.symm))
        apply cover h01 _ _ hq hf2
        simpa [q_eval,h05] using neg_ne_zero.mpr (mul_ne_zero hq11 hf20)
    · by_cases h12 : a 1=a 2
      · have h01 : a 0≠a 1 := (h 1 2 0 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h12).symm
        have hg21 : (G₂ t a).eval (a 1)≠0 := by
          simp only [G₂,eval_mul,q_eval]
          exact mul_ne_zero (mul_ne_zero (apart a h 1 2 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h12 0 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]))
            (apart a h 1 2 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h12 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5])))
            (tail_eval_ne a h 1 2 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h12 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]))
        have hq00 : (q (a 2) (a 5)).eval (a 0)≠0 := by rw [q_eval]; exact mul_ne_zero (sub_ne_zero.mpr h02) (sub_ne_zero.mpr h05)
        apply cover h01 _ _ hq hg2
        simpa [q_eval,h12] using mul_ne_zero hq00 hg21
      · by_cases h15 : a 1=a 5
        · have h01 : a 0≠a 1 := (h 1 5 0 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h15).symm
          have hf11 : (F₁ t a).eval (a 1)≠0 := by
            simp only [F₁,eval_mul,q_eval]
            exact mul_ne_zero (mul_ne_zero (apart a h 1 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h15 0 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]))
              (apart a h 1 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h15 2 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5])))
              (mul_ne_zero (apart a h 1 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h15 3 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]))
                (apart a h 1 5 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) h15 4 (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5]) (by norm_num [Fin.ext_iff,Fin.val_ofNat,h0,h1,h2,h3,h4,h5])))
          have hq00 : (q (a 2) (a 5)).eval (a 0)≠0 := by rw [q_eval]; exact mul_ne_zero (sub_ne_zero.mpr h02) (sub_ne_zero.mpr h05)
          apply cover h01 _ _ hq hf1
          simpa [q_eval,h15] using mul_ne_zero hq00 hf11
        · exact (coprime_cover (a 0) (a 1) (a 2) (a 5) (t+2) (by omega) h02 h05 h12 h15).trans
            (sup_le hq1 hq2)
end ArithCoh.Parshin.PrymUniversal
