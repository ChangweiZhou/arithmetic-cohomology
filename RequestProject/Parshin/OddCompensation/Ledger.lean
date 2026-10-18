module
public import RequestProject.Parshin.OddCompensation.Arithmetic
public import RequestProject.Parshin.OddCompensation.Lattices
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.OddCompensation

def v2 (n : ℕ) : ℕ := n.factorization 2

theorem log_oddNat (n : ℕ) (hn : 0 < n) :
    Real.log (oddNat n : ℝ) = Real.log (n:ℝ)-(v2 n:ℝ)*Real.log 2 := by
  have ho : 0 < oddNat n := Nat.ordCompl_pos 2 (by omega)
  have heq : (n:ℝ) = (2:ℝ)^(v2 n)*(oddNat n:ℝ) := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  have hh := congrArg Real.log heq
  rw [Real.log_mul (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (ne_of_gt ho)),
    Real.log_pow] at hh
  linarith

/-- The finite-prime mass is a genuine factorization sum. -/
theorem Hodd_prime_sum (u : ℕ) : Hodd u =
    (oddNat u).factorization.sum (fun p e => (e:ℝ)*Real.log (p:ℝ)) := by
  exact Real.log_nat_eq_sum_factorization _

theorem Dodd_prime_sum (u v : ℕ) : Dodd u v =
    2*(oddPart (Q u v)).factorization.sum (fun p e => (e:ℝ)*Real.log (p:ℝ)) := by
  unfold Dodd
  rw [Real.log_nat_eq_sum_factorization]

theorem Q_v2_odd (u v : ℕ) (hv : v % 2 = 1) : v2 (Q u v).natAbs = 0 := by
  have hv' : (v:ℤ) % 2 = 1 := by exact_mod_cast hv
  have hnot : ¬ (2:ℤ) ∣ Q u v := by
    rw [Int.dvd_iff_emod_eq_zero]
    simp [Q, Int.sub_emod, Int.mul_emod, pow_succ, hv']
  exact Nat.factorization_eq_zero_of_not_dvd (by simpa only [← Int.natCast_dvd] using hnot)

theorem Q_abs_even (u w : ℕ) (hu : u % 2 = 1) :
    (Q u (2*w)).natAbs = 4*oddPart (Q u (2*w)) := by
  have hf : Q u (2*w) = 4*(((u:ℤ)^2-2*(w:ℤ)^2)*((u:ℤ)^2+2*(w:ℤ)^2)) := by
    unfold Q; push_cast; ring
  rw [even_v_formula u w hu, hf, Int.natAbs_mul, Int.natAbs_mul]
  norm_cast

theorem Q_v2_even (u v : ℕ) (hu : 0 < u) (hc : u.Coprime v) (hv : v % 2 = 0) :
    v2 (Q u v).natAbs = 2 := by
  obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero hv
  have huo := coprime_even_odd u v hc hv
  subst v
  have hq : (Q u (2*w)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Q_ne_zero u (2*w) (by omega) hc)
  have ho : oddPart (Q u (2*w)) ≠ 0 := ne_of_gt (Nat.ordCompl_pos 2 hq)
  have hn : ¬ 2 ∣ oddPart (Q u (2*w)) := Nat.not_dvd_ordCompl (by norm_num) hq
  unfold v2
  rw [Q_abs_even u w huo, Nat.factorization_mul (by norm_num) ho]
  simp only [Finsupp.add_apply]
  rw [Nat.factorization_eq_zero_of_not_dvd hn]
  rw [add_zero, show (4:ℕ) = 2^2 by norm_num]
  exact Nat.factorization_pow_self (by norm_num)

def B2 (u v : ℕ) : ℝ := -Real.log 2-(v2 u:ℝ)*Real.log 2+
    (v2 (Q u v).natAbs:ℝ)*Real.log 2/4

def J (u v : ℕ) : ℝ := Real.log (max 1 ((v:ℝ)/(2*(u:ℝ))))
def Lambda (u v : ℕ) : ℝ := Real.log (((max (2*u) v:ℝ)^4)/(Q u v).natAbs)

theorem J_height (u v : ℕ) (hu : 0 < u) :
    J u v = Real.log (max (2*u) v:ℝ)-Real.log (2*(u:ℝ)) := by
  have hup : 0 < 2*(u:ℝ) := by positivity
  have heq : max 1 ((v:ℝ)/(2*(u:ℝ))) = (max (2*u) v:ℝ)/(2*(u:ℝ)) := by
    push_cast
    rcases le_total (2*(u:ℝ)) (v:ℝ) with hh | hh
    · rw [max_eq_right hh, max_eq_right ((le_div_iff₀ hup).mpr (by simpa using hh))]
    · rw [max_eq_left hh, max_eq_left ((div_le_iff₀ hup).mpr (by simpa using hh)), div_self hup.ne']
  unfold J
  rw [heq, Real.log_div (ne_of_gt (lt_of_lt_of_le hup (by exact_mod_cast le_max_left (2*u) v))) hup.ne']

theorem archimedean_ledger (u v : ℕ) (hu : 0 < u) (hc : u.Coprime v) :
    Lambda u v/4-J u v = Real.log (2*(u:ℝ))-Real.log ((Q u v).natAbs:ℝ)/4 := by
  rw [J_height u v hu]
  have hm : 0 < (max (2*u) v:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2*u) (le_max_left _ _)
  have hq : ((Q u v).natAbs:ℝ) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.mpr (Q_ne_zero u v (by omega) hc)
  unfold Lambda
  rw [Real.log_div (pow_ne_zero _ hm.ne') hq, Real.log_pow]
  norm_num
  ring

theorem exact_ledger (u v : ℕ) (hu : 0 < u) (hc : u.Coprime v) :
    Lambda u v/4-J u v+B2 u v = Hodd u-Dodd u v/8 := by
  rw [archimedean_ledger u v hu hc]
  have hq : 0 < (Q u v).natAbs := Int.natAbs_pos.mpr (Q_ne_zero u v (by omega) hc)
  have hlu := log_oddNat u hu
  have hlq := log_oddNat (Q u v).natAbs hq
  have h2u : Real.log (2*(u:ℝ)) = Real.log 2+Real.log (u:ℝ) :=
    Real.log_mul (by norm_num) (by exact_mod_cast (ne_of_gt hu))
  unfold Hodd Dodd B2 oddPart
  change _ = Real.log (oddNat u:ℝ)-2*Real.log (oddNat (Q u v).natAbs:ℝ)/8
  rw [hlu, hlq, h2u]
  ring

theorem ledger_budget (u v : ℕ) (hu : 0 < u) (hc : u.Coprime v) :
    Lambda u v/4-J u v+B2 u v ≤ Dodd u v/8 := by
  rw [exact_ledger u v hu hc]
  have h := (finite_budget u v hu hc).1
  linarith

theorem B2_odd (u v : ℕ) (hv : v % 2 = 1) :
    B2 u v = -(1+(v2 u:ℝ))*Real.log 2 := by
  unfold B2
  rw [Q_v2_odd u v hv]
  push_cast
  ring

theorem B2_even (u v : ℕ) (hu : 0 < u) (hc : u.Coprime v) (hv : v % 2 = 0) :
    B2 u v = -Real.log 2/2 := by
  have huo := coprime_even_odd u v hc hv
  have hu2 : v2 u = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    rw [Nat.dvd_iff_mod_eq_zero, huo]; norm_num)
  unfold B2
  rw [hu2, Q_v2_even u v hu hc hv]
  push_cast
  ring

theorem B2_upper (u v : ℕ) (hu : 0 < u) (hc : u.Coprime v) :
    B2 u v ≤ -Real.log 2/2 := by
  by_cases hv : v % 2 = 1
  · rw [B2_odd u v hv]
    have hk : (0:ℝ) ≤ v2 u := Nat.cast_nonneg _
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  · rw [B2_even u v hu hc (by have h := Nat.mod_lt v (by norm_num : 0 < 2); omega)]

theorem B2_powers (k : ℕ) : B2 (2^k) 1 = -(1+(k:ℝ))*Real.log 2 := by
  rw [B2_odd _ _ (by norm_num)]
  congr 2
  unfold v2
  norm_num [Nat.factorization_pow]

theorem B2_unbounded_below (C : ℝ) : ∃ k : ℕ, B2 (2^k) 1 < C := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (-C/Real.log 2)
  refine ⟨k, ?_⟩
  rw [B2_powers]
  have hh := (div_lt_iff₀ hl).mp hk
  nlinarith

/-- The full residual identity keeps all uncomputed stable and metric terms explicit. -/
theorem residual_identity (u v : ℕ) (hu : 0 < u) (hc : u.Coprime v)
    (H2 D02 δ L : ℝ) :
    (Hodd u+H2)-2*(Dodd u v+D02)-2*δ-L =
      -(15/8)*Dodd u v+(Lambda u v/4-J u v-2*δ-L)+(B2 u v+H2)-2*D02 := by
  have h := exact_ledger u v hu hc
  linarith

theorem residual_bound (u v : ℕ) (hu : 0 < u) (hc : u.Coprime v)
    (H2 D02 δ L : ℝ) :
    (Hodd u+H2)-2*(Dodd u v+D02)-2*δ-L ≤
      -(7/4)*Dodd u v+(H2-2*D02)-2*δ-L := by
  have h := (finite_budget u v hu hc).2
  linarith

end ArithCoh.Parshin.OddCompensation
