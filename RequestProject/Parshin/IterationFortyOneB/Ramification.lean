import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic
set_option autoImplicit false
namespace ArithCoh.Parshin.IterationFortyOneB

/-- An integer smoothing order yields the necessary divisibility, instead of
assuming the final ramification-index bound. -/
theorem smoothing_order_divisibility {e k n : ℕ}
    (horder : (n:ℚ)=(e:ℚ)*(k:ℚ)/6) : 6∣e*k := by
  refine ⟨n,?_⟩
  have he : (e:ℚ)*(k:ℚ)=6*(n:ℚ) := by linarith
  exact_mod_cast he

/-- The least admissible index divides every admissible index. -/
theorem minimum_index_dvd {e k : ℕ} (h : 6∣e*k) : 6/Nat.gcd 6 k∣e := by
  by_cases hk : k=0
  · simp [hk]
  · have h6 : Squarefree (6:ℕ) := by
      change Squarefree ((2:ℕ)*3)
      rw [Nat.squarefree_mul_iff]
      exact ⟨by decide, (by decide : Nat.Prime 2).squarefree,
        (by decide : Nat.Prime 3).squarefree⟩
    have hc := Nat.coprime_div_gcd_of_squarefree h6 hk
    apply hc.dvd_of_dvd_mul_right
    exact (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left 6 k)).trans h

theorem minimum_index_bound {e k : ℕ} (he : 0<e) (h : 6∣e*k) :
    6/Nat.gcd 6 k≤e := Nat.le_of_dvd he (minimum_index_dvd h)

/-- The proposed minimum is actually admissible, including k=0. -/
theorem minimum_index_admissible (k : ℕ) : 6∣(6/Nat.gcd 6 k)*k := by
  refine ⟨k/Nat.gcd 6 k,?_⟩
  calc
    (6/Nat.gcd 6 k)*k=(6/Nat.gcd 6 k)*(Nat.gcd 6 k*(k/Nat.gcd 6 k)) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right 6 k)]
    _=6*(k/Nat.gcd 6 k) := by
      rw [←mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left 6 k)]

theorem unramified_order {k n : ℕ} (horder : (n:ℚ)=(k:ℚ)/6) : 6∣k := by
  have ho : (n:ℚ)=(1:ℚ)*(k:ℚ)/6 := by simpa using horder
  simpa using smoothing_order_divisibility (e:=1) ho

/-- Different exponent divided by ramification index. The local geometric
thickness identification and the number-field different theorem remain inputs. -/
theorem normalized_different_lower {e k : ℕ} (he : 0<e) (h : 6∣e*k)
    {d : ℝ} (hd : (e:ℝ)-1≤d) : 1-(Nat.gcd 6 k:ℝ)/6≤d/(e:ℝ) := by
  have hmin := minimum_index_bound he h
  have hg : 0<Nat.gcd 6 k := Nat.gcd_pos_of_pos_left k (by norm_num)
  have hprod : (6/Nat.gcd 6 k)*Nat.gcd 6 k=6 := Nat.div_mul_cancel (Nat.gcd_dvd_left 6 k)
  have hge : 6≤e*Nat.gcd 6 k := by
    calc
      6=(6/Nat.gcd 6 k)*Nat.gcd 6 k := hprod.symm
      _≤e*Nat.gcd 6 k := Nat.mul_le_mul_right _ hmin
  have hgeR : (6:ℝ)≤(e:ℝ)*(Nat.gcd 6 k:ℝ) := by exact_mod_cast hge
  have heR : (0:ℝ)<(e:ℝ) := by exact_mod_cast he
  apply (le_div_iff₀ heR).2
  nlinarith
end ArithCoh.Parshin.IterationFortyOneB
