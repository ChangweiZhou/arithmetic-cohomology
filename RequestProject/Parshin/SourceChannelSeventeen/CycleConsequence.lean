import Mathlib.Tactic
/-! Algebraic implication of the actual geometric covariance and specialization
interfaces. No cycle, specialization map or Prym functoriality is fabricated. -/
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.SourceChannelSeventeen.Cycle
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Opposite symmetry characters eliminate the second rational section
coefficient. The geometric span and covariance are separate explicit inputs. -/
theorem eliminate_second_direction (I τ : V →ₗ[ℚ] V) (hI : Function.Injective I)
    (R1 R2 Q : V) (hR2 : R2 ≠ 0) (a b : ℚ) (hspan : Q=a • R1+b • R2)
    (h1 : τ R1= -I R1) (h2 : τ R2=I R2) (hQ : τ Q= -I Q) :
    b=0 ∧ Q=a • R1 := by
  have hcov : a • (-I R1)+b • I R2= -(a • I R1+b • I R2) := by
    simpa only [hspan,map_add,map_smul,h1,h2] using hQ
  have hz : (2*b) • I R2=0 := by
    have hh : (a • (-I R1)+b • I R2)+(a • I R1+b • I R2)=0 :=
      eq_neg_iff_add_eq_zero.mp hcov
    calc
      (2*b) • I R2=(a • (-I R1)+b • I R2)+(a • I R1+b • I R2) := by module
      _=0 := hh
  have hIR : I R2 ≠ 0 := by intro h; apply hR2; exact hI (by simpa using h)
  have hb : b=0 := by
    rcases smul_eq_zero.mp hz with hs | hs
    · exact (mul_eq_zero.mp hs).resolve_left (by norm_num)
    · exact False.elim (hIR hs)
  exact ⟨hb,by simpa [hb] using hspan⟩

/-- A two-primary source torsion condition plus an odd shadow yields generic
nonvanishing. Here A is an integral group and toQ is its rationalization map;
its two-primary-kernel property must come from the actual torsion/descent proof. -/
theorem nonzero_from_odd_shadow {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (toQ : A →+ V) (reduce : A →+ B) (P : A)
    (kernel_two_primary : toQ P=0 → ∃ n : ℕ, (2^n) • P=0)
    (shadow_survives : ∀ n : ℕ, (2^n) • reduce P ≠ 0) : toQ P ≠ 0 := by
  intro h
  obtain ⟨n,hn⟩ := kernel_two_primary h
  apply shadow_survives n
  simpa only [map_nsmul,map_zero] using congrArg reduce hn

theorem source_channel_nonzero (I τ : V →ₗ[ℚ] V) (hI : Function.Injective I)
    (R1 R2 Q : V) (hR2 : R2 ≠ 0) (hQne : Q ≠ 0)
    (hspan : ∃ a b : ℚ, Q=a • R1+b • R2)
    (h1 : τ R1= -I R1) (h2 : τ R2=I R2) (hQ : τ Q= -I Q) :
    ∃ c : ℚ, c ≠ 0 ∧ Q=c • R1 := by
  obtain ⟨a,b,hab⟩ := hspan
  obtain ⟨_,ha⟩ := eliminate_second_direction I τ hI R1 R2 Q hR2 a b hab h1 h2 hQ
  refine ⟨a,?_,ha⟩
  intro hz
  apply hQne
  simpa [hz] using ha

/-- The nonzero coefficient follows by composing the odd-shadow and symmetry
arguments, without placing generic nonvanishing in the hypotheses. -/
theorem source_channel_from_shadow {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (toQ : A →+ V) (reduce : A →+ B) (P : A)
    (kernel_two_primary : toQ P=0 → ∃ n : ℕ, (2^n) • P=0)
    (shadow_survives : ∀ n : ℕ, (2^n) • reduce P ≠ 0)
    (I τ : V →ₗ[ℚ] V) (hI : Function.Injective I) (R1 R2 : V) (hR2 : R2≠0)
    (hspan : ∃ a b : ℚ, toQ P=a • R1+b • R2)
    (h1 : τ R1= -I R1) (h2 : τ R2=I R2) (hQ : τ (toQ P)= -I (toQ P)) :
    ∃ c : ℚ, c ≠ 0 ∧ toQ P=c • R1 := by
  exact source_channel_nonzero I τ hI R1 R2 (toQ P) hR2
    (nonzero_from_odd_shadow toQ reduce P kernel_two_primary shadow_survives) hspan h1 h2 hQ

theorem normalization_cancels : (1/64 : ℚ)*16*4=1 := by norm_num

theorem height_transfer (c hz hk errorA errorB : ℝ)
    (hsource : hz=(2/3)*hk+errorA) :
    c^2*hz+errorB=(2*c^2/3)*hk+(c^2*errorA+errorB) := by rw [hsource]; ring

theorem unknown_coefficient_cannot_be_zero (c : ℚ) (hc : c ≠ 0) : 0 < c^2 :=
  sq_pos_of_ne_zero hc
end ArithCoh.Parshin.SourceChannelSeventeen.Cycle
