import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.IntrinsicDescent.Inertia

/-- A faithful canonical projective action rules out an automorphism acting
as minus identity on canonical forms. The projective-faithfulness input is
precisely where nonhyperellipticity/canonical embedding is used. -/
theorem no_minus_identity {K V A P : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [Nontrivial V] [Group A] [Group P]
    (linear : A →* V ≃ₗ[K] V) (projective : A →* P)
    (hfaithful : Function.Injective projective)
    (hscalar : ∀ a : A, linear a= LinearEquiv.neg K → projective a=1) :
    ∀ a : A, linear a ≠ LinearEquiv.neg K := by
  intro a ha
  have hid : a=1 := hfaithful (by simpa using hscalar a ha)
  subst a
  have heq : (LinearEquiv.refl K V) = LinearEquiv.neg K := by simpa using ha
  obtain ⟨v,hv⟩ := exists_ne (0:V)
  have hh : v = -v := LinearEquiv.congr_fun heq v
  have hs : (2:K) • v=0 := by simpa [two_smul] using (eq_neg_iff_add_eq_zero.mp hh)
  exact hv ((smul_eq_zero.mp hs).resolve_left (by norm_num))

/-- The twisting-cocycle identity at a ramified quadratic inertia element.
Trivial inertia for a potentially good semistable form would require the
forbidden curve automorphism. Finite-unipotent inertia being trivial and the
HSS comparison realizing this equation are retained geometric inputs. -/
theorem form_cannot_cancel_scalar {R A : Type*} [Group R] [Group A]
    (ρ : A →* R) (minus : R) (hminus : minus*minus=1)
    (hforbidden : ∀ a, ρ a ≠ minus) :
    ∀ a, ρ a*minus ≠ 1 := by
  intro a ha
  apply hforbidden a
  calc
    ρ a = ρ a*(minus*minus) := by rw [hminus,mul_one]
    _ = (ρ a*minus)*minus := by rw [mul_assoc]
    _ = minus := by rw [ha,one_mul]

/-- At a tame inertia generator an arbitrary twisting cocycle cannot turn
an odd power of the ramified scalar into the identity. Semistability plus
potential good reduction supplies hstable after the representation is realized. -/
theorem stable_form_requires_even {R A : Type*} [Group R] [Group A]
    (ρ : A →* R) (minus : R) (hminus : minus*minus=1)
    (hforbidden : ∀ a, ρ a ≠ minus) (a : A) (form : R) (e : ℕ)
    (hform : form=ρ a*minus^e) (hstable : form=1) : Even e := by
  apply (Nat.even_or_odd e).resolve_right
  intro he
  obtain ⟨n,hn⟩ := he
  have hn' : e=2*n+1 := by omega
  have hpow : minus^e=minus := by rw [hn',pow_add,pow_mul,pow_two,hminus]; simp
  apply form_cannot_cancel_scalar ρ minus hminus hforbidden a
  rw [← hpow,← hform,hstable]

/-- Restriction of a tame quadratic sign is detected by the parity of e. -/
theorem odd_restriction (s : ℤˣ) (hs : s= -1) (e : ℕ) (he : Odd e) : s^e= -1 := by
  subst s
  exact he.neg_one_pow

theorem stable_index_even (e : ℕ) (hodd_obstruction : Odd e → False) : Even e := by
  exact (Nat.even_or_odd e).resolve_right hodd_obstruction

/-- Universal replacement for the finite even-index controls in the archive. -/
theorem even_different_mass (e d : ℕ) (hepos : 0<e) (he : Even e)
    (hd : e-1 ≤ d) : (e:ℝ)/2 ≤ d := by
  obtain ⟨n,hn⟩ := he
  have htwo : 2 ≤ e := by omega
  have hnat : e ≤ 2*d := by omega
  have hr : (e:ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast hnat
  linarith
end ArithCoh.Parshin.IntrinsicDescent.Inertia
