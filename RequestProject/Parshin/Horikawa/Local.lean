module
public import RequestProject.Parshin.ModuliChart
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Horikawa

/-- Orders in the primitive Klein identity are compared in the stable frame.
The two published inputs remain separate; the exact defect is deduced. -/
theorem local_defect {q j i δ order : ℤ}
    (hKlein : order = 2*q-18*j) (hHorikawa : order = 2*i+2*δ) :
    q = δ+9*j+i := by omega

theorem multiplication_index {source target mult : ℤ}
    (hsource : source = 4*target) {j2 : ℤ}
    (hcomparison : mult = source-j2) : mult = 4*target-j2 := by omega

theorem bicanonical_defect {q δ j1 j2 i : ℤ}
    (hdefect : q = δ+9*j1+i) (hmult : i = 4*j1-j2) :
    q-δ = 13*j1-j2 := by omega

theorem stable_modular_order {order i δ0 δ1 hyp : ℤ}
    (hH : order = 2*i+2*(δ0+δ1)) (hsplit : i = hyp+2*δ1) :
    order = 2*hyp+2*δ0+6*δ1 := by omega

/-- The elementary Smith diagonal calculation: an additive order sends a
product of invariant factors to the sum of their orders. Identification of
those orders with DVR quotient lengths is the standard module input. -/
theorem smith_length {K : Type*} [Field K] {n : ℕ}
    (order : Kˣ →* Multiplicative ℤ) (v : Fin n → Kˣ) (length : Fin n → ℤ)
    (h : ∀ i, Multiplicative.toAdd (order (v i)) = length i) :
    Multiplicative.toAdd (order (∏ i, v i)) = ∑ i, length i := by
  rw [map_prod]
  simp only [toAdd_prod]
  exact Finset.sum_congr rfl (fun i _ => h i)

theorem smith_determinant_length {K : Type*} [Field K] {n : ℕ}
    (order : Kˣ →* Multiplicative ℤ) (M : Matrix (Fin n) (Fin n) K) (hM : M.det ≠ 0)
    (unit : Kˣ) (v : Fin n → Kˣ) (length : Fin n → ℤ)
    (hdet : Units.mk0 M.det hM = unit*(∏ i, v i)) (hunit : order unit = 1)
    (hlength : ∀ i, Multiplicative.toAdd (order (v i)) = length i) :
    Multiplicative.toAdd (order (Units.mk0 M.det hM)) = ∑ i, length i := by
  rw [hdet,map_mul,hunit,one_mul]
  exact smith_length order v length hlength

/-- Fraction-field nonzero elements are the domain of the additive order.
Including zero in a monoid map to a group would force a trivial map. -/
theorem klein_frame_order {K : Type*} [Field K]
    (order : Kˣ →* Multiplicative ℤ) (coeff disc ratio sign : Kˣ)
    (hKlein : coeff*ratio^18 = sign*disc^2) (hsign : order sign = 1) :
    Multiplicative.toAdd (order coeff) =
      2*Multiplicative.toAdd (order disc)-18*Multiplicative.toAdd (order ratio) := by
  have h := congrArg (fun x => Multiplicative.toAdd (order x)) hKlein
  simp only [map_mul,map_pow,hsign,one_mul,toAdd_mul,toAdd_pow,nsmul_eq_mul] at h
  norm_num at h; omega

theorem local_defect_from_frame {K : Type*} [Field K]
    (order : Kˣ →* Multiplicative ℤ) (coeff disc ratio sign : Kˣ) {i δ : ℤ}
    (hKlein : coeff*ratio^18 = sign*disc^2) (hsign : order sign = 1)
    (hIntegral : Multiplicative.toAdd (order coeff) = 2*i+2*δ) :
    Multiplicative.toAdd (order disc) = δ+9*Multiplicative.toAdd (order ratio)+i := by
  exact local_defect (klein_frame_order order coeff disc ratio sign hKlein hsign) hIntegral
end ArithCoh.Parshin.Horikawa
