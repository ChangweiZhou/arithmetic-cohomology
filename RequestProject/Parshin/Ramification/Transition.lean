module
public import RequestProject.Parshin.Ramification.Invariants
public import Mathlib.Algebra.Field.ZMod

/-! # A smooth hyperelliptic crossing and its frame correction
The resultant/discriminant multiplicity rule, adjunction, residue change of
variables, and geometric smoothness criteria are standard inputs. Polynomial
specialization, unit tests, elimination, frame determinant and residual order
are proved explicitly. Plane-discriminant order is never identified with a
stable-node contribution.
-/
set_option autoImplicit false
@[expose] public section
noncomputable section
instance : Fact (Nat.Prime 13) := ⟨by decide⟩
namespace ArithCoh.Parshin.Ramification
section Ring
variable {R : Type*} [CommRing R]
def conic (x y z : R) := x^2+y^2+z^2
def quartic (x y z : R) := x^4+2*y^4+3*z^4
def cianiMatrix (A B C d e f : R) : Matrix (Fin 3) (Fin 3) R := !![A,d,e;d,B,f;e,f,C]
def cianiProduct (A B C d e f : R) :=
  2^40*A*B*C*(A*B-d^2)^2*(A*C-e^2)^2*(B*C-f^2)^2*(cianiMatrix A B C d e f).det^4
def transitionUnit (t : R) :=
  (1-t^2)*(1-2*t^2)*(1-3*t^2)*(3-2*t^2)^2*(4-3*t^2)^2*(5-6*t^2)^2*(11-6*t^2)^4

theorem transition_minors (t : R) :
    (1-t^2)*(1-2*t^2)-1 = -t^2*(3-2*t^2) ∧
    (1-t^2)*(1-3*t^2)-1 = -t^2*(4-3*t^2) ∧
    (1-2*t^2)*(1-3*t^2)-1 = -t^2*(5-6*t^2) ∧
    (cianiMatrix (1-t^2) (1-2*t^2) (1-3*t^2) 1 1 1).det = t^4*(11-6*t^2) := by
  simp only [cianiMatrix,Matrix.det_fin_three]
  refine ⟨by ring,by ring,by ring,by simp; ring⟩

theorem transition_discriminant_polynomial (t : R) :
    cianiProduct (1-t^2) (1-2*t^2) (1-3*t^2) 1 1 1 = 2^40*t^28*transitionUnit t := by
  unfold cianiProduct
  have h := transition_minors t
  simp only [one_pow, h.1,h.2.1,h.2.2.1,h.2.2.2]
  unfold transitionUnit
  ring

theorem complete_intersection_elimination (t x y z w : R)
    (hQ : conic x y z = t*w) (hG : w^2 = quartic x y z) :
    conic x y z^2-t^2*quartic x y z = 0 := by rw [hQ,← hG]; ring

theorem monic_elimination (t y z w : R) :
    w^2-((t*w-y^2-z^2)^2+2*y^4+3*z^4) =
      (1-t^2)*w^2+2*t*(y^2+z^2)*w-(3*y^4+2*y^2*z^2+4*z^4) := by ring

theorem transition_frame_det (t : R) :
    (Matrix.diagonal (fun _ : Fin 3 => t)).det = t^3 := by simp

theorem residue_elimination_factor {K : Type*} [Field K] {t Q G : K} (ht : t ≠ 0) :
    (-t)*(Q^2/t^2-G) = -(Q^2-t^2*G)/t := by field_simp

end Ring

/-- The algebraic part of transversality, over any field with the seven
relevant integer coefficients invertible. It applies in characteristic zero
and in characteristic 13, including extension fields. -/
theorem conic_quartic_gradients_independent {K : Type*} [Field K]
    (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (h5 : (5:K) ≠ 0) (h11 : (11:K) ≠ 0)
    (x y z μ : K) (hpoint : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hQ : x^2+y^2+z^2 = 0)
    (hxg : x*(2*x^2-μ) = 0) (hyg : y*(4*y^2-μ) = 0) (hzg : z*(6*z^2-μ) = 0) : False := by
  have h4 : (4:K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1 <;> ring
  have h6 : (6:K) ≠ 0 := by convert mul_ne_zero h2 h3 using 1 <;> ring
  have h8 : (8:K) ≠ 0 := by convert mul_ne_zero h2 h4 using 1 <;> ring
  have h9 : (9:K) ≠ 0 := by convert mul_ne_zero h3 h3 using 1 <;> ring
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> by_cases hz : z=0
  · exact hpoint.elim (fun h => h hx) (fun h => h.elim (fun h => h hy) (fun h => h hz))
  · have hze := (mul_eq_zero.mp hzg).resolve_left hz
    simp only [hx,hy,zero_pow,zero_add,add_zero] at hQ
    have hμ : (2:K)*μ = 0 := by linear_combination 12*hQ-2*hze
    have hμ0 := (mul_eq_zero.mp hμ).resolve_left h2
    simp_all [mul_eq_zero,pow_eq_zero_iff]
  · have hye := (mul_eq_zero.mp hyg).resolve_left hy
    simp only [hx,hz,zero_pow,zero_add,add_zero] at hQ
    have hμ : (3:K)*μ = 0 := by linear_combination 12*hQ-3*hye
    have hμ0 := (mul_eq_zero.mp hμ).resolve_left h3
    simp_all [mul_eq_zero,pow_eq_zero_iff]
  · have hye := (mul_eq_zero.mp hyg).resolve_left hy
    have hze := (mul_eq_zero.mp hzg).resolve_left hz
    simp only [hx,zero_pow,zero_add,add_zero] at hQ
    have hμ : (5:K)*μ = 0 := by linear_combination 12*hQ-3*hye-2*hze
    have hμ0 := (mul_eq_zero.mp hμ).resolve_left h5
    simp_all [mul_eq_zero,pow_eq_zero_iff]
  · have hxe := (mul_eq_zero.mp hxg).resolve_left hx
    simp only [hy,hz,zero_pow,zero_add,add_zero] at hQ
    have hμ : (6:K)*μ = 0 := by linear_combination 12*hQ-6*hxe
    have hμ0 := (mul_eq_zero.mp hμ).resolve_left h6
    simp_all [mul_eq_zero,pow_eq_zero_iff]
  · have hxe := (mul_eq_zero.mp hxg).resolve_left hx
    have hze := (mul_eq_zero.mp hzg).resolve_left hz
    simp only [hy,zero_pow,zero_add,add_zero] at hQ
    have hμ : (8:K)*μ = 0 := by linear_combination 12*hQ-6*hxe-2*hze
    have hμ0 := (mul_eq_zero.mp hμ).resolve_left h8
    simp_all [mul_eq_zero,pow_eq_zero_iff]
  · have hxe := (mul_eq_zero.mp hxg).resolve_left hx
    have hye := (mul_eq_zero.mp hyg).resolve_left hy
    simp only [hz,zero_pow,zero_add,add_zero] at hQ
    have hμ : (9:K)*μ = 0 := by linear_combination 12*hQ-6*hxe-3*hye
    have hμ0 := (mul_eq_zero.mp hμ).resolve_left h9
    simp_all [mul_eq_zero,pow_eq_zero_iff]
  · have hxe := (mul_eq_zero.mp hxg).resolve_left hx
    have hye := (mul_eq_zero.mp hyg).resolve_left hy
    have hze := (mul_eq_zero.mp hzg).resolve_left hz
    have hμ : (11:K)*μ = 0 := by linear_combination 12*hQ-6*hxe-3*hye-2*hze
    have hμ0 := (mul_eq_zero.mp hμ).resolve_left h11
    simp_all [mul_eq_zero,pow_eq_zero_iff]

theorem conic_quartic_transverse_char0 {K : Type*} [Field K] [CharZero K]
    (x y z μ : K) (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hq : x^2+y^2+z^2=0)
    (hx : x*(2*x^2-μ)=0) (hy : y*(4*y^2-μ)=0) (hz : z*(6*z^2-μ)=0) : False := by
  exact conic_quartic_gradients_independent (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) x y z μ hp hq hx hy hz

theorem conic_quartic_transverse_char13 {K : Type*} [Field K] [CharP K 13]
    (x y z μ : K) (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) (hq : x^2+y^2+z^2=0)
    (hx : x*(2*x^2-μ)=0) (hy : y*(4*y^2-μ)=0) (hz : z*(6*z^2-μ)=0) : False := by
  apply conic_quartic_gradients_independent ?_ ?_ ?_ ?_ x y z μ hp hq hx hy hz
  · change ((2:ℕ):K) ≠ 0
    intro he
    have hn := (CharP.cast_eq_zero_iff K 13 2).mp he
    norm_num at hn
  · change ((3:ℕ):K) ≠ 0
    intro he
    have hn := (CharP.cast_eq_zero_iff K 13 3).mp he
    norm_num at hn
  · change ((5:ℕ):K) ≠ 0
    intro he
    have hn := (CharP.cast_eq_zero_iff K 13 5).mp he
    norm_num at hn
  · change ((11:ℕ):K) ≠ 0
    intro he
    have hn := (CharP.cast_eq_zero_iff K 13 11).mp he
    norm_num at hn

/-- All seven nonempty partial reciprocal sums are nonzero in char13.
These are the obstructions in the gradient transversality argument. -/
theorem reciprocal_sums_mod13 :
    (1:ZMod 13) ≠ 0 ∧ ((1:ZMod 13)/2:ZMod 13) ≠ 0 ∧ ((1:ZMod 13)/3:ZMod 13) ≠ 0 ∧
    (1+(1:ZMod 13)/2:ZMod 13) ≠ 0 ∧ (1+(1:ZMod 13)/3:ZMod 13) ≠ 0 ∧
    ((1:ZMod 13)/2+1/3:ZMod 13) ≠ 0 ∧ (1+(1:ZMod 13)/2+1/3:ZMod 13) ≠ 0 := by decide

theorem reciprocal_sums_char0 :
    (1:ℚ) ≠ 0 ∧ (1/2:ℚ) ≠ 0 ∧ (1/3:ℚ) ≠ 0 ∧
    (1+1/2:ℚ) ≠ 0 ∧ (1+1/3:ℚ) ≠ 0 ∧
    (1/2+1/3:ℚ) ≠ 0 ∧ (1+1/2+1/3:ℚ) ≠ 0 := by norm_num

theorem transition_unit_mod13 : transitionUnit (0:ZMod 13) ≠ 0 := by decide

/-- Valuation rules for the displayed product, plus reduction of U to a
nonzero residue, give order28N. These are valuation inputs, not an assertion
that the curve has 28N stable nodes. -/
theorem transition_discriminant_order {N vtwo vt vU vDisc : ℤ}
    (hproduct : vDisc = 40*vtwo+28*vt+vU) (h2 : vtwo = 0) (ht : vt = N) (hU : vU = 0) :
    vDisc = 28*N := by omega

theorem adjusted_hyperelliptic_order (N : ℤ) : 28*N-9*(3*N) = N := by ring

/-- Standard smooth-model and residue-frame inputs kept separate from the
plane order. Their combination proves that the adjusted invariant order can
be positive when the stable discriminant is zero. -/
theorem smooth_crossing_accounting {N planeOrder frameOrder stableOrder : ℤ}
    (hN : 0 < N) (hplane : planeOrder = 28*N) (hframe : frameOrder = 3*N)
    (hsmooth : stableOrder = 0) :
    planeOrder-9*frameOrder = N ∧ stableOrder = 0 ∧ stableOrder < planeOrder-9*frameOrder := by
  rw [hplane,hframe,hsmooth,adjusted_hyperelliptic_order]
  exact ⟨rfl,rfl,hN⟩
end ArithCoh.Parshin.Ramification
