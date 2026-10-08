import RequestProject.Parshin.FermatQuarticSlice.Jacobian
import Mathlib.Algebra.MvPolynomial.PDeriv

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.FermatQuarticSlice
open MvPolynomial

def fermat : Poly := X 0^4+X 1^4+X 2^4
def family (a : Fin 6 → ℚ) : Poly := fermat+slice a

/-- Actual polynomial derivatives, with the characteristic-zero factor 4. -/
theorem fermat_partial (j : Fin 3) : pderiv j fermat=4*X j^3 := by
  fin_cases j <;> simp [fermat]

theorem fermat_partial_monomial (j : Fin 3) :
    pderiv j fermat=4*monomial (Finsupp.single j 3) 1 := by
  rw [fermat_partial, X_pow_eq_monomial]

/-- The monomial ideal used in the quotient computation is identified
with the actual partial-derivative ideal of the Fermat equation. -/
theorem jacobian_eq_derivative_ideal :
    jacobian=Ideal.span (Set.range fun j : Fin 3 => pderiv j fermat) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro p ⟨d,⟨j,rfl⟩,rfl⟩
    have h : pderiv j fermat∈Ideal.span (Set.range fun j : Fin 3 => pderiv j fermat) :=
      Ideal.subset_span ⟨j,rfl⟩
    have hm := Ideal.mul_mem_left _ (C (1/4:ℚ)) h
    rw [fermat_partial_monomial] at hm
    have hscale : (C (1/4:ℚ):Poly)*C (4:ℚ)=C (1:ℚ) := by
      rw [← map_mul]
      congr 1
      norm_num
    norm_num only [map_ofNat, map_one] at hscale
    rw [← mul_assoc, hscale, one_mul] at hm
    exact hm
  · apply Ideal.span_le.mpr
    rintro p ⟨j,rfl⟩
    change pderiv j fermat∈jacobian
    rw [fermat_partial_monomial]
    apply Ideal.mul_mem_left
    apply Ideal.subset_span
    exact ⟨Finsupp.single j 3, ⟨j,rfl⟩,rfl⟩

theorem family_homogeneous (a : Fin 6 → ℚ) : family a∈Quartic := by
  apply Submodule.add_mem
  · unfold fermat
    repeat' apply Submodule.add_mem
    all_goals exact isHomogeneous_X_pow (R := ℚ) _ 4
  · exact slice_homogeneous a

theorem basepoint : family 0=fermat := by
  simp [family, slice]

/-- The six parameters are faithful polynomial coordinates. This is not
a claim of uniqueness modulo projective coordinate changes. -/
theorem family_injective : Function.Injective family := by
  intro a b hab
  have hs : slice a=slice b := add_left_cancel hab
  have hp : (⟨slice a,slice_homogeneous a⟩:Quartic)=⟨slice b,slice_homogeneous b⟩ :=
    Subtype.ext hs
  have hc := congrArg coordinates hp
  simpa only [coordinates_slice] using hc

/-- The gradient contraction for an arbitrary 3-by-3 linear coordinate
variation. Its relation to a moduli tangent map is not assumed here. -/
def orbitDirection (A : Fin 3 → Fin 3 → ℚ) : Poly :=
  ∑ i : Fin 3, ∑ j : Fin 3, C (A i j)*X j*pderiv i fermat

theorem orbitDirection_mem (A : Fin 3 → Fin 3 → ℚ) : orbitDirection A∈jacobian := by
  unfold orbitDirection
  rw [jacobian_eq_derivative_ideal]
  apply Ideal.sum_mem
  intro i hi
  apply Ideal.sum_mem
  intro j hj
  apply Ideal.mul_mem_left
  exact Ideal.subset_span ⟨i,rfl⟩

/-- No nonzero slice direction can be an infinitesimal coordinate-orbit
direction. The conclusion quantifies over every rational 3-by-3 matrix. -/
theorem slice_orbit_transverse (a : Fin 6 → ℚ) (A : Fin 3 → Fin 3 → ℚ)
    (h : slice a=orbitDirection A) : a=0 := by
  have hp : slice a∈jacobian := by rw [h]; exact orbitDirection_mem A
  have hz := (coordinates_zero_iff ⟨slice a,slice_homogeneous a⟩).mpr hp
  simpa only [coordinates_slice] using hz

/-- Exact projective Jacobian smoothness test at the basepoint, over C.
It certifies no nonzero homogeneous vector annihilates all partials. -/
theorem fermat_no_projective_critical (x : Fin 3 → ℂ) (hx : x≠0) :
    ∃ j, eval₂ (algebraMap ℚ ℂ) x (pderiv j fermat)≠0 := by
  by_contra hn
  apply hx
  ext j
  have hz := not_exists.mp hn j
  rw [fermat_partial] at hz
  simp only [eval₂_mul, eval₂_pow, eval₂_X, not_not] at hz
  have hpow : x j^3=0 := (mul_eq_zero.mp hz).resolve_left (by norm_num)
  exact eq_zero_of_pow_eq_zero hpow

end ArithCoh.Parshin.FermatQuarticSlice
