import RequestProject.Parshin.PrymG3Iteration.Projectivity
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
noncomputable section
open scoped nonZeroDivisors
open NumberField
namespace ArithCoh.Parshin.PrymG3Iteration

variable (K : Type*) [Field K] [NumberField K]

/-- An invertible fractional-ideal lattice, with the norm of the ambient
rational frame at each infinite place. Complex places have weight two. -/
structure HermitianIdealLine where
  lattice : (FractionalIdeal (𝓞 K)⁰ K)ˣ
  frameNorm : NumberField.InfinitePlace K → ℝ
  frameNorm_pos : ∀ w, 0 < frameNorm w

variable {K}

theorem hermitian_ideal_projective (L : HermitianIdealLine K) :
    Module.Projective (𝓞 K) (L.lattice.val : FractionalIdeal (𝓞 K)⁰ K) := by
  letI : Module.Finite (𝓞 K) (L.lattice.val : FractionalIdeal (𝓞 K)⁰ K) :=
    Module.Finite.of_fg (FractionalIdeal.fg_of_isNoetherianRing le_rfl L.lattice.val)
  exact finite_torsionfree_projective

theorem ideal_norm_positive (L : HermitianIdealLine K) :
    0 < (FractionalIdeal.absNorm L.lattice.val : ℝ) := by
  have hq : 0 < FractionalIdeal.absNorm L.lattice.val :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (by
      exact fun h => L.lattice.isUnit.ne_zero (FractionalIdeal.absNorm_eq_zero_iff.mp h.symm))
  exact_mod_cast hq

def lineProduct (L J : HermitianIdealLine K) : HermitianIdealLine K where
  lattice := L.lattice*J.lattice
  frameNorm w := L.frameNorm w*J.frameNorm w
  frameNorm_pos w := mul_pos (L.frameNorm_pos w) (J.frameNorm_pos w)

def linePower (L : HermitianIdealLine K) (n : ℤ) : HermitianIdealLine K where
  lattice := L.lattice^n
  frameNorm w := L.frameNorm w^n
  frameNorm_pos w := zpow_pos (L.frameNorm_pos w) n

/-- Degree of an actual fractional-ideal presentation; invariance under
rational change of frame is proved below using the number-field norm formula. -/
def idealArithmeticDegree (L : HermitianIdealLine K) : ℝ :=
  -Real.log (FractionalIdeal.absNorm L.lattice.val : ℝ)-
    ∑ w : NumberField.InfinitePlace K, (w.mult:ℝ)*Real.log (L.frameNorm w)

theorem idealArithmeticDegree_product (L J : HermitianIdealLine K) :
    idealArithmeticDegree (lineProduct L J) = idealArithmeticDegree L+idealArithmeticDegree J := by
  simp only [idealArithmeticDegree,lineProduct,Units.val_mul,map_mul,Rat.cast_mul]
  rw [Real.log_mul (ne_of_gt (ideal_norm_positive L)) (ne_of_gt (ideal_norm_positive J))]
  simp_rw [Real.log_mul (ne_of_gt (L.frameNorm_pos _)) (ne_of_gt (J.frameNorm_pos _)),mul_add]
  rw [Finset.sum_add_distrib]
  ring

theorem idealArithmeticDegree_power (L : HermitianIdealLine K) (n : ℤ) :
    idealArithmeticDegree (linePower L n) = n*idealArithmeticDegree L := by
  let φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* ℚˣ :=
    Units.map (FractionalIdeal.absNorm (R:=𝓞 K) (K:=K)).toMonoidHom
  have hn : FractionalIdeal.absNorm (L.lattice^n).val =
      (FractionalIdeal.absNorm L.lattice.val)^n := by
    change (φ (L.lattice^n) : ℚ) = (φ L.lattice : ℚ)^n
    rw [map_zpow,Units.val_zpow_eq_zpow_val]
  simp only [idealArithmeticDegree,linePower,hn,Rat.cast_zpow,Real.log_zpow]
  rw [mul_sub,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl; intro w _; ring

/-- Exact logarithmic infinite-place norm formula, including place weights. -/
theorem weighted_log_norm (x : K) (hx : x ≠ 0) :
    ∑ w : NumberField.InfinitePlace K, (w.mult:ℝ)*Real.log (w x) =
      Real.log (|(Algebra.norm ℚ) x| : ℝ) := by
  have h := congrArg Real.log (NumberField.InfinitePlace.prod_eq_abs_norm x)
  rw [Real.log_prod (fun w _ => pow_ne_zero _ (NumberField.InfinitePlace.pos_iff.mpr hx).ne')] at h
  simp only [Real.log_pow] at h
  simpa only [Rat.cast_abs] using h

/-- A new rational frame x times the old frame changes the ideal coordinates
by x⁻¹ and its norms by |x|. The actual degree is unchanged. -/
theorem arithmetic_degree_rational_frame_invariant
    (L J : HermitianIdealLine K) (x : K) (hx : x ≠ 0)
    (hI : J.lattice.val=FractionalIdeal.spanSingleton (𝓞 K)⁰ x⁻¹*L.lattice.val)
    (hm : ∀ w, J.frameNorm w=w x*L.frameNorm w) :
    idealArithmeticDegree J=idealArithmeticDegree L := by
  have hn : (FractionalIdeal.absNorm J.lattice.val : ℝ) =
      (|(Algebra.norm ℚ) x| : ℝ)⁻¹*(FractionalIdeal.absNorm L.lattice.val : ℝ) := by
    rw [hI,map_mul,FractionalIdeal.absNorm_span_singleton,Algebra.norm_inv,abs_inv]
    norm_cast
  have hxnorm : (|(Algebra.norm ℚ) x| : ℝ) ≠ 0 := by
    exact_mod_cast abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx)
  simp only [idealArithmeticDegree]
  rw [hn,Real.log_mul (inv_ne_zero hxnorm) (ne_of_gt (ideal_norm_positive L)),Real.log_inv]
  simp_rw [hm,Real.log_mul (NumberField.InfinitePlace.pos_iff.mpr hx).ne'
    (L.frameNorm_pos _).ne',mul_add]
  rw [Finset.sum_add_distrib,weighted_log_norm x hx]
  ring

/-- Genuine fractional-ideal degree factorization without RR. Its application
to det E, det F and det K requires the module-to-determinant construction. -/
theorem normalized_ideal_degree_identity (E F Ker : HermitianIdealLine K) :
    idealArithmeticDegree (lineProduct (linePower F 63) (linePower E (-2)))/63 =
      idealArithmeticDegree (lineProduct (lineProduct F (linePower E (-1))) Ker)+
        (61/63)*idealArithmeticDegree E-idealArithmeticDegree Ker := by
  simp only [idealArithmeticDegree_product,idealArithmeticDegree_power]
  norm_num
  ring

end ArithCoh.Parshin.PrymG3Iteration
