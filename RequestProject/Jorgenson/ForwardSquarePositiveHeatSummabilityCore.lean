module

public import RequestProject.Jorgenson.ForwardSquarePositiveHeatDefinitionsCore
public import RequestProject.Jorgenson.ForwardSquareEpsteinOriginalSpectrumIndexCore
public import RequestProject.Jorgenson.ForwardSquareEpsteinLatticeSummable
public import Mathlib.Topology.Algebra.InfiniteSum.Group

/-! Genuine original square positive-spectrum inputs. Gaussian convergence and the
already proved original Epstein lattice convergence supply both sums; neither is assumed. -/

@[expose] public noncomputable section
open Set MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta
open ArithCoh.Jorgenson.ForwardThetaGaussian
open ArithCoh.Jorgenson.ForwardSquareEpstein

theorem squareFourierHeat_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun k : FlatTorusFrequency => Real.exp (-t * squareEigenvalue k)) := by
  have hs := finiteLatticeGaussian_summable 2 (fun _ => 0) (4 * Real.pi * t)
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht)
  convert hs using 1
  funext k
  unfold squareEigenvalue flatTorusEigenvalue finiteLatticeGaussian
  simp only [Fin.sum_univ_two, add_zero, zero_mul, sub_zero, one_mul, one_pow, div_one]
  congr 1
  ring

theorem squarePositiveHeat_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : PositiveIndex squareEigenvalue =>
      (1 : ℂ) * Real.exp (-squareEigenvalue k.val * t))
      (positiveHeatFunction squareEigenvalue t) := by
  classical
  have hfull : HasSum (fun k : FlatTorusFrequency => Real.exp (-t * squareEigenvalue k))
      (squareThetaReal (4 * Real.pi * t)) := by
    convert (squareFourierHeat_summable ht).hasSum using 1
    exact (squareTorusFourierHeat_eq_gaussian t).symm
  have hdrop := hasSum_ite_sub_hasSum hfull (0 : FlatTorusFrequency)
  have hs : HasSum (fun k : PositiveIndex squareEigenvalue => Real.exp (-t * squareEigenvalue k.val))
      (squareThetaReal (4 * Real.pi * t) - 1) := by
    apply (hasSum_subtype_iff_indicator
      (f := fun k : FlatTorusFrequency => Real.exp (-t * squareEigenvalue k))
      (a := squareThetaReal (4 * Real.pi * t) - 1)
      (s := {k : FlatTorusFrequency | squareEigenvalue k ≠ 0})).mpr
    convert hdrop using 1
    · funext k
      by_cases hk : k = 0
      · subst k
        simp [Set.indicator, squareEigenvalue, flatTorusEigenvalue]
      · have he : squareEigenvalue k ≠ 0 :=
          mt (flatTorusFrequencyEigenvalue_zero_iff 0 1 one_ne_zero k).mp hk
        simp [Set.indicator, he, hk]
    · simp [squareEigenvalue, flatTorusEigenvalue]
  rw [squarePositiveHeat_eq_theta]
  simpa only [Complex.ofRealCLM_apply, one_mul, neg_mul, mul_neg, mul_comm,
    Complex.ofReal_sub, Complex.ofReal_one, squareThetaComplex] using
    Complex.ofRealCLM.hasSum hs

theorem squarePositiveIndex_inversePower_summable (s : ℝ) (hs : 1 < s) :
    Summable (fun k : PositiveIndex squareEigenvalue => 1 / (squareEigenvalue k.val) ^ s) := by
  have hp := (originalSquareEpsteinKernel_summable s hs).subtype {p : ℤ × ℤ | p ≠ (0,0)}
  have hr : Summable (fun k : PositiveIndex squareEigenvalue =>
      originalSquareEpsteinKernel s (squareFrequencyPairEquiv k.val)) :=
    squarePositiveIndexPairEquiv.summable_iff.mpr hp
  have hm := hr.mul_left ((4 * Real.pi ^ 2) ^ (-s))
  simpa only [squarePositiveIndex_inversePower_normalization] using hm

end ArithCoh.Jorgenson.ForwardFlatTorus
