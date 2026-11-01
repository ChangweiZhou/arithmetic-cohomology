module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCanonicalKernelComparison
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Bases

/-! # A countable Hilbert basis of the actual infinite radial L2 space -/
@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- Countability follows from disjoint positive-radius balls in the actual
separable L2 space. No countable-basis existence input is imposed. -/
theorem radialHilbertBasis_countable {ι : Type*} (b : HilbertBasis ι ℂ RadialL2) : Countable ι := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have hd : Pairwise (fun i j : ι => Disjoint (Metric.ball (b i) (1 / 4 : ℝ))
      (Metric.ball (b j) (1 / 4 : ℝ))) := by
    intro i j hij
    apply disjoint_left.mpr
    intro z hz1 hz2
    have h1 : dist z (b i) < 1 / 4 := hz1
    have h2 : dist z (b j) < 1 / 4 := hz2
    have hh := dist_triangle (b i) z (b j)
    have he : dist (b i) (b j) ^ 2 = 2 := by
      rw [dist_eq_norm,@norm_sub_sq ℂ, b.orthonormal.norm_eq_one i,
        b.orthonormal.norm_eq_one j,b.orthonormal.inner_eq_zero hij]
      norm_num
    rw [dist_comm (b i) z] at hh
    nlinarith [dist_nonneg (x := b i) (y := b j)]
  exact hd.countable_of_isOpen_disjoint (fun i => Metric.isOpen_ball)
    (fun i => ⟨b i,Metric.mem_ball_self (by norm_num)⟩)

def radialHilbertBasisIndex : Set ↥RadialL2 := (exists_hilbertBasis ℂ ↥RadialL2).choose

def radialHilbertBasis : HilbertBasis radialHilbertBasisIndex ℂ RadialL2 :=
  (exists_hilbertBasis ℂ ↥RadialL2).choose_spec.choose

instance : Countable radialHilbertBasisIndex := radialHilbertBasis_countable radialHilbertBasis

/-- Unconditional comparison of the two actual radial heat-kernel constructions. -/
theorem spinRadialGlobalKernel_eq_canonical (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) :
    Function.uncurry (spinRadialGlobalKernel ℓ hℓ n t) =ᵐ[(volume : Measure ℝ).prod volume]
      Function.uncurry (spinRadialCanonicalKernel ℓ hℓ n ht) :=
  spinRadialGlobalKernel_eq_canonical_ae ℓ hℓ n ht radialHilbertBasis

end ArithCoh.Jorgenson.Degeneration.Spin
