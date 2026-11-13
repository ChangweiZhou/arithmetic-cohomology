module

public import RequestProject.Faltings.Calculus.DivisorZetaUniformSectionPacking
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Faltings 1984 p.422: a shortest section bounds ALL pairwise distances

For an actual lattice of arithmetic sections, a lower bound for the
Green/Jensen logarithmic height of EVERY nonzero integral section
does more than bound the norm of each chosen section. Applied to the
DIFFERENCE of any two distinct sections, it yields a uniform lower
bound on their Euclidean separation. This is the input required by
the volume-packing argument with a class-independent 5^N factor.

The result is proved on a genuine Z-submodule of a normed real vector
space. It does not assume pairwise separation, a bounded number of
sections, or the class-zeta uniform bound. The still-open original
geometric task is to instantiate lambda as the source Green-divisor
log-average on EVERY nonzero section (including differences), with
the Jensen/L² norm comparison on the original complex fibres.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (L : Submodule ℤ V)

/-- A Gaussian minimum height for nonzero sections, plus Jensen,
forces UNIFORM separation of all distinct lattice points. This is
the genuine bridge from p.422 height coercivity toward shell PACKING,
not a repetition of the global zeta conclusion. -/
theorem arithmetic_section_lattice_pairwise_separated
    (lambda : L → ℝ) (k alpha beta size : ℝ)
    (hk : 0 < k)
    (hMin : ∀ f : L, f ≠ 0 →
      alpha*size^2-beta ≤ lambda f)
    (hJensen : ∀ f : L, f ≠ 0 →
      lambda f ≤ k*Real.log ‖f‖)
    (f g : L) (hfg : f ≠ g) :
    Real.exp ((alpha*size^2-beta)/k) ≤ ‖f-g‖ := by
  have hdiff : f-g ≠ 0 := sub_ne_zero.mpr hfg
  have hNorm : 0 < ‖f-g‖ := norm_pos_iff.mpr hdiff
  exact class_minimum_L2_norm_of_gaussian_height
    k alpha beta size (lambda (f-g)) ‖f-g‖
    hk hNorm (hMin (f-g) hdiff) (hJensen (f-g) hdiff)

/-- The lower separation radius is strictly positive for any
finite class size. In the geometric counting argument open balls of
half this radius around distinct sections are disjoint. -/
theorem arithmetic_section_packing_radius_pos
    (k alpha beta size : ℝ) :
    0 < Real.exp ((alpha*size^2-beta)/k) :=
  Real.exp_pos _

end ArithCoh.Faltings.Calculus
