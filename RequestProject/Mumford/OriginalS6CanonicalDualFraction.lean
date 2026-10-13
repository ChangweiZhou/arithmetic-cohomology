module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Algebra.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fixed original S6 determinant ideals: canonical fraction of a dual map

At a height-one localization the actual original Q1/Q2/B determinant
ideals are fractional rank-one submodules of the SAME number field K.
Their duals must be compared as subspaces of that unchanged K, rather
than only through independently normalized free-module bases.

For an R-linear functional f on a submodule I of K, the coefficient
associated with a nonzero integral reference generator d is f(d)/d.
This file proves the exact invariance of that coefficient when d is
rescaled by any c in R whose image in K is nonzero (in particular any
unit). It is the elementary map-level input required to compare the
same original S6 source/target line across two Cartier omega atlases.

The next required join is the K-valued tensor evaluation
  x tensor f  |->  x * (f(d)/d)
for the ORIGINAL localized Q2/Q1 and P/B lines, and the proof that the
already constructed originalS6HeightOnePrincipalNormOnQuotients
multiplies these canonical K-coordinates by the REAL reference ratio
  rho_v = deltaP^2/(deltaT*deltaB).
The H13 quadratic law makes rho_v atlas-independent; injectivity of
the target K-evaluation would then imply equality of full R_v-linear
maps WITHOUT assuming the separate H11 hSource/hTarget commutative
squares. No such full-map equality is asserted by this file.

Source candidate only until focused Lean/kernel check.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {R : Type*} [CommRing R]
  {K : Type*} [Field K] [Algebra R K]

/-- Canonical candidate K-coordinate of a linear functional on an
integral ideal of K, written using a chosen nonzero generator. -/
noncomputable def originalDualFraction
    (I : Submodule R K) (d : I) (f : Module.Dual R I) : K :=
  algebraMap R K (f d) / (d : K)

/-- Rescaling the SAME original submodule element by a nonzero
coefficient does not alter its dual's fraction-field coordinate.
This retains exact scalars; it is stronger than equality of spans
or Picard classes. -/
theorem originalDualFraction_rescale
    (I : Submodule R K) (d : I) (f : Module.Dual R I)
    (c : R) (hc : algebraMap R K c ≠ 0)
    (hd : (d : K) ≠ 0) :
    originalDualFraction I (c • d) f =
      originalDualFraction I d f := by
  have hn :
      algebraMap R K (f (c • d)) =
        algebraMap R K c * algebraMap R K (f d) := by
    rw [map_smul, smul_eq_mul, map_mul]
  have hv : ((c • d : I) : K) =
      algebraMap R K c * (d : K) := by
    change c • (d : K) = algebraMap R K c * (d : K)
    exact Algebra.smul_def c (d : K)
  unfold originalDualFraction
  rw [hn, hv]
  field_simp [hc, hd] <;> ring

end ArithCoh.Mumford.OriginalS6Divisor
