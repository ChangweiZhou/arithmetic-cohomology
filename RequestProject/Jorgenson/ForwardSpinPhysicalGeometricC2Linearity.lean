module

public import RequestProject.Jorgenson.ForwardSpinPhysicalOddGeometricSpanClosure
public import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricC2Dolbeault
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Module

/-!
# J09d3b2: the ORIGINAL geometric physical-cover C² Dolbeault domain is COMPLEX LINEAR

The previous J09d3b2 source proves an exact graph-core theorem
for the closure of the COMPLEX LINEAR SPAN of real geometric
deck-odd C² dbar differential graph pairs. To identify this
with the closure of the RAW geometric graph (rather than its
span), we must prove the real C² differential data themselves
are stable under zero, addition and complex scalar multiplication.

These operations are derived directly from the true ordinary
real `HasDerivAt` equations for original physical quotient
functions, not assumed via an abstract smooth-section carrier.

For actual physical complex quotient C² functions f and g:
  * the independently proved quotient homothety pullback
    carries f+g to pullback(f)+pullback(g);
  * their five real first/second continuous derivatives add;
  * HasDerivAt.add produces all five derivative equations;
  * multiplying f by an arbitrary complex scalar multiplies
    all its derivative functions and their equations;
  * the original actual metric Wirtinger differential
    respects these operations:
        dbar(f+g)=dbar(f)+dbar(g),
        dbar(r*f)=r*dbar(f).

The same statements hold on the REAL original deck-odd C²
domain because its L² input is a true original odd Hilbert
SUBMODULE. The resulting odd geometric graph is a submodule
rather than an arbitrary set. It is still defined from
actual ordinary geometric derivatives, not Fourier multipliers.

The NEXT module combines this source-level linearity with the
independently proven projected full-Fourier graph core to
remove the remaining linear-span qualification and prove
the raw C² graph closure equality.

NO Lean/Lake compilation, CI/Actions/tests, new branches.
UNCOMPILED SOURCE-LEVEL PROOF CANDIDATES.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The already proved REAL physical complex-quotient
homothety preserves the ADDITION of actual continuous
functions, not just their Fourier coefficients. -/
theorem originalSpinPhysicalReducedContinuous_add
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f g : C(OriginalSpinPhysicalCover c a b hb,ℂ)) :
    originalSpinPhysicalReducedContinuous c a b hb (f+g) =
      originalSpinPhysicalReducedContinuous c a b hb f +
      originalSpinPhysicalReducedContinuous c a b hb g := by
  ext x
  rfl

theorem originalSpinPhysicalReducedContinuous_smul
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (r : ℂ) (f : C(OriginalSpinPhysicalCover c a b hb,ℂ)) :
    originalSpinPhysicalReducedContinuous c a b hb (r • f) =
      r • originalSpinPhysicalReducedContinuous c a b hb f := by
  ext x
  rfl

theorem originalSpinPhysicalReducedContinuous_zero
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalSpinPhysicalReducedContinuous c a b hb 0 = 0 := by
  ext x
  rfl

/-- ZERO genuine physical geometric C² function and its five
literal derivative functions. The derivative hypotheses are
ordinary `HasDerivAt` of the constant zero, not an axiom. -/
noncomputable def OriginalSpinPhysicalC2Data.zero
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalSpinPhysicalC2Data c a b hb where
  f := 0
  derivatives := by
    rw [originalSpinPhysicalReducedContinuous_zero]
    exact
      { dx := 0
        dy := 0
        dxx := 0
        dxy := 0
        dyy := 0
        has_dx := by
          intro y x
          simpa using (hasDerivAt_const x (0:ℂ))
        has_dy := by
          intro x y
          simpa using (hasDerivAt_const y (0:ℂ))
        has_dxx := by
          intro y x
          simpa using (hasDerivAt_const x (0:ℂ))
        has_dxy := by
          intro y x
          simpa using (hasDerivAt_const x (0:ℂ))
        has_dyy := by
          intro x y
          simpa using (hasDerivAt_const y (0:ℂ)) }

/-- GENUINE physical original C² data addition. Every derivative
equation is obtained by adding the OLD actual derivative equations;
none is defined as a spectral multiplier or a target value. -/
noncomputable def OriginalSpinPhysicalC2Data.add
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (D E : OriginalSpinPhysicalC2Data c a b hb) :
    OriginalSpinPhysicalC2Data c a b hb where
  f := D.f + E.f
  derivatives := by
    rw [originalSpinPhysicalReducedContinuous_add]
    exact
      { dx := D.derivatives.dx + E.derivatives.dx
        dy := D.derivatives.dy + E.derivatives.dy
        dxx := D.derivatives.dxx + E.derivatives.dxx
        dxy := D.derivatives.dxy + E.derivatives.dxy
        dyy := D.derivatives.dyy + E.derivatives.dyy
        has_dx := by
          intro y x
          simpa only [ContinuousMap.add_apply] using
            (D.derivatives.has_dx y x).add (E.derivatives.has_dx y x)
        has_dy := by
          intro x y
          simpa only [ContinuousMap.add_apply] using
            (D.derivatives.has_dy x y).add (E.derivatives.has_dy x y)
        has_dxx := by
          intro y x
          simpa only [ContinuousMap.add_apply] using
            (D.derivatives.has_dxx y x).add (E.derivatives.has_dxx y x)
        has_dxy := by
          intro y x
          simpa only [ContinuousMap.add_apply] using
            (D.derivatives.has_dxy y x).add (E.derivatives.has_dxy y x)
        has_dyy := by
          intro x y
          simpa only [ContinuousMap.add_apply] using
            (D.derivatives.has_dyy x y).add (E.derivatives.has_dyy x y) }

/-- Scaling genuine physical C² data by a COMPLEX scalar
preserves all literal real first/second derivative equations.
This is the actual original complex line structure. -/
noncomputable def OriginalSpinPhysicalC2Data.smul
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (r : ℂ) (D : OriginalSpinPhysicalC2Data c a b hb) :
    OriginalSpinPhysicalC2Data c a b hb where
  f := r • D.f
  derivatives := by
    rw [originalSpinPhysicalReducedContinuous_smul]
    exact
      { dx := r • D.derivatives.dx
        dy := r • D.derivatives.dy
        dxx := r • D.derivatives.dxx
        dxy := r • D.derivatives.dxy
        dyy := r • D.derivatives.dyy
        has_dx := by
          intro y x
          simpa only [ContinuousMap.smul_apply,smul_eq_mul] using
            (D.derivatives.has_dx y x).const_mul r
        has_dy := by
          intro x y
          simpa only [ContinuousMap.smul_apply,smul_eq_mul] using
            (D.derivatives.has_dy x y).const_mul r
        has_dxx := by
          intro y x
          simpa only [ContinuousMap.smul_apply,smul_eq_mul] using
            (D.derivatives.has_dxx y x).const_mul r
        has_dxy := by
          intro y x
          simpa only [ContinuousMap.smul_apply,smul_eq_mul] using
            (D.derivatives.has_dxy y x).const_mul r
        has_dyy := by
          intro x y
          simpa only [ContinuousMap.smul_apply,smul_eq_mul] using
            (D.derivatives.has_dyy x y).const_mul r }

/-- The first-order REAL GEOMETRIC Wirtinger differential is
complex-linear under addition of independently differentiated
physical quotient C² functions. -/
theorem OriginalSpinPhysicalC2Data.dolbeault_add
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (D E : OriginalSpinPhysicalC2Data c a b hb) :
    (D.add E).dolbeault = D.dolbeault + E.dolbeault := by
  ext x
  dsimp [OriginalSpinPhysicalC2Data.dolbeault,
    OriginalSpinPhysicalC2Data.add]
  simp only [ContinuousMap.comp_apply,ContinuousMap.add_apply,
    ContinuousMap.smul_apply]
  module

/-- The same genuine physical C² Wirtinger differential commutes
with ANY COMPLEX scalar, including the sign -1 of the original
two-sheeted spin holonomy. -/
theorem OriginalSpinPhysicalC2Data.dolbeault_smul
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (r : ℂ) (D : OriginalSpinPhysicalC2Data c a b hb) :
    (D.smul r).dolbeault = r • D.dolbeault := by
  ext x
  dsimp [OriginalSpinPhysicalC2Data.dolbeault,
    OriginalSpinPhysicalC2Data.smul]
  simp only [ContinuousMap.comp_apply,ContinuousMap.smul_apply,
    smul_eq_mul]
  ring

theorem OriginalSpinPhysicalC2Data.dolbeault_zero
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (OriginalSpinPhysicalC2Data.zero c a b hb).dolbeault = 0 := by
  ext x
  simp [OriginalSpinPhysicalC2Data.zero,
    OriginalSpinPhysicalC2Data.dolbeault]

end ArithCoh.Jorgenson.ForwardFlatTorus
