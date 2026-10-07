module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

/-!
# The branched local quadratic formula

In the actual complex coordinate map `z = w^2`, an anti-invariant one-form
has local expression `phi(w^2) dw`. Its square is the pullback of
`phi(z)^2 dz^2 / (4z)`. The derivative, pullback identity, deck sign, pole
order and leading coefficient are proved below. The coefficients describe
local functions; no global genus-two line bundle or cover is constructed.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Topology

namespace ArithCoh.Parshin.PrymBoundaryAnalytic

/-- The genuine local degree-two branch coordinate. -/
def branchCoordinate (w : ℂ) : ℂ := w ^ 2

theorem branchCoordinate_hasDerivAt (w : ℂ) :
    HasDerivAt branchCoordinate (2 * w) w := by
  simpa [branchCoordinate] using (hasDerivAt_id w).pow 2

/-- The deck involution on the branch coordinate. -/
def branchInvolution (w : ℂ) : ℂ := -w

theorem branchInvolution_hasDerivAt (w : ℂ) :
    HasDerivAt branchInvolution (-1) w := by
  simpa [branchInvolution] using (hasDerivAt_id w).neg

theorem branchCoordinate_deck_invariant (w : ℂ) :
    branchCoordinate (branchInvolution w) = branchCoordinate w := by
  simp [branchCoordinate, branchInvolution]

/-- The coefficient of the local one-form `phi(w^2) dw`. -/
def antiFormCoefficient (phi : ℂ → ℂ) (w : ℂ) : ℂ :=
  phi (branchCoordinate w)

theorem antiFormCoefficient_even (phi : ℂ → ℂ) (w : ℂ) :
    antiFormCoefficient phi (branchInvolution w) = antiFormCoefficient phi w := by
  simp [antiFormCoefficient, branchCoordinate_deck_invariant]

/-- The pullback coefficient includes the actual derivative `-1` of the
deck involution; thus the one-form is anti-invariant despite its even coefficient. -/
theorem antiForm_deck_pullback (phi : ℂ → ℂ) (w : ℂ) :
    antiFormCoefficient phi (branchInvolution w) * (-1) =
      -antiFormCoefficient phi w := by
  rw [antiFormCoefficient_even]
  ring

/-- Coefficient of the downstairs quadratic `phi(z)^2 dz^2 / (4z)`. -/
def ramifiedQuadraticCoefficient (phi : ℂ → ℂ) (z : ℂ) : ℂ :=
  phi z ^ 2 / (4 * z)

/-- The downstairs quadratic pulls back to the square of the anti-form.
Both the derivative factor and the factor four are verified algebraically. -/
theorem ramifiedQuadratic_pullback (phi : ℂ → ℂ) (w : ℂ) (hw : w ≠ 0) :
    ramifiedQuadraticCoefficient phi (branchCoordinate w) * (2 * w) ^ 2 =
      antiFormCoefficient phi w ^ 2 := by
  unfold ramifiedQuadraticCoefficient antiFormCoefficient branchCoordinate
  field_simp [hw]
  ring

/-- Squaring removes the anti-invariant sign of the local one-form. -/
theorem squaredAntiForm_deck_invariant (phi : ℂ → ℂ) (w : ℂ) :
    (antiFormCoefficient phi (branchInvolution w) * (-1)) ^ 2 =
      antiFormCoefficient phi w ^ 2 := by
  rw [antiForm_deck_pullback]
  simp

theorem ramifiedQuadratic_meromorphicAt (phi : ℂ → ℂ)
    (hphi : AnalyticAt ℂ phi 0) :
    MeromorphicAt (ramifiedQuadraticCoefficient phi) 0 := by
  have hnum : AnalyticAt ℂ (fun z : ℂ => phi z ^ 2) 0 := hphi.pow 2
  have hden : AnalyticAt ℂ (fun z : ℂ => 4 * z) 0 := by fun_prop
  exact hnum.meromorphicAt.div hden.meromorphicAt

/-- The simple pole is a conclusion from a nonzero analytic anti-form
coefficient at the branch point, using Mathlib's actual meromorphic order. -/
theorem ramifiedQuadratic_order (phi : ℂ → ℂ)
    (hphi : AnalyticAt ℂ phi 0) (hzero : phi 0 ≠ 0) :
    meromorphicOrderAt (ramifiedQuadraticCoefficient phi) 0 = (-1 : ℤ) := by
  apply (meromorphicOrderAt_eq_int_iff (ramifiedQuadratic_meromorphicAt phi hphi)).2
  refine ⟨fun z : ℂ => phi z ^ 2 / 4, (hphi.pow 2).div_const, ?_, ?_⟩
  · exact div_ne_zero (pow_ne_zero 2 hzero) (by norm_num)
  · filter_upwards with z
    simp only [ramifiedQuadraticCoefficient, sub_zero, zpow_neg_one, smul_eq_mul,
      div_eq_mul_inv, mul_inv_rev]
    ring

/-- The actual punctured leading-coefficient limit; it is not assigned as
a formal norm or supplied as an asymptotic hypothesis. -/
theorem ramifiedQuadratic_leading_limit (phi : ℂ → ℂ)
    (hphi : ContinuousAt phi 0) :
    Tendsto (fun z : ℂ => z * ramifiedQuadraticCoefficient phi z)
      (𝓝[≠] 0) (𝓝 (phi 0 ^ 2 / 4)) := by
  have hlim : Tendsto (fun z : ℂ => phi z ^ 2 / 4)
      (𝓝[≠] 0) (𝓝 (phi 0 ^ 2 / 4)) :=
    ((hphi.pow 2).div_const 4).tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun z : ℂ => z * ramifiedQuadraticCoefficient phi z) =ᶠ[𝓝[≠] 0]
      (fun z : ℂ => phi z ^ 2 / 4) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    unfold ramifiedQuadraticCoefficient
    field_simp [hz0]
  exact hlim.congr' heq.symm

theorem ramifiedQuadratic_leading_ne_zero (phi : ℂ → ℂ) (hzero : phi 0 ≠ 0) :
    phi 0 ^ 2 / 4 ≠ 0 :=
  div_ne_zero (pow_ne_zero 2 hzero) (by norm_num)

/-- Combined local statement: the downstairs square has a genuine simple
pole and a proved nonzero leading coefficient. -/
theorem branched_square_simple_pole (phi : ℂ → ℂ)
    (hphi : AnalyticAt ℂ phi 0) (hzero : phi 0 ≠ 0) :
    meromorphicOrderAt (ramifiedQuadraticCoefficient phi) 0 = (-1 : ℤ) ∧
    Tendsto (fun z : ℂ => z * ramifiedQuadraticCoefficient phi z)
      (𝓝[≠] 0) (𝓝 (phi 0 ^ 2 / 4)) ∧
    phi 0 ^ 2 / 4 ≠ 0 :=
  ⟨ramifiedQuadratic_order phi hphi hzero,
    ramifiedQuadratic_leading_limit phi hphi.continuousAt,
    ramifiedQuadratic_leading_ne_zero phi hzero⟩

end ArithCoh.Parshin.PrymBoundaryAnalytic
