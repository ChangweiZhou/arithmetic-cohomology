import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import RequestProject.Faltings.Calculus.DivisorZetaClassGaussianSummable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Faltings 1984, p.421: genuine lattice theta = Epstein Mellin identity

The previous reverse Z07 track ASSUMED the theta-Mellin identity in
DivisorZetaMellinPoleCoefficient. Pinned Mathlib already has the
strong theorem `hasSum_mellin_pi_mul` establishing the Mellin
transform of a Gaussian Dirichlet series with exactly the π and
Gamma factors. We now APPLY it to an actual DISCRETE Z-SUBMODULE
L of a finite-dimensional real normed space, excluding the zero
section.

Set Θ_L(t) := Σ_(v∈L, v≠0) exp(-π t ‖v‖²).
Then for Re(z) > rank_Z(L)/2:

  mellin(Θ_L, z) =
     π^(-z) Γ(z) Σ_(v≠0) (‖v‖²)^(-z).

Unlike a generic hMellin assumption, this derives the equality
from the pinned Mathlib integral-exchange theorem, genuine
Gaussian summability (derived from ZLattice.summable_norm_rpow),
and the genuine discrete lattice inverse-power theorem.

Two genuinely distinct missing Z07 steps remain:
  (1) the theta functional equation / t<1 decomposition for
      the ORIGINAL non-diagonal arithmetic H0 lattice, compatible
      with unit quotients;
  (2) the holomorphic regularity of its theta tails across
      Re(z)=rank(L)/2, and sufficiently sharp original Green
      metric comparison. The Mellin identity alone establishes
      no pole or continuation.

Requires a countable underlying lattice index; a discrete
finite-rank Z-module is in fact countable, and a typeclass
instance is provided explicitly here to avoid a large import.
Source WIP, no pinned Lean typecheck executed.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory Complex
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
  (L : Submodule ℤ V) [DiscreteTopology L] [Countable L]

/-- Actual nonzero Gaussian theta of a discrete Z-lattice, with
the original π-normalization. The zero vector is OMITTED:
its inclusion would make the Mellin integral diverge. -/
noncomputable def nonzeroLatticeGaussianTheta (t : ℝ) : ℂ :=
  ∑' v : {v : L // v ≠ 0},
    (Real.exp (-Real.pi * ‖v.val‖^2 * t) : ℂ)

/-- The genuine Gaussian series converges at all t>0.
No 'theta summable' assumption is introduced. -/
theorem nonzeroLatticeGaussianTheta_summable
    (t : ℝ) (ht : 0 < t) :
    Summable (fun v : {v : L // v ≠ 0} =>
      (Real.exp (-Real.pi * ‖v.val‖^2 * t) : ℂ)) := by
  have ha : 0 < Real.pi * t := mul_pos Real.pi_pos ht
  have h :=
    class_gaussian_summable_on_discrete_ZLattice L (Real.pi*t) ha
  have hs := h.subtype (fun v : L => v ≠ 0)
  have hpointwise (v : {v : L // v ≠ 0}) :
      Real.exp (-Real.pi * ‖v.val‖^2 * t) =
        Real.exp (-(Real.pi*t)*‖v.val‖^2) := by
    congr 1
    ring
  have hreal :
      Summable (fun v : {v : L // v ≠ 0} =>
        Real.exp (-Real.pi*‖v.val‖^2*t)) := by
    have heq : (fun v : {v : L // v ≠ 0} =>
        Real.exp (-Real.pi*‖v.val‖^2*t)) =
        (fun v : {v : L // v ≠ 0} =>
          Real.exp (-(Real.pi*t)*‖v.val‖^2)) := funext hpointwise
    rw [heq]
    exact hs
  exact (RCLike.summable_ofReal ℂ).2 hreal

/-- The precise original-dimension threshold for the Mellin
summability requirement, DERIVED from the pinned lattice
inverse-power estimate, with the zero vector excluded. -/
theorem nonzeroLatticeMellin_power_summable
    (z : ℂ) (hz : (Module.finrank ℤ L : ℝ)/2 < z.re) :
    Summable (fun v : {v : L // v ≠ 0} =>
      (1 : ℝ) / (‖v.val‖^2)^z.re) := by
  have hpow : -(2*z.re) < -(Module.finrank ℤ L : ℝ) := by
    linarith
  have h := (ZLattice.summable_norm_rpow
    L (-(2*z.re)) hpow).subtype (fun v : L => v ≠ 0)
  have heq : (fun v : {v : L // v ≠ 0} =>
      (1 : ℝ) / (‖v.val‖^2)^z.re) =
      (fun v : {v : L // v ≠ 0} => ‖v.val‖^(-(2*z.re))) := by
    funext v
    have hnorm : 0 ≤ ‖v.val‖ := norm_nonneg _
    have hid : (‖v.val‖^2)^z.re =
        ‖v.val‖^(2*z.re) := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_mul hnorm (2:ℝ) z.re).symm
    rw [hid, one_div, ← Real.rpow_neg hnorm]
  rw [heq]
  exact h

/-- THE actual theta→Mellin→Epstein equality, derived from the
proved Mathlib termwise Gaussian Mellin identity and actual
lattice summability. This is a new genuine producer of the
previously assumed hMellin integral-exchange step (at Re z > N/2).

This does NOT assume a theta/Mellin identity or a zeta pole. -/
theorem nonzeroLatticeGaussianTheta_hasSum_Mellin
    (z : ℂ)
    (hz : (Module.finrank ℤ L : ℝ)/2 < z.re)
    (hrank : 0 < Module.finrank ℤ L) :
    HasSum
      (fun v : {v : L // v ≠ 0} =>
        (Real.pi : ℂ)^(-z) * Complex.Gamma z /
          (‖v.val‖^2 : ℂ)^z)
      (mellin (nonzeroLatticeGaussianTheta L) z) := by
  have hzpos : 0 < z.re := by
    have hn : (0:ℝ) ≤ (Module.finrank ℤ L : ℝ) :=
      Nat.cast_nonneg _
    linarith
  have hq (v : {v : L // v ≠ 0}) :
      (1 : ℂ) = 0 ∨ 0 < ‖v.val‖^2 :=
    Or.inr (sq_pos_of_pos (norm_pos_iff.mpr v.property))
  have hF : ∀ t ∈ Set.Ioi (0:ℝ),
      HasSum
        (fun v : {v : L // v ≠ 0} =>
          (1 : ℂ) * Real.exp
            (-Real.pi*‖v.val‖^2*t))
        (nonzeroLatticeGaussianTheta L t) := by
    intro t ht
    have hs := nonzeroLatticeGaussianTheta_summable L t ht
    simpa only [one_mul, nonzeroLatticeGaussianTheta]
      using hs.hasSum
  have hs : Summable (fun v : {v : L // v ≠ 0} =>
      ‖(1:ℂ)‖/(‖v.val‖^2)^z.re) := by
    simpa only [norm_one] using
      nonzeroLatticeMellin_power_summable L z hz
  have hMellin := hasSum_mellin_pi_mul
    (a := fun _ : {v : L // v ≠ 0} => (1:ℂ))
    (q := fun v => ‖v.val‖^2)
    (F := nonzeroLatticeGaussianTheta L)
    (s := z) hq hzpos hF hs
  simpa only [mul_one, Complex.ofReal_pow] using hMellin

end ArithCoh.Faltings.Calculus
