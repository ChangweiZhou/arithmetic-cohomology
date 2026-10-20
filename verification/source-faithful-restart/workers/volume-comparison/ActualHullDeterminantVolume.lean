import PadicMatrixHaar
import ActualHullApproximants
import Mathlib.RingTheory.Norm.Defs

/-!
# Actual tensor-hull determinant and normalized Haar volume

This proves the arithmetic measure bridge in IUT III Remark3.9.5(vii), Ob3,
on the actual tensor packet of number-field completions and its maximal order.
The baseline Haar measure of that maximal order is retained until it cancels
in the specified normalized volume. No q-pilot or bounded-realization premise
is assumed. The local formula alone does not construct the global realified
Frobenioid, its localization functors, or the marked formal quotient.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualHullDeterminantVolume

open LocalConstruct NumberField MeasureTheory
open Iut.SourceFaithful.PadicMatrixHaar
open scoped Pointwise ENNReal

universe u

variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι] (p : Nat.Primes) (c : ι → Place K)

abbrev Packet := Tensor K (.finite p) c

/-- The field norm of a genuine tensor-packet unit is nonzero. -/
theorem norm_unit_ne_zero (a : (Packet p c)ˣ) :
    Algebra.norm ℚ_[p] (a : Packet p c) ≠ 0 :=
  (a.isUnit.map (Algebra.norm ℚ_[p])).ne_zero

/-- Inversion of a genuine unit is respected by the algebra norm. -/
theorem norm_unit_inv (a : (Packet p c)ˣ) :
    Algebra.norm ℚ_[p] ((a⁻¹ : (Packet p c)ˣ) : Packet p c) =
      (Algebra.norm ℚ_[p] (a : Packet p c))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, Units.inv_mul, map_one]

/-- Actual Haar measure of multiplication by a unit, with its determinant
computed as the genuine algebra norm. This is not an assigned degree map. -/
theorem haar_unit_smul (a : (Packet p c)ˣ) {S : Set (Packet p c)}
    (hS : MeasurableSet S) :
    haar (.finite p) c ((a : Packet p c) • S) =
      ENNReal.ofReal ‖Algebra.norm ℚ_[p] (a : Packet p c)‖ * haar (.finite p) c S := by
  let f := Algebra.lmul ℚ_[p] (Packet p c) ((a⁻¹ : (Packet p c)ˣ) : Packet p c)
  have hf : LinearMap.det f ≠ 0 := by
    change Algebra.norm ℚ_[p] ((a⁻¹ : (Packet p c)ˣ) : Packet p c) ≠ 0
    exact norm_unit_ne_zero p c a⁻¹
  have hm := map_linearMap_addHaar_eq_norm_inv_smul (haar (.finite p) c) hf
  have he : f ⁻¹' S = (a : Packet p c) • S := by
    ext x
    constructor
    · intro hx
      exact ⟨(a⁻¹ : (Packet p c)ˣ) * x, hx, Units.mul_inv_cancel_left a x⟩
    · rintro ⟨y, hy, rfl⟩
      change (a⁻¹ : (Packet p c)ˣ) * ((a : Packet p c) * y) ∈ S
      simpa only [Units.inv_mul_cancel_left] using hy
  have heval := congrArg (fun μ : Measure (Packet p c) => μ S) hm
  rw [Measure.map_apply f.continuous_of_finiteDimensional.measurable hS,
    he, Measure.smul_apply, smul_eq_mul] at heval
  rw [show LinearMap.det f = Algebra.norm ℚ_[p]
      ((a⁻¹ : (Packet p c)ˣ) : Packet p c) from rfl,
    norm_unit_inv, inv_inv] at heval
  exact heval

/-- Exact normalized logarithmic volume of the actual principal hull a I.
The maximal-order baseline cancels by its proved positive finite Haar measure. -/
theorem componentVol_unit_hull (a : (Packet p c)ˣ) :
    componentVol (.finite p) c ((a : Packet p c) • integral p c) =
      Real.log ‖Algebra.norm ℚ_[p] (a : Packet p c)‖ /
        Module.finrank ℚ_[p] (Packet p c) := by
  have hbase : ((haar (.finite p) c) (integral p c)).toReal ≠ 0 := by
    exact (toReal_haar_integralAt_pos (vQ := .finite p) (c := c)).ne'
  unfold componentVol
  rw [integralAt_finite, haar_unit_smul p c a (isCompact_integral p c).isClosed.measurableSet,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [mul_div_cancel_right₀ _ hbase]

open Iut.SourceFaithful.ActualHullApproximants

/-- The least hull's actual Haar volume is computed by the algebra norm
of its constructed coefficient, rather than a new calibration hypothesis. -/
theorem componentVol_hull (P : Set (Packet p c))
    (hP : P ∈ admissible (.finite p) c) :
    componentVol (.finite p) c (hull P hP) =
      Real.log ‖Algebra.norm ℚ_[p] (hullCoefficient P hP)‖ /
        Module.finrank ℚ_[p] (Packet p c) := by
  obtain ⟨a, ha⟩ := (hullCoefficient_spec P hP).1
  unfold hull
  rw [← ha]
  exact componentVol_unit_hull p c a

/-- The source's actual Phi approximants have determinant-logarithmic values
bounded by the determinant-logarithmic value of the constructed least hull. -/
theorem Phi_determinant_bound {P H : Set (Packet p c)}
    (hP : P ∈ admissible (.finite p) c) (hH : H ∈ Phi P hP) :
    componentVol (.finite p) c H ≤
      Real.log ‖Algebra.norm ℚ_[p] (hullCoefficient P hP)‖ /
        Module.finrank ℚ_[p] (Packet p c) := by
  rw [← componentVol_hull p c P hP]
  exact (Phi_volume_bounds hP hH).2

end Iut.SourceFaithful.ActualHullDeterminantVolume
