module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Tactic.FieldSimp

/-! Exact finite compatibility, subordinate to the actual arithmetic RR proof.
The scalar and image ideal are derived from the actual integral line map.
No metric or numerical RR formula is assumed. -/

@[expose] public section
noncomputable section
open NumberField
open scoped nonZeroDivisors
namespace ArithCoh.Faltings.ActualRR
variable {K : Type*} [Field K] [NumberField K]

/-- A unit submodule is converted to the identical fractional ideal, not
replaced by an arbitrary representative of its ideal class. -/
def fractionalCoordinates (I : (Submodule (𝓞 K) K)ˣ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (FractionalIdeal.unitsMulEquivSubmodule (S := (𝓞 K)⁰) (P := K)).symm I

@[simp] theorem fractionalCoordinates_submodule (I : (Submodule (𝓞 K) K)ˣ) :
    ((fractionalCoordinates I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) = I := rfl

/-- Coordinate extraction of a nonzero vector from the actual integral line. -/
def nonzeroIntegralCoordinate (I : (Submodule (𝓞 K) K)ˣ) : (I : Submodule (𝓞 K) K) :=
  ⟨((I : Submodule (𝓞 K) K).ne_bot_iff.mp (Units.ne_zero I)).choose,
    ((I : Submodule (𝓞 K) K).ne_bot_iff.mp (Units.ne_zero I)).choose_spec.1⟩

theorem nonzeroIntegralCoordinate_ne_zero (I : (Submodule (𝓞 K) K)ˣ) :
    (nonzeroIntegralCoordinate I : K) ≠ 0 :=
  ((I : Submodule (𝓞 K) K).ne_bot_iff.mp (Units.ne_zero I)).choose_spec.2

/-- Every integral map between these actual rank-one image lattices has the
expected proportionality. The proof clears the denominator of `y / x`. -/
theorem integralMap_proportional
    {I J : (Submodule (𝓞 K) K)ˣ} (e : (I : Submodule (𝓞 K) K) →ₗ[𝓞 K] (J : Submodule (𝓞 K) K))
    (x y : (I : Submodule (𝓞 K) K)) (hx : (x : K) ≠ 0) :
    (e y : K) = ((e x : K) / (x : K)) * (y : K) := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) ((y : K) / (x : K))
  have hbK : algebraMap (𝓞 K) K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hxy : b • y = a • x := by
    apply Subtype.ext
    change algebraMap (𝓞 K) K b * (y : K) =
      algebraMap (𝓞 K) K a * (x : K)
    have h := (div_eq_div_iff hbK hx).mp hab
    simpa only [mul_comm] using h.symm
  have he := congrArg (fun z : (J : Submodule (𝓞 K) K) => (z : K)) (congrArg e hxy)
  simp only [map_smul, Submodule.coe_smul_of_tower, Algebra.smul_def] at he
  have hab' : algebraMap (𝓞 K) K a * (x : K) =
      algebraMap (𝓞 K) K b * (y : K) := by
    simpa only [mul_comm] using (div_eq_div_iff hbK hx).mp hab
  apply (mul_right_cancel₀ hx)
  apply (mul_left_cancel₀ hbK)
  calc
    algebraMap (𝓞 K) K b * ((e y : K) * (x : K)) =
        (algebraMap (𝓞 K) K a * (e x : K)) * (x : K) := by rw [← mul_assoc, he]
    _ = (e x : K) * (algebraMap (𝓞 K) K a * (x : K)) := by ring
    _ = (e x : K) * (algebraMap (𝓞 K) K b * (y : K)) := by rw [hab']
    _ = algebraMap (𝓞 K) K b *
        (((e x : K) / (x : K) * (y : K)) * (x : K)) := by field_simp

/-- Scalar of the actual integral line equivalence, not a Picard-class witness. -/
def integralEquivScalar {I J : (Submodule (𝓞 K) K)ˣ} (e : (I : Submodule (𝓞 K) K) ≃ₗ[𝓞 K] (J : Submodule (𝓞 K) K)) : K :=
  (e (nonzeroIntegralCoordinate I) : K) / (nonzeroIntegralCoordinate I : K)

theorem integralEquivScalar_apply {I J : (Submodule (𝓞 K) K)ˣ}
    (e : (I : Submodule (𝓞 K) K) ≃ₗ[𝓞 K] (J : Submodule (𝓞 K) K)) (x : (I : Submodule (𝓞 K) K)) :
    (e x : K) = integralEquivScalar e * (x : K) :=
  integralMap_proportional e.toLinearMap _ x (nonzeroIntegralCoordinate_ne_zero I)

theorem integralEquivScalar_ne_zero {I J : (Submodule (𝓞 K) K)ˣ}
    (e : (I : Submodule (𝓞 K) K) ≃ₗ[𝓞 K] (J : Submodule (𝓞 K) K)) : integralEquivScalar e ≠ 0 := by
  apply div_ne_zero _ (nonzeroIntegralCoordinate_ne_zero I)
  intro h
  have he : e (nonzeroIntegralCoordinate I) = 0 := Subtype.ext h
  have hx : nonzeroIntegralCoordinate I = 0 := e.injective (he.trans (map_zero e).symm)
  exact nonzeroIntegralCoordinate_ne_zero I (congrArg Subtype.val hx)

/-- The finite image equality follows from the actual integral map and its
surjectivity. There is no extra lattice-comparison premise. -/
theorem integralEquivScalar_image {I J : (Submodule (𝓞 K) K)ˣ}
    (e : (I : Submodule (𝓞 K) K) ≃ₗ[𝓞 K] (J : Submodule (𝓞 K) K)) :
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (integralEquivScalar e) *
      (fractionalCoordinates I : FractionalIdeal (𝓞 K)⁰ K) = fractionalCoordinates J := by
  apply FractionalIdeal.coeToSubmodule_injective
  simp only [FractionalIdeal.coe_mul, FractionalIdeal.coe_spanSingleton,
    fractionalCoordinates_submodule]
  change Submodule.span (𝓞 K) {integralEquivScalar e} * (I : Submodule (𝓞 K) K) = J
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_span_singleton_mul.mp hz
    rw [← integralEquivScalar_apply e ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).2
  · intro hz
    obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
    exact Submodule.mem_span_singleton_mul.mpr
      ⟨x, x.2, (integralEquivScalar_apply e x).symm.trans (congrArg Subtype.val hx)⟩

end ArithCoh.Faltings.ActualRR
