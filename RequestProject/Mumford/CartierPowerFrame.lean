module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Actual local frames of Cartier successive quotients

Multiplication by a power of a regular equation identifies the ambient
ring with the corresponding actual ideal power. It induces an actual
isomorphism from the divisor quotient to the successive ideal quotient.
No freeness of the conormal line or power-identification is assumed.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.Mumford

variable {A : Type*} [CommRing A]

abbrev cartierIdeal (f : A) : Ideal A := Ideal.span {f}

abbrev cartierPower (f : A) (n : ℕ) := (cartierIdeal f) ^ n

def cartierPowerNext (f : A) (n : ℕ) : Submodule A (cartierPower f n) :=
  (cartierPower f (n + 1)).comap (cartierPower f n).subtype

abbrev cartierPowerLayer (f : A) (n : ℕ) :=
  cartierPower f n ⧸ cartierPowerNext f n

/-- Multiplication by the actual equation power, with its image in the actual ideal. -/
def cartierPowerMul (f : A) (n : ℕ) : A →ₗ[A] cartierPower f n where
  toFun a := ⟨a * f ^ n, by
    change a * f ^ n ∈ (Ideal.span {f} : Ideal A) ^ n
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩⟩
  map_add' a b := by apply Subtype.ext; exact add_mul a b (f ^ n)
  map_smul' a b := by apply Subtype.ext; exact mul_assoc a b (f ^ n)

theorem cartierPowerMul_bijective (f : A) (hf : f ∈ nonZeroDivisors A) (n : ℕ) :
    Function.Bijective (cartierPowerMul f n) := by
  constructor
  · intro a b h
    have hmul : (a - b) * f ^ n = 0 := by
      rw [sub_mul, sub_eq_zero]
      exact congrArg Subtype.val h
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp
      ((nonZeroDivisors A).pow_mem hf n)).2 _ hmul)
  · intro x
    have hx := x.2
    change (x : A) ∈ (Ideal.span {f} : Ideal A) ^ n at hx
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, Subtype.ext ha⟩

/-- The frame is obtained from multiplication and regularity of the equation. -/
def cartierPowerFrame (f : A) (hf : f ∈ nonZeroDivisors A) (n : ℕ) :
    A ≃ₗ[A] cartierPower f n :=
  LinearEquiv.ofBijective (cartierPowerMul f n) (cartierPowerMul_bijective f hf n)

@[simp] theorem cartierPowerFrame_coe (f : A) (hf : f ∈ nonZeroDivisors A)
    (n : ℕ) (a : A) : (cartierPowerFrame f hf n a : A) = a * f ^ n := rfl

/-- The preimage of the next ideal power is exactly the equation ideal. -/
theorem cartierPowerFrame_comap (f : A) (hf : f ∈ nonZeroDivisors A) (n : ℕ) :
    (cartierPowerNext f n).comap (cartierPowerFrame f hf n).toLinearMap =
      cartierIdeal f := by
  ext a
  change a * f ^ n ∈ (cartierIdeal f) ^ (n + 1) ↔ a ∈ cartierIdeal f
  change a * f ^ n ∈ (Ideal.span {f} : Ideal A) ^ (n + 1) ↔ a ∈ Ideal.span {f}
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton', Ideal.mem_span_singleton']
  constructor
  · rintro ⟨b, hb⟩
    have hmul : (b * f - a) * f ^ n = 0 := by
      rw [sub_mul, sub_eq_zero]
      calc
        (b * f) * f ^ n = b * f ^ (n + 1) := by rw [pow_succ]; ring
        _ = a * f ^ n := hb
    exact ⟨b, sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp
      ((nonZeroDivisors A).pow_mem hf n)).2 _ hmul)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, by rw [pow_succ]; ring⟩

theorem cartierPowerFrame_map (f : A) (hf : f ∈ nonZeroDivisors A) (n : ℕ) :
    (cartierIdeal f).map (cartierPowerFrame f hf n).toLinearMap =
      cartierPowerNext f n := by
  rw [← cartierPowerFrame_comap f hf n]
  exact Submodule.map_comap_eq_of_surjective (cartierPowerFrame f hf n).surjective _

/-- The local Cartier power identification is induced by multiplication,
not by an abstract equality of line classes. -/
def cartierPowerLayerFrame (f : A) (hf : f ∈ nonZeroDivisors A) (n : ℕ) :
    (A ⧸ cartierIdeal f) ≃ₗ[A] cartierPowerLayer f n :=
  Submodule.Quotient.equiv (cartierIdeal f) (cartierPowerNext f n)
    (cartierPowerFrame f hf n) (cartierPowerFrame_map f hf n)

@[simp] theorem cartierPowerLayerFrame_mk (f : A) (hf : f ∈ nonZeroDivisors A)
    (n : ℕ) (a : A) :
    cartierPowerLayerFrame f hf n ((cartierIdeal f).mkQ a) =
      (cartierPowerNext f n).mkQ (cartierPowerFrame f hf n a) := rfl

/-- A change by an actual unit preserves the Cartier ideal. -/
theorem cartierIdeal_unit_mul (u : Aˣ) (f : A) :
    cartierIdeal ((u : A) * f) = cartierIdeal f :=
  Ideal.span_singleton_mul_left_unit u.isUnit f

/-- The actual ideal-power comparison induced by equality of equation ideals. -/
def cartierPowerTransport (u : Aˣ) (f : A) (n : ℕ) :
    cartierPower ((u : A) * f) n ≃ₗ[A] cartierPower f n :=
  LinearEquiv.ofEq _ _ (by rw [cartierPower, cartierIdeal_unit_mul])

@[simp] theorem cartierPowerTransport_coe (u : Aˣ) (f : A) (n : ℕ)
    (x : cartierPower ((u : A) * f) n) :
    (cartierPowerTransport u f n x : A) = x :=
  rfl

/-- Local power-frame transitions are the actual `n`th powers of the unit.
This supplies the transition law for identifying Cartier graded pieces
with tensor powers of their conormal line. -/
theorem cartierPowerFrame_unit_change (u : Aˣ) (f : A)
    (hf : f ∈ nonZeroDivisors A) (huf : (u : A) * f ∈ nonZeroDivisors A)
    (n : ℕ) (a : A) :
    cartierPowerTransport u f n (cartierPowerFrame ((u : A) * f) huf n a) =
      (u : A) ^ n • cartierPowerFrame f hf n a := by
  apply Subtype.ext
  simp only [cartierPowerTransport_coe, cartierPowerFrame_coe,
    SetLike.val_smul, smul_eq_mul, mul_pow]
  ring

end ArithCoh.Mumford
