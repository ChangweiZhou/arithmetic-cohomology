module

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# The actual conormal module of a regular hypersurface

The map sends the residue class of `a` to the class of `a * f` in `(f)/(f)^2`.
Its injectivity uses cancellation by the regular equation, not a presumed basis.
This is the affine conormal calculation used for arithmetic-surface adjunction.
-/

@[expose] public section
noncomputable section
namespace ArithCoh.RelativeCanonical

variable {B : Type*} [CommRing B]

abbrev hypersurfaceIdeal (f : B) : Ideal B := Ideal.span {f}

/-- The actual equation class in the actual ideal-square quotient. -/
def equationClass (f : B) : (hypersurfaceIdeal f).Cotangent :=
  (hypersurfaceIdeal f).toCotangent ⟨f, Ideal.subset_span (by simp)⟩

/-- The canonical map from the quotient ring to its conormal module. -/
def hypersurfaceConormalMap (f : B) :
    (B ⧸ hypersurfaceIdeal f) →ₗ[B ⧸ hypersurfaceIdeal f]
      (hypersurfaceIdeal f).Cotangent :=
  LinearMap.toSpanSingleton _ _ (equationClass f)

lemma hypersurfaceConormalMap_surjective (f : B) :
    Function.Surjective (hypersurfaceConormalMap f) := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp x.property
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  change a • equationClass f = (hypersurfaceIdeal f).toCotangent x
  rw [equationClass, ← map_smul]
  congr 1
  exact Subtype.ext ha

lemma hypersurfaceConormalMap_injective (f : B)
    (hf : ∀ a b : B, a * f = b * f → a = b) :
    Function.Injective (hypersurfaceConormalMap f) := by
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hzero : a • equationClass f = 0 := hx
  rw [equationClass, ← map_smul, Ideal.toCotangent_eq_zero] at hzero
  change a * f ∈ (hypersurfaceIdeal f)^2 at hzero
  rw [pow_two, hypersurfaceIdeal, Ideal.span_singleton_mul_span_singleton] at hzero
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hzero
  have ha : a = b * f := hf a (b*f) (by simpa [mul_assoc] using hb.symm)
  change Ideal.Quotient.mk _ a = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton'.mpr ⟨b, ha.symm⟩

/-- A regular hypersurface has a genuinely free rank-one conormal module. -/
def hypersurfaceConormalEquiv (f : B)
    (hf : ∀ a b : B, a * f = b * f → a = b) :
    (B ⧸ hypersurfaceIdeal f) ≃ₗ[B ⧸ hypersurfaceIdeal f]
      (hypersurfaceIdeal f).Cotangent :=
  LinearEquiv.ofBijective (hypersurfaceConormalMap f)
    ⟨hypersurfaceConormalMap_injective f hf, hypersurfaceConormalMap_surjective f⟩

@[simp] theorem hypersurfaceConormalEquiv_one (f : B)
    (hf : ∀ a b : B, a * f = b * f → a = b) :
    hypersurfaceConormalEquiv f hf 1 = equationClass f := by
  change (1 : B ⧸ hypersurfaceIdeal f) • equationClass f = equationClass f
  exact one_smul _ _

end ArithCoh.RelativeCanonical
