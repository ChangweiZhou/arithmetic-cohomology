module

public import RequestProject.Mumford.CartierPowerFrame
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.Dual.Defs

/-! Actual conormal and normal-dual frames of a regular principal ideal. -/

@[expose] public section
noncomputable section

namespace ArithCoh.Mumford.PrincipalConormalFrame

variable {A : Type*} [CommRing A]

abbrev EquationIdeal (f : A) : Ideal A := Ideal.span {f}
abbrev DivisorRing (f : A) := A ⧸ EquationIdeal f

def equationElement (f : A) : EquationIdeal f :=
  ⟨f, Ideal.subset_span (Set.mem_singleton _)⟩

def equationClass (f : A) : (EquationIdeal f).Cotangent :=
  (EquationIdeal f).toCotangent (equationElement f)

/-- Multiplication by the actual equation class in the actual conormal module. -/
def generatorMap (f : A) : DivisorRing f →ₗ[DivisorRing f] (EquationIdeal f).Cotangent :=
  (LinearMap.id : DivisorRing f →ₗ[DivisorRing f] DivisorRing f).smulRight (equationClass f)

@[simp] theorem generatorMap_mk (f a : A) :
    generatorMap f (Ideal.Quotient.mk (EquationIdeal f) a) =
      (EquationIdeal f).toCotangent (a • equationElement f) := by
  rw [generatorMap, LinearMap.smulRight_apply, LinearMap.id_apply, map_smul]
  rfl

theorem generatorMap_surjective (f : A) : Function.Surjective (generatorMap f) := by
  intro c
  obtain ⟨x, rfl⟩ := (EquationIdeal f).toCotangent_surjective c
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp x.2
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  rw [generatorMap_mk]
  congr 1
  exact Subtype.ext ha

theorem generatorMap_zero (f : A) (hf : f ∈ nonZeroDivisors A)
    (q : DivisorRing f) (hq : generatorMap f q = 0) : q = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [generatorMap_mk, Ideal.toCotangent_eq_zero] at hq
  change a * f ∈ (Ideal.span {f} : Ideal A) ^ 2 at hq
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hq
  obtain ⟨b, hb⟩ := hq
  have hmul : (b * f - a) * f = 0 := by
    rw [sub_mul, sub_eq_zero]
    simpa only [pow_two, mul_assoc] using hb
  have hcancel := (mem_nonZeroDivisors_iff.mp hf).2 _ hmul
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton'.mpr ⟨b, sub_eq_zero.mp hcancel⟩

theorem generatorMap_injective (f : A) (hf : f ∈ nonZeroDivisors A) :
    Function.Injective (generatorMap f) := by
  intro q q' h
  apply sub_eq_zero.mp
  apply generatorMap_zero f hf
  rw [map_sub, h, sub_self]

/-- A regular equation gives the conormal frame; freeness is derived. -/
def conormalFrame (f : A) (hf : f ∈ nonZeroDivisors A) :
    DivisorRing f ≃ₗ[DivisorRing f] (EquationIdeal f).Cotangent :=
  LinearEquiv.ofBijective (generatorMap f)
    ⟨generatorMap_injective f hf, generatorMap_surjective f⟩

@[simp] theorem conormalFrame_one (f : A) (hf : f ∈ nonZeroDivisors A) :
    conormalFrame f hf 1 = equationClass f := by
  change (1 : DivisorRing f) • equationClass f = _
  exact one_smul _ _

/-- The actual normal-dual coordinate is evaluation at the actual equation class. -/
def normalFrame (f : A) (hf : f ∈ nonZeroDivisors A) :
    Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent ≃ₗ[DivisorRing f] DivisorRing f :=
  (conormalFrame f hf).dualMap.trans (LinearMap.ringLmapEquivSelf _ _ _)

@[simp] theorem normalFrame_apply (f : A) (hf : f ∈ nonZeroDivisors A)
    (φ : Module.Dual (DivisorRing f) (EquationIdeal f).Cotangent) :
    normalFrame f hf φ = φ (equationClass f) := by
  change φ (conormalFrame f hf 1) = _
  rw [conormalFrame_one]

end ArithCoh.Mumford.PrincipalConormalFrame
