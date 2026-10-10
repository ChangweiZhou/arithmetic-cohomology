import RequestProject.Parshin.PicardDirectDeligneSection.LocalOrder
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriContactNormalForm
variable {R : Type*} [CommRing R]
abbrev ContactCoordinates (R : Type*) := (Fin 4 → R) × (R × R)
abbrev ContactResidues (s τ : R) := (R ⧸ Ideal.span {s}) × (R ⧸ Ideal.span {s*τ})
def contactMul (s τ : R) : ContactCoordinates R →ₗ[R] ContactCoordinates R where
  toFun x := (x.1, (s*x.2.1, (s*τ)*x.2.2))
  map_add' x y := by ext <;> simp [mul_add]
  map_smul' a x := by ext <;> simp [mul_assoc,mul_comm,mul_left_comm]
def contactProjection (s τ : R) : ContactCoordinates R →ₗ[R] ContactResidues s τ where
  toFun x := (Ideal.Quotient.mk _ x.2.1, Ideal.Quotient.mk _ x.2.2)
  map_add' x y := by ext <;> simp
  map_smul' a x := by
    apply Prod.ext
    · exact (Ideal.Quotient.mkₐ R (Ideal.span {s})).toLinearMap.map_smul a x.2.1
    · exact (Ideal.Quotient.mkₐ R (Ideal.span {s*τ})).toLinearMap.map_smul a x.2.2
lemma contactProjection_surjective (s τ : R) : Function.Surjective (contactProjection s τ) := by
  intro y
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective y.1
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective y.2
  exact ⟨(0,(a,b)),Prod.ext ha hb⟩
lemma contactProjection_kernel (s τ : R) :
    LinearMap.ker (contactProjection s τ)=LinearMap.range (contactMul s τ) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    have h1 : Ideal.Quotient.mk (Ideal.span {s}) x.2.1=0 := congrArg Prod.fst hx
    have h2 : Ideal.Quotient.mk (Ideal.span {s*τ}) x.2.2=0 := congrArg Prod.snd hx
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h2)
    exact ⟨(x.1,(a,b)),Prod.ext rfl (Prod.ext ha.symm hb.symm)⟩
  · rintro ⟨y,rfl⟩
    apply Prod.ext
    · apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_span_singleton.mpr ⟨y.2.1,rfl⟩
    · apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_span_singleton.mpr ⟨y.2.2,rfl⟩
def contactCokernelEquiv (s τ : R) :
    (ContactCoordinates R ⧸ LinearMap.range (contactMul s τ)) ≃ₗ[R] ContactResidues s τ :=
  (Submodule.quotEquivOfEq _ _ (contactProjection_kernel s τ).symm).trans
    ((contactProjection s τ).quotKerEquivOfSurjective (contactProjection_surjective s τ))
/-- Actual cokernel length of the constructed normal-form map, including
infinite lengths. No geometric Petri-map identification is assumed. -/
theorem contact_cokernel_length (s τ : R)
    (hs : s ∈ nonZeroDivisors R) (ht : τ ∈ nonZeroDivisors R) :
    Module.length R (ContactCoordinates R ⧸ LinearMap.range (contactMul s τ)) =
      2*Ring.ord R s+Ring.ord R τ := by
  rw [(contactCokernelEquiv s τ).length_eq, Module.length_prod]
  change Ring.ord R s + Ring.ord R (s*τ)=_
  rw [Ring.ord_mul R ht]
  simp [two_mul,add_assoc]
end ArithCoh.Parshin.PetriContactNormalForm
