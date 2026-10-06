module
public import RequestProject.Parshin.PrymBoundary.Quotient
public import RequestProject.Parshin.PrymBoundary.Local
public import Mathlib.RingTheory.OrderOfVanishing
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundary
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
open IsDiscreteValuationRing

theorem order_of_unit (u : R) (hu : IsUnit u) : Ring.ord R u=0 := by
  have he : Ideal.span {u}=(⊤ : Ideal R) := Ideal.eq_top_of_isUnit_mem (Ideal.span {u})
    (Ideal.subset_span (by simp)) hu
  simp [Ring.ord,he,Submodule.Quotient.subsingleton_iff]

theorem uniformizer_order (p : R) (hp : Irreducible p) : Ring.ord R p=1 := by
  rw [Ring.ord,←hp.maximalIdeal_eq]
  apply Module.length_eq_one_iff.mpr
  apply isSimpleModule_iff_isCoatom.mpr
  exact (IsLocalRing.maximalIdeal.isMaximal R).out

theorem power_order (p : R) (hp : Irreducible p) (n : ℕ) : Ring.ord R (p^n)=n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Ring.ord_mul R (mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero),ih,uniformizer_order p hp]
    simp

/-- The length/valuation equality is proved from uniformizers and
exact-sequence additivity of length, not supplied as the final result. -/
theorem quotient_length (t : R) (ht : t ≠ 0) :
    Module.length R (R ⧸ Ideal.span {t})=addVal R t := by
  obtain ⟨p,hp⟩ := exists_irreducible R
  obtain ⟨n,u,he⟩ := eq_unit_mul_pow_irreducible ht hp
  rw [he,addVal_def' u hp n]
  change Ring.ord R ((u:R)*p^n)=(n:ℕ∞)
  rw [Ring.ord_mul R (mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hp.ne_zero)),
    order_of_unit _ u.isUnit,power_order p hp,zero_add]
end ArithCoh.Parshin.PrymBoundary
