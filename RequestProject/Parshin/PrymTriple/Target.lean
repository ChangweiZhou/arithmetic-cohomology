module
public import RequestProject.Parshin.PrymTriple.Stable
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymTriple
open PrymBoundary
variable {R : Type*} [CommRing R]

def targetFunctional (r : R) : (Fin 6 → R) →ₗ[R] R ⧸ Ideal.span {r^2} :=
  (Ideal.span {r^2}).mkQ.comp (LinearMap.proj 0)

theorem target_image_iff (r : R) (y : Fin 6 → R) :
    (∃ v, (targetFrame r).mulVec v=y) ↔ r^2 ∣ y 0 := by
  constructor
  · rintro ⟨v,rfl⟩; exact ⟨v 0,by simp [targetFrame,Matrix.mulVec_diagonal]⟩
  · rintro ⟨a,ha⟩
    refine ⟨fun i => if i=0 then a else y i,?_⟩
    ext i; by_cases hi : i=0
    · subst i; simpa [targetFrame,Matrix.mulVec_diagonal] using ha.symm
    · simp [targetFrame,Matrix.mulVec_diagonal,hi]

theorem target_kernel (r : R) :
    LinearMap.range (targetFrame r).mulVecLin=LinearMap.ker (targetFunctional r) := by
  ext y
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  change (∃ v, (targetFrame r).mulVec v=y) ↔
    Ideal.Quotient.mk (Ideal.span {r^2}) (y 0)=0
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  exact target_image_iff r y

theorem targetFunctional_surjective (r : R) : Function.Surjective (targetFunctional r) := by
  intro y; obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨fun _ => a,rfl⟩

def targetCokernelEquiv (r : R) :
    ((Fin 6 → R) ⧸ LinearMap.range (targetFrame r).mulVecLin) ≃ₗ[R]
      R ⧸ Ideal.span {r^2} :=
  (Submodule.quotEquivOfEq _ _ (target_kernel r)).trans
    ((targetFunctional r).quotKerEquivOfSurjective (targetFunctional_surjective r))

theorem target_colength [IsDomain R] [IsDiscreteValuationRing R] (r : R) (hr : r≠0) :
    Module.length R ((Fin 6 → R) ⧸ LinearMap.range (targetFrame r).mulVecLin)=
      2*IsDiscreteValuationRing.addVal R r := by
  rw [(targetCokernelEquiv r).length_eq,quotient_length _ (pow_ne_zero 2 hr),
    IsDiscreteValuationRing.addVal_pow]
  simp
end ArithCoh.Parshin.PrymTriple
