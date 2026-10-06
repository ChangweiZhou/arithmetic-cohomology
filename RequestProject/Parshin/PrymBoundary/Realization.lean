module
public import RequestProject.Parshin.PrymBoundary.Packet
public import RequestProject.Parshin.PrymBoundary.Fixed
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundary
variable {R : Type*} [CommRing R]

/-- Construct the integral extension from stable frames and the integral
matrix. The existence of an integral multiplication map is not assumed. -/
def integralComparison {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (source : V ≃ₗ[R] Six R) (target : W ≃ₗ[R] Six R)
    (M : Matrix (Fin 6) (Fin 6) R) : V →ₗ[R] W :=
  target.symm.toLinearMap.comp (M.mulVecLin.comp source.toLinearMap)

theorem integralComparison_coordinates {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (source : V ≃ₗ[R] Six R) (target : W ≃ₗ[R] Six R)
    (M : Matrix (Fin 6) (Fin 6) R) (v : V) :
    target (integralComparison source target M v)=M.mulVec (source v) := by
  simp [integralComparison]

theorem comparison_base_change {S : Type*} [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 6) (Fin 6) R) (v : Six R) :
    f ∘ (M.mulVec v)=(f.mapMatrix M).mulVec (f ∘ v) := by
  ext i
  exact RingHom.map_mulVec f M v i

/-- The supplied generic multiplication formula identifies the constructed
integral map with it after extension of coefficients. -/
theorem generic_extension_agreement {S : Type*} [CommRing S] (f : R →+* S)
    (M : Matrix (Fin 6) (Fin 6) R) (generic : Six S → Six S)
    (hgeneric : ∀ v, generic v=(f.mapMatrix M).mulVec v) (v : Six R) :
    f ∘ (M.mulVec v)=generic (f ∘ v) := by
  rw [hgeneric,comparison_base_change]

theorem extension_unique {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) {mu nu : Six R → Six R}
    (h : ∀ v, f ∘ mu v=f ∘ nu v) : mu=nu := by
  funext v i
  exact hf (congrFun (h v) i)
end ArithCoh.Parshin.PrymBoundary
