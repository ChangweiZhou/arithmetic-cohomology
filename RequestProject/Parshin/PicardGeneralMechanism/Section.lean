import RequestProject.Parshin.PicardDirectDeligneSection.LocalOrder
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardGeneralMechanism
open PicardDirectDeligneSection
open scoped TensorProduct
variable {R M K : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup K] [Module R K]

/-- General actual tensor-cube section; source section and line map are supplied,
not constructed from a rational class relation. -/
theorem general_section_coefficient (e : M≃ₗ[R]R) (f : K≃ₗ[R]R)
    (j : M →ₗ[R]K) (a b : R) (hj :  ∀ x,f (j x)=a*e x) :
    cubeFrame f (directSection j ((cubeFrame e).symm b))=a^3*b := by
  rw [directSection,cubeMap_coefficient e f j a hj,LinearEquiv.apply_symm_apply]

/-- The integral section order refines to 4I+D on actual local coefficients.
Extended length is used, so no DVR or finiteness premise is hidden. -/
theorem general_section_order (a b d : R)
    (ha : a ∈ nonZeroDivisors R) (hb : b ∈ nonZeroDivisors R)
    (hsection : Ring.ord R b=Ring.ord R a+Ring.ord R d) :
    Ring.ord R (a^3*b)=4*Ring.ord R a+Ring.ord R d := by
  rw [Ring.ord_mul R hb,order_power a ha 3,hsection]
  ring
end ArithCoh.Parshin.PicardGeneralMechanism
