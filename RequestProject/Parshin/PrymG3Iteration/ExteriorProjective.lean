import RequestProject.Parshin.PrymG3Iteration.Projectivity
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Finiteness.Projective

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymG3Iteration

/-- Exterior powers of finite projective modules are projective, proved by
applying exterior maps to an actual splitting into a finite free module. -/
theorem exteriorPower_projective {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (n : ℕ) :
    Module.Projective R (⋀[R]^n M) := by
  obtain ⟨r,f,g,_,_,hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  apply Module.Projective.of_split (exteriorPower.map n g) (exteriorPower.map n f)
  rw [←exteriorPower.map_comp,hfg,exteriorPower.map_id]

/-- The actual exterior modules of the kernel and image are finite
projective over a Dedekind domain, with no global free-frame assumption. -/
theorem kernel_image_exterior_projective {R E F : Type*} [CommRing R] [IsDedekindDomain R]
    [AddCommGroup E] [Module R E] [Module.Finite R E] [Module.IsTorsionFree R E]
    [AddCommGroup F] [Module R F] [Module.IsTorsionFree R F]
    (M : E →ₗ[R] F) (k r : ℕ) :
    Module.Projective R (⋀[R]^k (LinearMap.ker M)) ∧
      Module.Projective R (⋀[R]^r (LinearMap.range M)) := by
  letI := (kernel_image_projective M).1
  letI := (kernel_image_projective M).2
  constructor <;> apply exteriorPower_projective

end ArithCoh.Parshin.PrymG3Iteration
