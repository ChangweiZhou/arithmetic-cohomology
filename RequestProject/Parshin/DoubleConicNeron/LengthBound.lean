import RequestProject.Parshin.DoubleConicNeron.CokernelTwoTorsion
import Mathlib.RingTheory.Length

set_option autoImplicit false
namespace ArithCoh.Parshin.DoubleConicNeron

variable {R L E0 Em Ep : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup E0] [Module R E0]
  [AddCommGroup Em] [Module R Em] [AddCommGroup Ep] [Module R Ep]

/-- Surjection from L/2L bounds the actual pullback cokernel length.
The DVR evaluation length(L/2L)=3e is a separate geometric/algebraic input. -/
theorem IntegralQuotientDatum.cokernel_length_le
    (d : IntegralQuotientDatum (R := R) (L := L) (E0 := E0) (Em := Em) (Ep := Ep)) :
    Module.length R (L ⧸ d.imageLattice) ≤
      Module.length R (L ⧸ LinearMap.range ((2:R) • (LinearMap.id : L →ₗ[R] L))) := by
  have hin : LinearMap.range ((2:R) • (LinearMap.id : L →ₗ[R] L)) ≤ d.imageLattice := by
    rintro x ⟨y, rfl⟩
    exact d.two_mem_imageLattice y
  apply Module.length_le_of_surjective (Submodule.factor hin)
  intro q
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective d.imageLattice q
  exact ⟨Submodule.mkQ _ x, rfl⟩

end ArithCoh.Parshin.DoubleConicNeron
