import RequestProject.Parshin.PicardXLH.Presentation
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardFittingBridge
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A section embedding in a genuinely given trivialized rank-one module.
Its trivialization still has to be produced for the geometric Hodge line. -/
def sectionEmbedding (e : L≃ₗ[R]R) (a : R) : R→ₗ[R]L where
  toFun r := e.symm (a*r)
  map_add' := by intros; simp [mul_add]
  map_smul' := by
    intro m x
    rw [←e.symm.map_smul]
    congr 1
    change a*(m*x)=m*(a*x)
    ring

def sectionProjection (e : L≃ₗ[R]R) (a : R) : L→ₗ[R](R⧸Ideal.span {a}) :=
  (Ideal.Quotient.mkₐ R (Ideal.span {a})).toLinearMap.comp e.toLinearMap

lemma projection_surjective (e : L≃ₗ[R]R) (a : R) :
    Function.Surjective (sectionProjection e a) := by
  intro y
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨e.symm x,by simpa [sectionProjection] using hx⟩

lemma projection_kernel (e : L≃ₗ[R]R) (a : R) :
    LinearMap.ker (sectionProjection e a)=LinearMap.range (sectionEmbedding e a) := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hx
    have hm : e x∈Ideal.span {a} := Ideal.Quotient.eq_zero_iff_mem.mp hx
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp hm
    refine ⟨r,?_⟩
    apply e.injective
    simpa [sectionEmbedding,mul_comm] using hr
  · rintro ⟨r,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton'.mpr
    exact ⟨r,by simp [sectionEmbedding,mul_comm]⟩

def sectionCokernelEquiv (e : L≃ₗ[R]R) (a : R) :
    (L⧸LinearMap.range (sectionEmbedding e a))≃ₗ[R](R⧸Ideal.span {a}) :=
  (Submodule.quotEquivOfEq _ _ (projection_kernel e a).symm).trans
    ((sectionProjection e a).quotKerEquivOfSurjective (projection_surjective e a))

theorem unit_section_ideal (u : Rˣ) (s : R) :
    Ideal.span {(u:R)*s^3}=Ideal.span {s^3} :=
  Ideal.span_singleton_mul_left_unit u.isUnit _

/-- Actual quotient transport removes the unit, not just its valuation. -/
def normalizedSectionQuotient (e : L≃ₗ[R]R) (u : Rˣ) (s : R) :
    (L⧸LinearMap.range (sectionEmbedding e ((u:R)*s^3)))≃ₗ[R](R⧸Ideal.span {s^3}) :=
  (sectionCokernelEquiv e ((u:R)*s^3)).trans
    (Ideal.quotientEquivAlgOfEq R (unit_section_ideal u s)).toLinearEquiv
end ArithCoh.Parshin.PicardFittingBridge
