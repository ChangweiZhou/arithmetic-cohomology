import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardInvariantNormalization
variable {A S : Type*} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
  [Algebra A S] [FaithfulSMul A S] [IsIntegrallyClosed S]

/-- Normality descends along an actual linear retraction of the inclusion.
No averaging, roots of unity, or invertibility of a grading order is used. -/
theorem normal_of_linear_retraction (p : S →ₗ[A] A)
    (hp : ∀ a, p (algebraMap A S a) = a) : IsIntegrallyClosed A := by
  let K := FractionRing A
  let F := FractionRing S
  let g : K →ₐ[A] F := IsFractionRing.liftAlgHom
    (g := Algebra.ofId A F) (by
      change Function.Injective (algebraMap A F)
      rw [IsScalarTower.algebraMap_eq A S F]
      exact (IsFractionRing.injective S F).comp (FaithfulSMul.algebraMap_injective A S))
  apply (isIntegrallyClosed_iff K).mpr
  intro x hx
  have hi : IsIntegral S (g x) := (hx.map g).tower_top
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp
    (inferInstance : IsIntegrallyClosed S) hi
  obtain ⟨a,b,hb,hfrac⟩ := IsFractionRing.div_surjective (A := A) x
  have hbn : algebraMap A K b ≠ 0 :=
    by simpa using (IsFractionRing.injective A K).ne (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  have hmul : algebraMap A K b * x = algebraMap A K a := by
    rw [← hfrac]
    exact mul_div_cancel₀ _ hbn
  have hm := congrArg g hmul
  simp only [map_mul, g.commutes] at hm
  rw [← hy] at hm
  have heq : algebraMap A S b * y = algebraMap A S a := by
    apply IsFractionRing.injective S F
    simpa only [map_mul, IsScalarTower.algebraMap_apply] using hm
  have hproj : b * p y = a := by
    calc
      b * p y = p (b • y) := (p.map_smul b y).symm
      _ = p (algebraMap A S a) := congrArg p (by simpa only [Algebra.smul_def] using heq)
      _ = a := hp a
  refine ⟨p y, ?_⟩
  apply mul_left_cancel₀ hbn
  rw [hmul, ← map_mul, hproj]
end ArithCoh.Parshin.PicardInvariantNormalization
