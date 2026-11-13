import FaltingsRRVerticalAmbientDualNormalForm
import RequestProject.SerreLambda.IntegralDualNaturality

/- Canonical quotient/restriction naturality for the
ACTUAL reversed-dual chain map. The only dualHom used below is the accepted
negative-transpose owner, whose components are the literal O_K dual maps. -/
noncomputable section
set_option autoImplicit false
open ArithCoh ArithCoh.SerreLambda ArithCoh.Faltings.ActualRR
open scoped nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction

section QuotientMaps
variable {R M N P Q : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

def actualTorsionFreeMap (f : M →ₗ[R] N) :
    (M ⧸ Submodule.torsion R M) →ₗ[R] N ⧸ Submodule.torsion R N :=
  (Submodule.torsion R M).mapQ (Submodule.torsion R N) f (by
    intro x hx
    obtain ⟨a, ha⟩ := hx
    change (a : R) • x = 0 at ha
    refine ⟨a, ?_⟩
    change (a : R) • f x = 0
    calc
      (a : R) • f x = f ((a : R) • x) := (f.map_smul (a : R) x).symm
      _ = 0 := by rw [ha, map_zero])

@[simp] theorem actualTorsionFreeMap_mk (f : M →ₗ[R] N) (x : M) :
    actualTorsionFreeMap f ((Submodule.torsion R M).mkQ x) =
      (Submodule.torsion R N).mkQ (f x) := rfl

@[simp] theorem actualTorsionFreeMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    actualTorsionFreeMap (g.comp f) =
      (actualTorsionFreeMap g).comp (actualTorsionFreeMap f) := by
  apply Submodule.linearMap_qext
  ext x
  rfl

def actualTorsionFreeEquiv (e : M ≃ₗ[R] N) :
    (M ⧸ Submodule.torsion R M) ≃ₗ[R] N ⧸ Submodule.torsion R N :=
  { actualTorsionFreeMap e.toLinearMap with
    invFun := actualTorsionFreeMap e.symm.toLinearMap
    left_inv := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ x =>
        change (Submodule.torsion R M).mkQ (e.symm (e x)) =
          (Submodule.torsion R M).mkQ x
        exact congrArg (Submodule.torsion R M).mkQ (e.symm_apply_apply x)
    right_inv := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | _ x =>
        change (Submodule.torsion R N).mkQ (e (e.symm x)) =
          (Submodule.torsion R N).mkQ x
        exact congrArg (Submodule.torsion R N).mkQ (e.apply_symm_apply x) }

@[simp] theorem actualTorsionFreeEquiv_mk (e : M ≃ₗ[R] N) (x : M) :
    actualTorsionFreeEquiv e ((Submodule.torsion R M).mkQ x) =
      (Submodule.torsion R N).mkQ (e x) := rfl

/-- Cokernel transport along the ACTUAL commuting arithmetic square. -/
def actualCokernelEquivOfSquare (f : M →ₗ[R] N) (g : P →ₗ[R] Q)
    (eA : M ≃ₗ[R] P) (eB : N ≃ₗ[R] Q)
    (h : ∀ x, eB (f x) = g (eA x)) :
    (N ⧸ LinearMap.range f) ≃ₗ[R] Q ⧸ LinearMap.range g :=
  Submodule.Quotient.equiv _ _ eB (by
    ext y
    constructor
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨eA x, (h x).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨f (eA.symm x), ⟨eA.symm x, rfl⟩, ?_⟩
      change eB (f (eA.symm x)) = g x
      exact (h (eA.symm x)).trans (congrArg g (eA.apply_symm_apply x)))

end QuotientMaps

section FreeDualNaturality
variable {R P0 P1 Q0 Q1 : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q1] [Module.Projective R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} (f : TwoTermHom dP dQ)

/-- Free H1 of the actual reversed dual is dual H0, naturally for f. -/
theorem actualAmbientDualH1Free_naturality :
    (actualAmbientDualH1FreeEquiv dP).toLinearMap.comp
        (actualTorsionFreeMap (dualHom f).H1map) =
      f.H0map.dualMap.comp (actualAmbientDualH1FreeEquiv dQ).toLinearMap := by
  apply Submodule.linearMap_qext
  apply Submodule.linearMap_qext
  ext φ x
  change actualAmbientDualH1FreeEquiv dP
      ((integralH1Torsion (DRR.dualD dP)).mkQ
        ((LinearMap.range (DRR.dualD dP)).mkQ (f.f0.dualMap φ))) x =
    actualAmbientDualH1FreeEquiv dQ
      ((integralH1Torsion (DRR.dualD dQ)).mkQ
        ((LinearMap.range (DRR.dualD dQ)).mkQ φ)) (f.H0map x)
  rw [actualAmbientDualH1FreeEquiv_mk, actualAmbientDualH1FreeEquiv_mk]
  rfl

/-- H0 of the actual reversed dual is dual free H1, naturally for f. -/
theorem actualAmbientDualH0Free_naturality :
    (actualAmbientDualH0FreeEquiv dP).toLinearMap.comp (dualHom f).H0map =
      (actualTorsionFreeMap f.H1map).dualMap.comp
        (actualAmbientDualH0FreeEquiv dQ).toLinearMap := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ := toIntegralH1Free_surjective dP z
  change actualAmbientDualH0FreeEquiv dP ((dualHom f).H0map φ)
      (toIntegralH1Free dP x) =
    actualAmbientDualH0FreeEquiv dQ φ (toIntegralH1Free dQ (f.f1 x))
  rw [actualAmbientDualH0FreeEquiv_apply, actualAmbientDualH0FreeEquiv_apply]
  rfl

end FreeDualNaturality
end ArithCoh.Faltings.RiemannRochConstruction

#print ArithCoh.Faltings.RiemannRochConstruction.actualAmbientDualH1Free_naturality
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualAmbientDualH1Free_naturality
#print ArithCoh.Faltings.RiemannRochConstruction.actualAmbientDualH0Free_naturality
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualAmbientDualH0Free_naturality
