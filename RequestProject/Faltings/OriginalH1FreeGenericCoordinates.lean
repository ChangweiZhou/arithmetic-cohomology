import RequestProject.Faltings.OriginalPointNormHaarCoordinates
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY actual H1/torsion coordinates. The generic equivalence is the
literal scalar extension of the original quotient projection. Its basis is the
image of the retained original H1 basis, never a separately chosen free basis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open scoped TensorProduct nonZeroDivisors
local macro "freeH1Coordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

private theorem originalH1TorsionGenericMap_zero :
    ((Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1)).subtype.baseChange K) = 0 := by
  apply LinearMap.ext
  intro x
  change ((Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1)).subtype.baseChange K) x = 0
  induction x using TensorProduct.induction_on with
  | zero => exact LinearMap.map_zero _
  | tmul k t =>
    change k ⊗ₜ[𝓞 K] t.val = 0
    have ht : (1 : K) ⊗ₜ[𝓞 K] t.val = 0 := by
      obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff t.val).mp t.2
      have he := (IsLocalizedModule.eq_iff_exists (𝓞 K)⁰
        (TensorProduct.mk (𝓞 K) K (HR (baseHom C.f) L 1) 1)
        (x₁ := t.val) (x₂ := 0)).mpr ⟨r, by simpa only [smul_zero] using hr⟩
      simpa only [LinearMap.map_zero] using he
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_zero] using
      congrArg (fun y : K ⊗[𝓞 K] HR (baseHom C.f) L 1 => k • y) ht
  | add x y hx hy => simpa only [map_add, hx, hy, add_zero]

/-- The actual original H1 quotient, not a rank-matched equivalence. -/
def originalH1FreeGenericEquiv :
    (K ⊗[𝓞 K] HR (baseHom C.f) L 1) ≃ₗ[K]
      K ⊗[𝓞 K] (HR (baseHom C.f) L 1 ⧸
        Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1)) := by
  let T := Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1)
  have hex : Function.Exact (T.subtype.baseChange K) (T.mkQ.baseChange K) :=
    lTensor_exact K (LinearMap.exact_subtype_mkQ T) T.mkQ_surjective
  have hk : LinearMap.ker (T.mkQ.baseChange K) = ⊥ := by
    rw [LinearMap.exact_iff] at hex
    rw [hex, originalH1TorsionGenericMap_zero C L, LinearMap.range_zero]
  exact LinearEquiv.ofBijective (T.mkQ.baseChange K)
    ⟨LinearMap.ker_eq_bot.mp hk, LinearMap.lTensor_surjective K T.mkQ_surjective⟩

@[simp] theorem originalH1FreeGenericEquiv_tmul
    (k : K) (x : HR (baseHom C.f) L 1) :
    originalH1FreeGenericEquiv C L (k ⊗ₜ[𝓞 K] x) =
      k ⊗ₜ[𝓞 K] (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1)).mkQ x := rfl

/-- The same original coordinates after quotienting H1 by actual torsion. -/
def originalH1FreeGenericBasis :
    Basis (Fin (originalHRRank C L 1)) K
      (K ⊗[𝓞 K] (HR (baseHom C.f) L 1 ⧸
        Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1))) :=
  ((freeH1Coordinates% originalHRBasis) C L hL 1).map (originalH1FreeGenericEquiv C L)

@[simp] theorem originalH1FreeGenericBasis_repr_projection
    (x : K ⊗[𝓞 K] HR (baseHom C.f) L 1) :
    (originalH1FreeGenericBasis C L hL).repr (originalH1FreeGenericEquiv C L x) =
      ((freeH1Coordinates% originalHRBasis) C L hL 1).repr x := by
  change ((freeH1Coordinates% originalHRBasis) C L hL 1).repr
    ((originalH1FreeGenericEquiv C L).symm (originalH1FreeGenericEquiv C L x)) = _
  rw [LinearEquiv.symm_apply_apply]

#print axioms originalH1FreeGenericEquiv_tmul
#print axioms originalH1FreeGenericBasis_repr_projection
end ArithCoh.Faltings.RiemannRochConstruction
