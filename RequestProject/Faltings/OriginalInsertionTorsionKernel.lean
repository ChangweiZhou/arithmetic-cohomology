import RequestProject.Faltings.OriginalInsertionLastKernel
import RequestProject.Faltings.ActualArithmeticChiBoundaryIndex
import Mathlib.LinearAlgebra.Quotient.Card

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! Exact bisection at the original torsion map and its kernel.
This prefix does not assert the remaining torsion cokernel or cardinal cancellation. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
open scoped nonZeroDivisors TensorProduct
local macro "indicesMiddleDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "indicesMiddleActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "indicesLast%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastKernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
private abbrev originalInsertionJ := LinearMap.range
  ((indicesMiddleDiagnostic% originalInsertionRestriction) C E N 0)
private abbrev originalInsertionK := ActualRR.integralH1
  ((indicesMiddleDiagnostic% originalInsertionRestriction) C E N 0)

/-- The actual H1 map restricted to its original torsion carriers. -/
private def originalInsertionTorArrow :
    originalLastTorA C E N →ₗ[𝓞 K] originalLastTorB C N :=
  ((originalLastH1Arrow C E N) ∘ₗ
    (originalLastTorA C E N).subtype).codRestrict _ (by
      intro a
      obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp a.2
      change (r : 𝓞 K) • a.val = 0 at hr
      apply (Submodule.mem_torsion_iff _).mpr
      refine ⟨r, ?_⟩
      change (r : 𝓞 K) • originalLastH1Arrow C E N a = 0
      rw [← map_smul, hr, map_zero])

/-- Q/J is identified with the actual kernel in H1, through the original δ. -/
private def originalInsertionKEquiv : originalInsertionK C E N ≃ₗ[𝓞 K]
    LinearMap.ker (originalLastH1Arrow C E N) := by
  let d := (((indicesMiddleActual% actualMiddleConnecting) C E N hN)).codRestrict
    (LinearMap.ker (originalLastH1Arrow C E N)) (by
      intro q
      exact (((indicesLast% originalLastH1_exact) C E N hN)).apply_apply_eq_zero q)
  have hd : Function.Surjective d := by
    intro a
    obtain ⟨q, hq⟩ :=
      (((indicesLast% originalLastH1_exact) C E N hN) a).mp a.2
    exact ⟨q, Subtype.ext hq⟩
  have hk : LinearMap.ker d = originalInsertionJ C E N := by
    ext q
    change d q = 0 ↔ q ∈ LinearMap.range (((indicesMiddleDiagnostic% originalInsertionRestriction) C E N 0))
    rw [Subtype.ext_iff]
    exact ((indicesMiddleActual% actualMiddle_restriction_connecting_exact) C E N hN) q
  change (_ ⧸ originalInsertionJ C E N) ≃ₗ[𝓞 K] _
  rw [← hk]
  exact d.quotKerEquivOfSurjective hd

/-- The actual torsion-kernel map, with its carrier normalization separate
from the inverse-image witness so elaboration does not unfold a large local map. -/
private def originalInsertionTorKMap :
    Submodule.torsion (𝓞 K) (originalInsertionK C E N) →ₗ[𝓞 K]
      LinearMap.ker (originalInsertionTorArrow C E N) := by
  let e := originalInsertionKEquiv C E N hN
  exact
    { toFun := fun x => ⟨⟨(e x : HR (baseHom C.f) (twistDown E.ι N) 1), by
        obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp x.2
        change (r : 𝓞 K) • x.val = 0 at hr
        apply (Submodule.mem_torsion_iff _).mpr
        refine ⟨r, ?_⟩
        have he := congrArg (fun y => (e y).val) hr
        simpa only [LinearEquiv.map_smul, LinearEquiv.map_zero,
          Submodule.coe_smul, Submodule.coe_zero] using he⟩, by
        apply Subtype.ext
        exact (e x).2⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Subtype.ext
        change (e (x.val + y.val)).val = (e x.val).val + (e y.val).val
        exact congrArg (fun z : LinearMap.ker (originalLastH1Arrow C E N) => z.val)
          (e.map_add x.val y.val)
      map_smul' := by
        intro r x
        apply Subtype.ext
        apply Subtype.ext
        change (e (r • x.val)).val = r • (e x.val).val
        exact congrArg (fun z : LinearMap.ker (originalLastH1Arrow C E N) => z.val)
          (e.map_smul r x.val) }

private theorem originalInsertionTorKMap_val
    (x : Submodule.torsion (𝓞 K) (originalInsertionK C E N)) :
    (originalInsertionTorKMap C E N hN x).val.val =
      (originalInsertionKEquiv C E N hN x.val).val := rfl

private theorem originalInsertionTorKMap_injective :
    Function.Injective (originalInsertionTorKMap C E N hN) := by
  intro x y h
  apply Subtype.ext
  apply (originalInsertionKEquiv C E N hN).injective
  apply Subtype.ext
  have hv := congrArg
    (fun z : LinearMap.ker (originalInsertionTorArrow C E N) => z.val.val) h
  simpa only [originalInsertionTorKMap_val] using hv

private theorem originalInsertionTorKMap_surjective :
    Function.Surjective (originalInsertionTorKMap C E N hN) := by
  let e := originalInsertionKEquiv C E N hN
  intro a
  let a' : LinearMap.ker (originalLastH1Arrow C E N) :=
    ⟨a.val.val, congrArg Subtype.val a.2⟩
  have ht : e.symm a' ∈ Submodule.torsion (𝓞 K) (originalInsertionK C E N) := by
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp a.val.2
    change (r : 𝓞 K) • a.val.val = 0 at hr
    apply (Submodule.mem_torsion_iff _).mpr
    refine ⟨r, ?_⟩
    change (r : 𝓞 K) • e.symm a' = 0
    apply e.injective
    rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.map_zero]
    exact Subtype.ext hr
  let x : Submodule.torsion (𝓞 K) (originalInsertionK C E N) := ⟨e.symm a', ht⟩
  refine ⟨x, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change (originalInsertionTorKMap C E N hN x).val.val = a.val.val
  rw [originalInsertionTorKMap_val]
  change (e (e.symm a')).val = a'.val
  exact congrArg (fun z : LinearMap.ker (originalLastH1Arrow C E N) => z.val)
    (e.apply_symm_apply a')

/-- Torsion in Q/J is the kernel of the original map on H1 torsion. -/
private def originalInsertionTorKEquiv :
    Submodule.torsion (𝓞 K) (originalInsertionK C E N) ≃ₗ[𝓞 K]
      LinearMap.ker (originalInsertionTorArrow C E N) :=
  LinearEquiv.ofBijective (originalInsertionTorKMap C E N hN)
    ⟨originalInsertionTorKMap_injective C E N hN,
      originalInsertionTorKMap_surjective C E N hN⟩

#print axioms originalInsertionTorArrow
#print axioms originalInsertionKEquiv
#print axioms originalInsertionTorKEquiv
end ArithCoh.Faltings.RiemannRochConstruction
