import RequestProject.Faltings.OriginalInsertionTorsionKernel
import RequestProject.Faltings.ActualArithmeticChiBoundaryIndex
import Mathlib.LinearAlgebra.Quotient.Card

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY actual finite-index cancellation. These are the original
insertion torsion maps, now attached to the retained middle/last map owners.
The two H1 torsion orders are kept. No Haar or index identity is supplied. -/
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
local macro "indicesKernel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionTorsionKernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
private abbrev originalInsertionV :=
  LinearMap.range (originalLastFreeConnecting C E N hN)
private abbrev originalInsertionS :=
  ActualRR.saturatedBoundaries (originalLastFreeConnecting C E N hN)
private abbrev originalInsertionHbar :=
  originalLastAf C E N ⧸ originalInsertionV C E N hN

private instance originalInsertionHbar_addCommGroup :
    AddCommGroup (originalInsertionHbar C E N hN) :=
  @Submodule.Quotient.addCommGroup (𝓞 K) (originalLastAf C E N)
    inferInstance inferInstance inferInstance (originalInsertionV C E N hN)

private instance originalInsertionHbar_addCommMonoid :
    AddCommMonoid (originalInsertionHbar C E N hN) :=
  (originalInsertionHbar_addCommGroup C E N hN).toAddCommMonoid

private instance originalInsertionHbar_module :
    Module (𝓞 K) (originalInsertionHbar C E N hN) :=
  @Submodule.Quotient.module (𝓞 K) (originalLastAf C E N)
    inferInstance inferInstance inferInstance (originalInsertionV C E N hN)

/-- The literal map from lower H1 to the second image quotient. -/
private def originalInsertionToHbar :
    HR (baseHom C.f) (twistDown E.ι N) 1 →ₗ[𝓞 K] originalInsertionHbar C E N hN :=
  (originalInsertionV C E N hN).mkQ ∘ₗ (originalLastTorA C E N).mkQ

include hN in
private theorem originalInsertionToHbar_kills_kernel :
    LinearMap.ker (originalLastH1Arrow C E N) ≤
      LinearMap.ker (originalInsertionToHbar C E N hN) := by
  intro a ha
  obtain ⟨q, hq⟩ := (((indicesLast% originalLastH1_exact) C E N hN) a).mp ha
  rw [← hq]
  change (Submodule.Quotient.mk
    (originalLastFreeConnecting C E N hN q) : originalInsertionHbar C E N hN) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨q, rfl⟩

/-- Surjection H1up → Af/V, factored through the original full H1 map.
Its kernel will be the actual image of Tor(H1low), not all Tor(H1up). -/
private def originalInsertionHbarProjection :
    HR (baseHom C.f) N 1 →ₗ[𝓞 K] originalInsertionHbar C E N hN :=
  ((LinearMap.ker (originalLastH1Arrow C E N)).liftQ
      (originalInsertionToHbar C E N hN)
      (originalInsertionToHbar_kills_kernel C E N hN)) ∘ₗ
    ((originalLastH1Arrow C E N).quotKerEquivOfSurjective
      (((indicesLast% originalLastH1_surjective) C E N hN))).symm.toLinearMap

private theorem originalInsertionHbarProjection_inclusion
    (a : HR (baseHom C.f) (twistDown E.ι N) 1) :
    originalInsertionHbarProjection C E N hN (originalLastH1Arrow C E N a) =
      originalInsertionToHbar C E N hN a := by
  simp only [originalInsertionHbarProjection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

private theorem originalInsertionHbarProjection_surjective :
    Function.Surjective (originalInsertionHbarProjection C E N hN) := by
  intro x
  obtain ⟨v, rfl⟩ := (originalInsertionV C E N hN).mkQ_surjective x
  obtain ⟨a, rfl⟩ := (originalLastTorA C E N).mkQ_surjective v
  exact ⟨originalLastH1Arrow C E N a,
    originalInsertionHbarProjection_inclusion C E N hN a⟩

private theorem originalInsertionHbarProjection_kernel
    (b : HR (baseHom C.f) N 1) :
    originalInsertionHbarProjection C E N hN b = 0 ↔
      ∃ a : originalLastTorA C E N, originalLastH1Arrow C E N a = b := by
  obtain ⟨x, rfl⟩ := ((indicesLast% originalLastH1_surjective) C E N hN) b
  rw [originalInsertionHbarProjection_inclusion]
  constructor
  · intro hx
    have hv : (originalLastTorA C E N).mkQ x ∈ originalInsertionV C E N hN :=
      (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨q, hq⟩ := hv
    have ha : x - ((indicesMiddleActual% actualMiddleConnecting) C E N hN) q ∈
        originalLastTorA C E N := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (originalLastTorA C E N).mkQ (x - ((indicesMiddleActual% actualMiddleConnecting) C E N hN) q) = 0
      rw [map_sub]
      change (originalLastTorA C E N).mkQ x -
        originalLastFreeConnecting C E N hN q = 0
      rw [hq, sub_self]
    refine ⟨⟨x - ((indicesMiddleActual% actualMiddleConnecting) C E N hN) q, ha⟩, ?_⟩
    rw [map_sub, (((indicesLast% originalLastH1_exact) C E N hN)).apply_apply_eq_zero,
      sub_zero]
  · rintro ⟨a, ha⟩
    rw [← originalInsertionHbarProjection_inclusion, ← ha,
      originalInsertionHbarProjection_inclusion]
    change (originalInsertionV C E N hN).mkQ ((originalLastTorA C E N).mkQ a) = 0
    have ha0 : (originalLastTorA C E N).mkQ (a : HR (baseHom C.f) (twistDown E.ι N) 1) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr a.2
    rw [ha0]
    exact (originalInsertionV C E N hN).mkQ.map_zero

/-- Restrict the preceding literal quotient projection to original torsion. -/
private def originalInsertionTorProjection :
    originalLastTorB C N →ₗ[𝓞 K]
      Submodule.torsion (𝓞 K) (originalInsertionHbar C E N hN) :=
  ((originalInsertionHbarProjection C E N hN) ∘ₗ
    (originalLastTorB C N).subtype).codRestrict _ (by
      intro b
      obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp b.2
      apply (Submodule.mem_torsion_iff _).mpr
      refine ⟨r, ?_⟩
      simpa only [Submonoid.smul_def, map_smul, map_zero] using
        congrArg (originalInsertionHbarProjection C E N hN) hr)

/-- Torsion lifts because the kernel of the full quotient map is itself
an image of actual torsion. Multiplying the two actual annihilators proves
this, so no saturation or cardinality equality is assumed. -/
private theorem originalInsertionTorProjection_surjective :
    Function.Surjective (originalInsertionTorProjection C E N hN) := by
  intro y
  obtain ⟨b, hb⟩ := originalInsertionHbarProjection_surjective C E N hN y
  obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp y.2
  change (r : 𝓞 K) • y.val = 0 at hr
  have hz : originalInsertionHbarProjection C E N hN ((r : 𝓞 K) • b) = 0 := by
    rw [map_smul, hb]
    exact hr
  obtain ⟨a, ha⟩ := (originalInsertionHbarProjection_kernel C E N hN _).mp hz
  obtain ⟨s, hs⟩ := (Submodule.mem_torsion_iff _).mp a.2
  change (s : 𝓞 K) • a.val = 0 at hs
  have ht : b ∈ originalLastTorB C N := by
    apply (Submodule.mem_torsion_iff _).mpr
    refine ⟨s * r, ?_⟩
    change ((s : 𝓞 K) * (r : 𝓞 K)) • b = 0
    rw [mul_smul, ← ha, ← map_smul, hs, map_zero]
  exact ⟨⟨b, ht⟩, Subtype.ext hb⟩

private theorem originalInsertionTorProjection_ker :
    LinearMap.ker (originalInsertionTorProjection C E N hN) =
      LinearMap.range ((indicesKernel% originalInsertionTorArrow) C E N) := by
  ext b
  change originalInsertionTorProjection C E N hN b = 0 ↔ _
  rw [Subtype.ext_iff]
  change originalInsertionHbarProjection C E N hN b = 0 ↔ _
  rw [originalInsertionHbarProjection_kernel]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, congrArg Subtype.val ha⟩

-- Exact source, intermediate and target structures for the actual quotient
-- equivalence. These are the original quotient/submodule operations.
private instance originalInsertionTorCokerAdd :
    AddCommMonoid (originalLastTorB C N ⧸
      LinearMap.range ((indicesKernel% originalInsertionTorArrow) C E N)) :=
  (@Submodule.Quotient.addCommGroup (𝓞 K) (originalLastTorB C N)
    inferInstance inferInstance inferInstance
      (LinearMap.range ((indicesKernel% originalInsertionTorArrow) C E N))).toAddCommMonoid

private instance originalInsertionTorCokerModule :
    @Module (𝓞 K) (originalLastTorB C N ⧸
      LinearMap.range ((indicesKernel% originalInsertionTorArrow) C E N))
      inferInstance (originalInsertionTorCokerAdd C E N) :=
  @Submodule.Quotient.module (𝓞 K) (originalLastTorB C N)
    inferInstance inferInstance inferInstance
      (LinearMap.range ((indicesKernel% originalInsertionTorArrow) C E N))

private instance originalInsertionTorKerQuotAdd :
    AddCommMonoid (originalLastTorB C N ⧸
      LinearMap.ker (originalInsertionTorProjection C E N hN)) :=
  (@Submodule.Quotient.addCommGroup (𝓞 K) (originalLastTorB C N)
    inferInstance inferInstance inferInstance
      (LinearMap.ker (originalInsertionTorProjection C E N hN))).toAddCommMonoid

private instance originalInsertionTorKerQuotModule :
    @Module (𝓞 K) (originalLastTorB C N ⧸
      LinearMap.ker (originalInsertionTorProjection C E N hN))
      inferInstance (originalInsertionTorKerQuotAdd C E N hN) :=
  @Submodule.Quotient.module (𝓞 K) (originalLastTorB C N)
    inferInstance inferInstance inferInstance
      (LinearMap.ker (originalInsertionTorProjection C E N hN))

private instance originalInsertionTorHbarAdd :
    AddCommMonoid (Submodule.torsion (𝓞 K) (originalInsertionHbar C E N hN)) :=
  @Submodule.addCommMonoid (𝓞 K) (originalInsertionHbar C E N hN)
    inferInstance (originalInsertionHbar_addCommMonoid C E N hN)
    (originalInsertionHbar_module C E N hN) (Submodule.torsion (𝓞 K) _)

private instance originalInsertionTorHbarModule :
    @Module (𝓞 K) (Submodule.torsion (𝓞 K) (originalInsertionHbar C E N hN))
      inferInstance (originalInsertionTorHbarAdd C E N hN) :=
  @Submodule.module (𝓞 K) (originalInsertionHbar C E N hN)
    inferInstance (originalInsertionHbar_addCommMonoid C E N hN)
    (originalInsertionHbar_module C E N hN) (Submodule.torsion (𝓞 K) _)

/-- The second boundary torsion is exactly the cokernel of the original
map between H1 torsion groups. -/
private def originalInsertionTorCokernelEquiv :
    (originalLastTorB C N ⧸ LinearMap.range ((indicesKernel% originalInsertionTorArrow) C E N)) ≃ₗ[𝓞 K]
      ActualRR.integralH1Torsion (originalLastFreeConnecting C E N hN) := by
  exact (Submodule.quotEquivOfEq _ _
    (originalInsertionTorProjection_ker C E N hN).symm).trans
      ((originalInsertionTorProjection C E N hN).quotKerEquivOfSurjective
        (originalInsertionTorProjection_surjective C E N hN))


#print axioms originalInsertionTorCokernelEquiv
end ArithCoh.Faltings.RiemannRochConstruction
