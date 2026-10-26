import RequestProject.DRR.Divisor.SheafLinearH0ExactLESCompatible
import RequestProject.Faltings.OriginalInsertionMiddleMixedImage
import RequestProject.DRR.Divisor.SupportedQuotientH1

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! CHECKED COMPONENT SOURCE. The last integral image row of the original
insertion, retaining the actual H1 torsion quotients. The row section is the
existing actualFreeRowSection of the original connecting map followed by
H1/torsion, transported only through the canonical original H1 quotient map.
No volume, determinant or isometry equation is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped nonZeroDivisors TensorProduct
local macro "lastMiddleDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "lastMiddleActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- Literally the original degree-one inclusion, with the checked sequence owner. -/
def originalLastH1Arrow : HR (baseHom C.f) (twistDown E.ι N) 1 →ₗ[𝓞 K]
    HR (baseHom C.f) N 1 :=
  H'mapR (baseAction (baseHom C.f) (twistDown E.ι N))
    (baseAction (baseHom C.f) N)
    ((lastMiddleDiagnostic% originalInsertionAbelianSequence) C E N).f
    ((lastMiddleActual% actualMiddleInclusion_comm) C E N) 1 ⊤

private theorem originalLastH1_exact :
    Function.Exact ((lastMiddleActual% actualMiddleConnecting) C E N hN)
      (originalLastH1Arrow C E N) :=
  LinearMap.exact_iff.mpr
    (range_extConnR_eq_ker_H'mapR_f
      ((lastMiddleActual% actualMiddleSequence_exact) C E N hN) _ _ _
      ((lastMiddleActual% actualMiddleInclusion_comm) C E N)
      ((lastMiddleDiagnostic% originalInsertionRestriction_comm) C E N) ⊤ 0).symm

include hN in
private theorem originalLastH1_surjective : Function.Surjective (originalLastH1Arrow C E N) := by
  letI : Subsingleton (HR (baseHom C.f) (restrictQuot E.ι N) 1) :=
    restrictQuot_H1_subsingleton E.ι N hN
  have hex : Function.Exact (originalLastH1Arrow C E N)
      ((lastMiddleDiagnostic% originalInsertionRestriction) C E N 1) :=
    LinearMap.exact_iff.mpr
      (range_H'mapR_f_eq_ker_H'mapR_g
        ((lastMiddleActual% actualMiddleSequence_exact) C E N hN) _ _ _
        ((lastMiddleActual% actualMiddleInclusion_comm) C E N)
        ((lastMiddleDiagnostic% originalInsertionRestriction_comm) C E N) 1 ⊤).symm
  intro b
  exact (hex b).mp (Subsingleton.elim _ _)

abbrev originalLastTorA := Submodule.torsion (𝓞 K) (HR (baseHom C.f) (twistDown E.ι N) 1)
abbrev originalLastTorB := Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 1)
abbrev originalLastAf := HR (baseHom C.f) (twistDown E.ι N) 1 ⧸ originalLastTorA C E N
abbrev originalLastBf := HR (baseHom C.f) N 1 ⧸ originalLastTorB C N

def originalLastFreeConnecting : HR (baseHom C.f) (restrictQuot E.ι N) 0 →ₗ[𝓞 K]
    originalLastAf C E N :=
  (originalLastTorA C E N).mkQ ∘ₗ ((lastMiddleActual% actualMiddleConnecting) C E N hN)

abbrev originalLastS := ActualRR.saturatedBoundaries (originalLastFreeConnecting C E N hN)

/-- The induced map is the original H1 arrow modulo its actual torsion. -/
def originalLastFreeArrow : originalLastAf C E N →ₗ[𝓞 K] originalLastBf C N :=
  (originalLastTorA C E N).liftQ
    ((originalLastTorB C N).mkQ ∘ₗ originalLastH1Arrow C E N) (by
      intro a ha
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff a).mp ha
      change (r : 𝓞 K) • a = 0 at hr
      apply (Submodule.mem_torsion_iff _).mpr
      refine ⟨r, ?_⟩
      change (r : 𝓞 K) • originalLastH1Arrow C E N a = 0
      rw [← map_smul, hr, map_zero])

@[simp] theorem originalLastFreeArrow_mk (a : HR (baseHom C.f) (twistDown E.ι N) 1) :
    originalLastFreeArrow C E N ((originalLastTorA C E N).mkQ a) =
      (originalLastTorB C N).mkQ (originalLastH1Arrow C E N a) := rfl

include hN in
private theorem originalLastFreeArrow_surjective : Function.Surjective (originalLastFreeArrow C E N) := by
  intro b
  obtain ⟨b, rfl⟩ := (originalLastTorB C N).mkQ_surjective b
  obtain ⟨a, rfl⟩ := originalLastH1_surjective C E N hN b
  exact ⟨(originalLastTorA C E N).mkQ a, rfl⟩

private theorem originalLastFreeArrow_connecting (q : HR (baseHom C.f) (restrictQuot E.ι N) 0) :
    originalLastFreeArrow C E N (originalLastFreeConnecting C E N hN q) = 0 := by
  change (originalLastTorB C N).mkQ
    (originalLastH1Arrow C E N ((lastMiddleActual% actualMiddleConnecting) C E N hN q)) = 0
  rw [(originalLastH1_exact C E N hN).apply_apply_eq_zero, map_zero]

/-- The kernel is the saturation in the SAME Af carrier. No independent
volume form or image-lattice identification enters this equality. -/
theorem originalLastFreeArrow_ker :
    LinearMap.ker (originalLastFreeArrow C E N) = originalLastS C E N hN := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := (originalLastTorA C E N).mkQ_surjective x
    change (originalLastTorB C N).mkQ (originalLastH1Arrow C E N a) = 0 at hx
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff _).mp
      ((Submodule.Quotient.mk_eq_zero _).mp hx)
    have hz : originalLastH1Arrow C E N ((r : 𝓞 K) • a) = 0 := by
      rw [map_smul]
      exact hr
    obtain ⟨q, hq⟩ := (originalLastH1_exact C E N hN _).mp hz
    apply (ActualRR.mem_saturatedBoundaries _ _).mpr
    refine ⟨r, q, ?_⟩
    change (originalLastTorA C E N).mkQ
      ((lastMiddleActual% actualMiddleConnecting) C E N hN q) = _
    rw [hq, map_smul]
  · intro hx
    obtain ⟨r, q, hq⟩ := (ActualRR.mem_saturatedBoundaries _ _).mp hx
    have ht : originalLastFreeArrow C E N x ∈
        Submodule.torsion (𝓞 K) (originalLastBf C N) := by
      apply (Submodule.mem_torsion_iff _).mpr
      refine ⟨r, ?_⟩
      change (r : 𝓞 K) • originalLastFreeArrow C E N x = 0
      rw [← map_smul, ← hq]
      exact originalLastFreeArrow_connecting C E N hN q
    rw [Submodule.QuotientTorsion.torsion_eq_bot] at ht
    exact ht

/-- The canonical actual quotient Af/S is the original upper H1 modulo torsion. -/
def originalLastSQuotientEquiv :
    (originalLastAf C E N ⧸ originalLastS C E N hN) ≃ₗ[𝓞 K] originalLastBf C N :=
  (Submodule.quotEquivOfEq _ _ (originalLastFreeArrow_ker C E N hN).symm).trans
    ((originalLastFreeArrow C E N).quotKerEquivOfSurjective
      (originalLastFreeArrow_surjective C E N hN))

#print axioms originalLastFreeArrow_ker
#print axioms originalLastSQuotientEquiv

end ArithCoh.Faltings.RiemannRochConstruction
