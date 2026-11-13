import RequestProject.Faltings.OriginalInsertionLastFreeQuotient

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY retained last integral section, on the actual H1/torsion carriers. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped nonZeroDivisors TensorProduct
local macro "lastSplitKernel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastKernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

include hN in
private theorem originalLastAf_finite : Module.Finite (𝓞 K) (originalLastAf C E N) := by
  letI := ArithCoh.ProjectiveFiniteness.arithmeticCurve_Hq_finite C (twistDown E.ι N)
    (ArithCoh.SerreLambda.localFrames_of_locallyRankOne (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN)) 1
  infer_instance

include hN in
private theorem originalLastAf_projective : Module.Projective (𝓞 K) (originalLastAf C E N) := by
  letI := originalLastAf_finite C E N hN
  letI : Module.FinitePresentation (𝓞 K) (originalLastAf C E N) :=
    Module.finitePresentation_of_finite (𝓞 K) _
  exact Module.Flat.projective_of_finitePresentation

/-- The literal last exact row on S, Af and Bf. -/
def originalLastIntegralRow :
    ExactRow (𝓞 K) (originalLastS C E N hN) (originalLastAf C E N) (originalLastBf C N) where
  i := (originalLastS C E N hN).subtype
  q := originalLastFreeArrow C E N
  injective := Subtype.val_injective
  surjective := (lastSplitKernel% originalLastFreeArrow_surjective) C E N hN
  exact := by rw [LinearMap.exact_iff, originalLastFreeArrow_ker, Submodule.range_subtype]

/-- The existing free-row section, transported by the checked original H1 quotient. -/
def originalLastIntegralSection : (originalLastIntegralRow C E N hN).Section := by
  letI := originalLastAf_finite C E N hN
  letI := originalLastAf_projective C E N hN
  let d := originalLastFreeConnecting C E N hN
  let e := originalLastFreeQuotientEquiv C E N hN
  let s := ActualRR.actualFreeRowSection d
  let lift : originalLastBf C N →ₗ[𝓞 K] originalLastAf C E N := s.1.comp e.symm.toLinearMap
  refine ⟨lift, ?_⟩
  refine LinearMap.ext fun (b : originalLastBf C N) => ?_
  change originalLastFreeArrow C E N (s.1 (e.symm b)) = b
  rw [← originalLastFreeQuotientEquiv_projection C E N hN (s.1 (e.symm b))]
  have hs := LinearMap.congr_fun s.2 (e.symm b)
  change ActualRR.toIntegralH1Free d (s.1 (e.symm b)) = e.symm b at hs
  exact (congrArg e hs).trans (e.apply_symm_apply b)

def originalLastIntegralSplit :=
  (originalLastIntegralRow C E N hN).split (originalLastIntegralSection C E N hN)

def originalLastGenericSplit := genericRowSplit (K := K) (originalLastIntegralSplit C E N hN)

#print axioms originalLastIntegralSplit
end ArithCoh.Faltings.RiemannRochConstruction
