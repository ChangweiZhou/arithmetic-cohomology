import FaltingsRRActualResiduePointIntrinsic

/-! Whole actual point residue functional is independent of ALL original
frames. Immediate consumer: frame independence of the genuine Green residue
point-core norm and SAME-e/native determinant metric identification. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] coordinateAlgebra RestrictScalars.moduleOrig
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance residuePointFrameGenericField : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance residuePointFrameRightAlgebra : Algebra Γ(E.D,⊤) (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  Algebra.TensorProduct.rightAlgebra
variable (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)
  (k l : actualResidueFrameIndex C)
  (V V' : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hk : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hl : C.embedding ⁻¹ᵁ V'.1 ≤ actualResidueFrameOpen C E l)
  (hjk : V.1 ≤ C.regularImmersion.U k.1) (hjl : V'.1 ≤ C.regularImmersion.U l.1)
  (hak : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  (hal : V'.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension l.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V'.1)]

/-- Equality of WHOLE genuine point-fibre residue maps. The nonzero original
section is PRODUCED by invertibility;agreement comes from original global
residue covariance,not a supplied fibre/scalar/frame comparison. -/
theorem actualHorizontalResiduePointTraceLinear_independent :
    actualHorizontalResiduePointTraceLinear C E σ i k V hk hjk hak =
      actualHorizontalResiduePointTraceLinear C E σ i l V' hl hjl hal := by
  letI : Algebra K ℂ := σ.toAlgebra
  let B := Γ(E.D,⊤)
  let W := Γ(actualHorizontalResidueRestriction C E,⊤)
  haveI := actualHorizontalResidueSections_invertible C E
  haveI : Module.Invertible B W := Module.Invertible.congr
    (rsLinearEquiv (𝓞 K) B W)
  have hsection : ∃ s : W,s ≠ 0 := by
    by_contra! h
    have h10 : (1 : B) = 0 := eq_of_smul_eq_smul (M := B) (α := W) (fun s => by simp [h s])
    exact one_ne_zero h10
  obtain ⟨s,hs⟩ := hsection
  have hρ : actualHorizontalGlobalJacobianResidue C E k V hk hjk hak s ≠ 0 := by
    intro hz
    apply hs
    apply actualHorizontalGlobalJacobianResidue_injective C E k V hk hjk hak
    exact hz.trans (actualHorizontalGlobalJacobianResidueLinear C E k V hk hjk hak).map_zero.symm
  let v := actualHorizontalResidueGlobalPointSection C E σ i s
  let r := actualHorizontalResiduePointTraceLinear C E σ i k V hk hjk hak
  let r' := actualHorizontalResiduePointTraceLinear C E σ i l V' hl hjl hal
  have hrv : r v ≠ 0 := by
    rw [actualHorizontalResiduePointTraceLinear_global]
    exact (map_ne_zero (actualHorizontalResidueSupportEmbedding C E σ i).toRingHom).mpr hρ
  have heq : r v = r' v := by
    rw [actualHorizontalResiduePointTraceLinear_global,actualHorizontalResiduePointTraceLinear_global,
      actualHorizontalGlobalJacobianResidue_independent C E k l V V' hk hl hjk hjl hak hal s]
  let A := actualHorizontalResiduePointFibreCoordinate C E k V hk σ i
  have hAv : A v ≠ 0 := by
    intro hz
    apply hrv
    change (actualHorizontalResidueOpenPointEvaluation C E σ i ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
      (actualHorizontalResidueJacobian C E k V hk hjk hak))⁻¹ * A v = 0
    rw [hz,mul_zero]
  ext u
  have hu : u = (A u / A v) • v := by
    apply A.injective
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hAv]
  change r u = r' u
  rw [hu,map_smul,map_smul,heq]
end ArithCoh.Faltings.RiemannRochConstruction
