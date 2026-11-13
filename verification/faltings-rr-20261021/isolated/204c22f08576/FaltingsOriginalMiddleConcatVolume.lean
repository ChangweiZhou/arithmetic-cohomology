import RequestProject.Faltings.OriginalInsertionMiddleMixedImage
import Mathlib.MeasureTheory.Constructions.Pi

/-! SOURCE CANDIDATE: volume preservation of the literal original middle-row
ordered concatenation. No norm, volume-compatibility, or finiteness premise is
supplied. The actual quotient instances and the checked split's rank equality
are reused unchanged. -/
noncomputable section
open scoped Classical
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor

local macro "middleConcatDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))

local macro "middleConcatActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The exact ordered middle-row concatenation preserves the ordinary product
Haar measure, including empty coordinate blocks. -/
theorem originalMiddleMixedConcat_volumePreserving :
    letI := (middleConcatActual% actualMiddleQ_finite) C E N hN
    letI := (middleConcatActual% actualMiddleQ_projective) C E N hN
    MeasurePreserving ((middleConcatDiagnostic% originalMiddleMixedConcat) C E N hN) := by
  letI := (middleConcatActual% actualMiddleQ_finite) C E N hN
  letI := (middleConcatActual% actualMiddleQ_projective) C E N hN
  let e :
      (Fin ((middleConcatDiagnostic% originalMiddleJrank) C E N) ⊕
        Fin ((middleConcatDiagnostic% originalMiddleKrank) C E N)) ≃
      Fin (originalHRRank C (restrictQuot E.ι N) 0) :=
    finSumFinEquiv.trans (finCongr ((middleConcatDiagnostic% originalMiddle_rank) C E N hN))
  let X := fun _ : Fin (originalHRRank C (restrictQuot E.ι N) 0) =>
    mixedEmbedding.mixedSpace K
  have hp :=
    (volume_measurePreserving_piCongrLeft X e).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun j => X (e j)))
  have hfun :
      (MeasurableEquiv.piCongrLeft X e) ∘
          (MeasurableEquiv.sumPiEquivProdPi (fun j => X (e j))).symm =
        ⇑((middleConcatDiagnostic% originalMiddleMixedConcat) C E N hN) := by
    funext x i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    change Sum.rec x.1 x.2 j = Sum.elim x.1 x.2 (e.symm (e j))
    rw [e.symm_apply_apply]
    cases j <;> rfl
  rw [hfun] at hp
  exact hp

/-- Bijectivity of the same literal concat, for LinearEquiv.ofBijective. -/
theorem originalMiddleMixedConcat_bijective :
    letI := (middleConcatActual% actualMiddleQ_finite) C E N hN
    letI := (middleConcatActual% actualMiddleQ_projective) C E N hN
    Function.Bijective ((middleConcatDiagnostic% originalMiddleMixedConcat) C E N hN) := by
  letI := (middleConcatActual% actualMiddleQ_finite) C E N hN
  letI := (middleConcatActual% actualMiddleQ_projective) C E N hN
  let e :
      (Fin ((middleConcatDiagnostic% originalMiddleJrank) C E N) ⊕
        Fin ((middleConcatDiagnostic% originalMiddleKrank) C E N)) ≃
      Fin (originalHRRank C (restrictQuot E.ι N) 0) :=
    finSumFinEquiv.trans (finCongr ((middleConcatDiagnostic% originalMiddle_rank) C E N hN))
  let X := fun _ : Fin (originalHRRank C (restrictQuot E.ι N) 0) =>
    mixedEmbedding.mixedSpace K
  have hp :=
    (MeasurableEquiv.piCongrLeft X e).bijective.comp
      (MeasurableEquiv.sumPiEquivProdPi (fun j => X (e j))).symm.bijective
  have hfun :
      (MeasurableEquiv.piCongrLeft X e) ∘
          (MeasurableEquiv.sumPiEquivProdPi (fun j => X (e j))).symm =
        ⇑((middleConcatDiagnostic% originalMiddleMixedConcat) C E N hN) := by
    funext x i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    change Sum.rec x.1 x.2 j = Sum.elim x.1 x.2 (e.symm (e j))
    rw [e.symm_apply_apply]
    cases j <;> rfl
  rw [hfun] at hp
  exact hp

#print axioms originalMiddleMixedConcat_bijective

#print axioms originalMiddleMixedConcat_volumePreserving
end ArithCoh.Faltings.RiemannRochConstruction
