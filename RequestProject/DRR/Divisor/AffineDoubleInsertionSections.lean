module

public import RequestProject.DRR.Divisor.AffineInsertionSections
public import RequestProject.DRR.Divisor.DoubleInsertionCokernel

/-!
# Actual affine module rows of two original insertions

For two genuine maps of affine schemes and an original quasicoherent module sheaf,
the original two kernel inclusions produce a short exact filtration on actual
section modules. Quasicoherence of the pullbacks, supported pushforwards, kernels
and all three quotient sheaves is proved from the affine comparisons.

This is a local geometric input for the finite Čech filtration. It does not assert
finiteness over an arithmetic base or a global finite-projective-model comparison.
-/

@[expose] public section
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ArithCoh.DRR.Divisor

variable {R A B : CommRingCat.{u}} (φ : R ⟶ A) (ψ : R ⟶ B)
  (N : (Spec R).Modules) [N.IsQuasicoherent]

/-- Quasicoherence of the original pullback/pushforward restriction quotient. -/
theorem affineRestrictQuot_isQuasicoherent :
    (restrictQuot (Spec.map φ) N).IsQuasicoherent := by
  haveI := affineInsertionPullback_isQuasicoherent φ N
  exact affine_pushforward_isQuasicoherent φ _

/-- Quasicoherence of the original insertion kernel. -/
theorem affineTwistDown_isQuasicoherent :
    (twistDown (Spec.map φ) N).IsQuasicoherent := by
  haveI := affineRestrictQuot_isQuasicoherent φ N
  exact ArithCoh.TwistGeneration.affine_kernel_isQuasicoherent
    (M := N) (N := restrictQuot (Spec.map φ) N)
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app N)

/-- The original affine sections of the actual sheaf quotient filtration. -/
abbrev affineDoubleInsertionSections : ShortComplex (ModuleCat R) :=
  letI := affineSections_preservesZeroMorphisms R
  (doubleInsertionCokernel (Spec.map φ) (Spec.map ψ) N).map
    (moduleSpecΓFunctor (R := R))

/-- The local module filtration is short exact for the literal two original insertion maps. -/
theorem affineDoubleInsertionSections_shortExact :
    (affineDoubleInsertionSections φ ψ N).ShortExact := by
  haveI := affineTwistDown_isQuasicoherent ψ N
  haveI := affineTwistDown_isQuasicoherent φ (twistDown (Spec.map ψ) N)
  haveI : (doubleInsertionCokernel (Spec.map φ) (Spec.map ψ) N).X₂.IsQuasicoherent := by
    change (cokernel (firstInsertion (Spec.map φ) (Spec.map ψ) N ≫
      secondInsertion (Spec.map ψ) N)).IsQuasicoherent
    exact affineInsertionCokernel_isQuasicoherent _
  haveI : (doubleInsertionCokernel (Spec.map φ) (Spec.map ψ) N).X₃.IsQuasicoherent := by
    change (cokernel (secondInsertion (Spec.map ψ) N)).IsQuasicoherent
    exact affineInsertionCokernel_isQuasicoherent _
  exact affineInsertionSections_shortExact _
    (doubleInsertionCokernel_shortExact (Spec.map φ) (Spec.map ψ) N)

/-- The first section-map square is induced by the original second insertion. -/
@[reassoc (attr := simp)]
theorem affineDoubleInsertionSections_first_π :
    (moduleSpecΓFunctor (R := R)).map (cokernel.π (firstInsertion (Spec.map φ) (Spec.map ψ) N)) ≫
        (affineDoubleInsertionSections φ ψ N).f =
      (moduleSpecΓFunctor (R := R)).map (secondInsertion (Spec.map ψ) N) ≫
        (moduleSpecΓFunctor (R := R)).map
          (cokernel.π (firstInsertion (Spec.map φ) (Spec.map ψ) N ≫ secondInsertion (Spec.map ψ) N)) := by
  change (moduleSpecΓFunctor (R := R)).map _ ≫ (moduleSpecΓFunctor (R := R)).map _ = _
  rw [← Functor.map_comp, doubleInsertionCokernel_first_π, Functor.map_comp]

/-- The second section-map square retains the identity on the original ambient sheaf. -/
@[reassoc (attr := simp)]
theorem affineDoubleInsertionSections_second_π :
    (moduleSpecΓFunctor (R := R)).map
        (cokernel.π (firstInsertion (Spec.map φ) (Spec.map ψ) N ≫ secondInsertion (Spec.map ψ) N)) ≫
      (affineDoubleInsertionSections φ ψ N).g =
        (moduleSpecΓFunctor (R := R)).map (cokernel.π (secondInsertion (Spec.map ψ) N)) := by
  change (moduleSpecΓFunctor (R := R)).map _ ≫ (moduleSpecΓFunctor (R := R)).map _ = _
  rw [← Functor.map_comp, doubleInsertionCokernel_second_π]

end ArithCoh.DRR.Divisor
