module

public import RequestProject.FiniteHermitian.AcyclicTransport
public import RequestProject.FiniteHermitian.DeterminantMap

/-!
# Naturality of actual acyclic determinant transport

A commuting square of invertible differentials gives equality of the actual
acyclic contractions after determinant-line transport. The degree-one dual
factor uses the inverse exterior map. Arbitrary finite bases supply the
trivializations and their inverses, without entering the contraction identity.

When the cochain equivalences are degreewise linear isometries, the transported
acyclic norms agree in arbitrary source and target orthonormal bases. No norm
invariance is asserted for a general linear equivalence or quasi-isomorphism.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.FiniteHermitian

section Algebraic

variable {n : ℕ} {V0 V1 W0 W1 : Type*}
variable [AddCommGroup V0] [Module ℂ V0]
variable [AddCommGroup V1] [Module ℂ V1]
variable [AddCommGroup W0] [Module ℂ W0]
variable [AddCommGroup W1] [Module ℂ W1]

/-- A genuine cochain square intertwines the actual acyclic contractions.
The proof cancels the degree-one map inside its contravariant dual factor. -/
theorem acyclicContraction_detLineMap
    (d : V0 ≃ₗ[ℂ] V1) (d' : W0 ≃ₗ[ℂ] W1)
    (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1)
    (hcomm : e1.toLinearMap.comp d.toLinearMap =
      d'.toLinearMap.comp e0.toLinearMap) :
    (acyclicContraction (n := n) d').comp (detLineMap e0 e1).toLinearMap =
      acyclicContraction d := by
  have hcancel :
      e1.symm.toLinearMap.comp (d'.toLinearMap.comp e0.toLinearMap) =
        d.toLinearMap := by
    rw [← hcomm, LinearEquiv.symm_comp_assoc]
  have hext :
      (exteriorPower.map n e1.symm.toLinearMap).comp
          ((exteriorPower.map n d'.toLinearMap).comp
            (exteriorPower.map n e0.toLinearMap)) =
        exteriorPower.map n d.toLinearMap := by
    simpa only [exteriorPower.map_comp] using
      congrArg (exteriorPower.map n) hcancel
  apply TensorProduct.ext'
  intro x φ
  change acyclicContraction d' (detLineMap e0 e1 (x ⊗ₜ[ℂ] φ)) =
    acyclicContraction d (x ⊗ₜ[ℂ] φ)
  rw [detLineMap_apply_tmul]
  simp only [acyclicContraction_tmul]
  change φ (((exteriorPower.map n e1.symm.toLinearMap).comp
      ((exteriorPower.map n d'.toLinearMap).comp
        (exteriorPower.map n e0.toLinearMap))) x) =
    φ (exteriorPower.map n d.toLinearMap x)
  rw [hext]

/-- Pointwise form of the contraction identity. -/
theorem acyclicContraction_detLineMap_apply
    (d : V0 ≃ₗ[ℂ] V1) (d' : W0 ≃ₗ[ℂ] W1)
    (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1)
    (hcomm : e1.toLinearMap.comp d.toLinearMap =
      d'.toLinearMap.comp e0.toLinearMap)
    (t : DetLine n n V0 V1) :
    acyclicContraction d' (detLineMap e0 e1 t) = acyclicContraction d t := by
  exact congrArg (fun F : DetLine n n V0 V1 →ₗ[ℂ] ℂ => F t)
    (acyclicContraction_detLineMap d d' e0 e1 hcomm)

/-- Actual trivialization equivalences agree after cochain transport, for
arbitrary choices of finite bases on both complexes. -/
theorem acyclicTrivialization_detLineMap
    (b : Module.Basis (Fin n) ℂ V0) (c : Module.Basis (Fin n) ℂ V1)
    (b' : Module.Basis (Fin n) ℂ W0) (c' : Module.Basis (Fin n) ℂ W1)
    (d : V0 ≃ₗ[ℂ] V1) (d' : W0 ≃ₗ[ℂ] W1)
    (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1)
    (hcomm : e1.toLinearMap.comp d.toLinearMap =
      d'.toLinearMap.comp e0.toLinearMap) :
    (detLineMap e0 e1).trans (acyclicTrivialization b' c' d') =
      acyclicTrivialization b c d := by
  apply LinearEquiv.ext
  intro t
  change acyclicContraction d' (detLineMap e0 e1 t) = acyclicContraction d t
  exact acyclicContraction_detLineMap_apply d d' e0 e1 hcomm t

/-- The inverse trivialization is transported by the actual determinant-line
equivalence. This is equality of linear equivalences, not only coordinates. -/
theorem acyclicTrivialization_symm_detLineMap
    (b : Module.Basis (Fin n) ℂ V0) (c : Module.Basis (Fin n) ℂ V1)
    (b' : Module.Basis (Fin n) ℂ W0) (c' : Module.Basis (Fin n) ℂ W1)
    (d : V0 ≃ₗ[ℂ] V1) (d' : W0 ≃ₗ[ℂ] W1)
    (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1)
    (hcomm : e1.toLinearMap.comp d.toLinearMap =
      d'.toLinearMap.comp e0.toLinearMap) :
    (acyclicTrivialization b c d).symm.trans (detLineMap e0 e1) =
      (acyclicTrivialization b' c' d').symm := by
  apply LinearEquiv.ext
  intro z
  apply (acyclicTrivialization b' c' d').injective
  change acyclicContraction d'
      (detLineMap e0 e1 ((acyclicTrivialization b c d).symm z)) =
    acyclicTrivialization b' c' d' ((acyclicTrivialization b' c' d').symm z)
  rw [acyclicContraction_detLineMap_apply d d' e0 e1 hcomm]
  change acyclicTrivialization b c d ((acyclicTrivialization b c d).symm z) =
    acyclicTrivialization b' c' d' ((acyclicTrivialization b' c' d').symm z)
  simp only [LinearEquiv.apply_symm_apply]

/-- Pointwise inverse transport, used to compare the pulled-back norms. -/
theorem acyclicTrivialization_symm_detLineMap_apply
    (b : Module.Basis (Fin n) ℂ V0) (c : Module.Basis (Fin n) ℂ V1)
    (b' : Module.Basis (Fin n) ℂ W0) (c' : Module.Basis (Fin n) ℂ W1)
    (d : V0 ≃ₗ[ℂ] V1) (d' : W0 ≃ₗ[ℂ] W1)
    (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1)
    (hcomm : e1.toLinearMap.comp d.toLinearMap =
      d'.toLinearMap.comp e0.toLinearMap) (z : ℂ) :
    detLineMap e0 e1 ((acyclicTrivialization b c d).symm z) =
      (acyclicTrivialization b' c' d').symm z := by
  exact congrArg (fun E : ℂ ≃ₗ[ℂ] DetLine n n W0 W1 => E z)
    (acyclicTrivialization_symm_detLineMap b c b' c' d d' e0 e1 hcomm)

end Algebraic

section Hermitian

variable {n : ℕ} {V0 V1 W0 W1 : Type*}
variable [NormedAddCommGroup V0] [InnerProductSpace ℂ V0]
variable [NormedAddCommGroup V1] [InnerProductSpace ℂ V1]
variable [NormedAddCommGroup W0] [InnerProductSpace ℂ W0]
variable [NormedAddCommGroup W1] [InnerProductSpace ℂ W1]

/-- A degreewise isometric cochain isomorphism preserves the transported
acyclic norm. Both the genuine differential square and the isometry hypotheses
are used; the source and target orthonormal bases may be chosen independently. -/
theorem transportedAcyclicNorm_isometric_naturality
    (b : OrthonormalBasis (Fin n) ℂ V0) (c : OrthonormalBasis (Fin n) ℂ V1)
    (b' : OrthonormalBasis (Fin n) ℂ W0) (c' : OrthonormalBasis (Fin n) ℂ W1)
    (d : V0 ≃ₗ[ℂ] V1) (d' : W0 ≃ₗ[ℂ] W1)
    (e0 : V0 ≃ₗᵢ[ℂ] W0) (e1 : V1 ≃ₗᵢ[ℂ] W1)
    (hcomm : e1.toLinearEquiv.toLinearMap.comp d.toLinearMap =
      d'.toLinearMap.comp e0.toLinearEquiv.toLinearMap) (z : ℂ) :
    transportedAcyclicNorm b' c' d' z = transportedAcyclicNorm b c d z := by
  unfold transportedAcyclicNorm
  rw [← acyclicTrivialization_symm_detLineMap_apply
    b.toBasis c.toBasis b'.toBasis c'.toBasis d d'
    e0.toLinearEquiv e1.toLinearEquiv hcomm z]
  exact detLineNorm_detLineMap_basis_independent b c b' c' e0 e1
    ((acyclicTrivialization b.toBasis c.toBasis d).symm z)

end Hermitian

end ArithCoh.FiniteHermitian
