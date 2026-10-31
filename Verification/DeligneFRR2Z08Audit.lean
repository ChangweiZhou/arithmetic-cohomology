import RequestProject.Deligne.FRR.ZetaFiniteProjection

/-! Axiom audit for FRR Z08 (`FaltingsZetaSubvarietyFiniteProjection`), worker wF2.
The `def` below copies FRR's (`rr/FaltingsZetaFixedClassSubvariety.lean:59`, branch
`claude/gifted-allen-66nogn`) character for character. The `example` checks that FRR's Prop
closes by `exact`. -/

namespace ArithCoh.Deligne.FRR.Z08AuditCopy

def FaltingsZetaSubvarietyFiniteProjection (K : Type*) [Field K] : Prop :=
  ∀ (n m : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
    ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = (m : WithBot ℕ∞) →
    ∃ (π : (Fin n → K) →ₗ[K] (Fin m → K)) (δ : ℕ), ∀ y : Fin m → K,
      ({x | x ∈ MvPolynomial.zeroLocus K I ∧ π x = y} : Set (Fin n → K)).Finite ∧
      ({x | x ∈ MvPolynomial.zeroLocus K I ∧ π x = y} : Set (Fin n → K)).ncard ≤ δ

example (K : Type*) [Field K] : FaltingsZetaSubvarietyFiniteProjection K := by
  exact ArithCoh.Deligne.FRR.faltingsZetaSubvarietyFiniteProjection_proof K

end ArithCoh.Deligne.FRR.Z08AuditCopy

open ArithCoh.Deligne.FRR

#print axioms isIntegral_of_affine_root
#print axioms linearNoether_exists
#print axioms ringKrullDim_le_of_isIntegral_of_injective
#print axioms card_le_of_agree_on_subalgebra
#print axioms finiteProjection_of_infinite
#print axioms faltingsZetaSubvarietyFiniteProjection_proof
