module

public import RequestProject.Mumford.FiniteNormGeometricMultiplication

/-!
# Naturality of the genuine local geometric multiplication/norm determinant square

The previous module constructed, from an ACTUAL B-linear multiplication
isomorphism m : P ⊗[B] Q ≃ T, an integral determinant comparison

  det_R T ⊗ det_R B ≃ det_R P ⊗ det_R Q.

Here we prove the comparison commutes with changes of coefficient
line bundles and their actual product line.  The compatibility is
stated as equality of the underlying B-linear multiplication squares;
it is NOT an assumed determinant-line square or a Mumford comparison.

The result is the next exact descent input for changes of chart
trivializations on a finite-flat Cartier divisor. The additional
geometric task is to prove this B-linear multiplication square for the
literal original sheaf restrictions and to assemble the local maps on
the relative base.

SOURCE CANDIDATE ONLY. No Lean/Lake compilation or axiom audit run.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

section ExteriorFunctoriality

variable {R V W T : Type*} [CommRing R]
  [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
  [AddCommGroup T] [Module R T]

/-- Composition of actual exterior maps, proved on genuine exterior
generators (not by a Picard-class argument). -/
theorem exteriorMapEquiv_trans
    (n : ℕ) (u : V ≃ₗ[R] W) (v : W ≃ₗ[R] T) :
    (exteriorMapEquiv n u).trans (exteriorMapEquiv n v) =
      exteriorMapEquiv n (u.trans v) := by
  apply LinearEquiv.toLinearMap_injective
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro x
  change exteriorPower.ιMulti R n (fun i => v (u (x i))) =
    exteriorPower.ιMulti R n (fun i => (u.trans v) (x i))
  rfl

end ExteriorFunctoriality

section NaturalMultiplication

variable {R B P Q T P' Q' T' : Type*}
  [CommRing R] [IsLocalRing R]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
  [AddCommGroup P'] [Module B P'] [Module R P'] [IsScalarTower R B P']
  [AddCommGroup Q'] [Module B Q'] [Module R Q'] [IsScalarTower R B Q']
  [AddCommGroup T'] [Module B T'] [Module R T'] [IsScalarTower R B T']
  [Module.Invertible B P] [Module.Invertible B Q]
  [Module.Invertible B P'] [Module.Invertible B Q']
  {n : ℕ}

/-- Transport of the actual output-section determinant, leaving the
finite algebra's original determinant factor unchanged. -/
def outputDeterminantTransport (w : T ≃ₗ[B] T') :
    ((⋀[R]^n T) ⊗[R] (⋀[R]^n B)) ≃ₗ[R]
      ((⋀[R]^n T') ⊗[R] (⋀[R]^n B)) :=
  TensorProduct.congr
    (exteriorMapEquiv n (w.restrictScalars R))
    (LinearEquiv.refl R (⋀[R]^n B))

/-- Naturality for the ACTUAL multiplication square. The caller must
exhibit compatibility of three original coefficient-module maps with
the genuine section multiplication; no norm-line morphism is assumed.

This is the exact overlap diagram needed by the local-to-global norm
construction. It preserves all integral factors, including det_R(B). -/
theorem localNormSquareAlongMultiplication_natural
    (b : Module.Basis (Fin n) R B)
    (m : P ⊗[B] Q ≃ₗ[B] T)
    (m' : P' ⊗[B] Q' ≃ₗ[B] T')
    (u : P ≃ₗ[B] P') (v : Q ≃ₗ[B] Q')
    (w : T ≃ₗ[B] T')
    (hMult : m.symm.trans (TensorProduct.congr u v) =
      w.trans m'.symm) :
    (localNormSquareAlongMultiplication b m).trans
        (targetTransport u v) =
      (outputDeterminantTransport w).trans
        (localNormSquareAlongMultiplication b m') := by
  have hRestrict :
      (m.symm.restrictScalars R).trans
          ((TensorProduct.congr u v).restrictScalars R) =
        (w.restrictScalars R).trans (m'.symm.restrictScalars R) := by
    ext t
    exact LinearEquiv.congr_fun hMult t
  have hExterior (x : ⋀[R]^n T) :
      exteriorMapEquiv n ((TensorProduct.congr u v).restrictScalars R)
          (exteriorMapEquiv n (m.symm.restrictScalars R) x) =
        exteriorMapEquiv n (m'.symm.restrictScalars R)
          (exteriorMapEquiv n (w.restrictScalars R) x) := by
    change ((exteriorMapEquiv n (m.symm.restrictScalars R)).trans
      (exteriorMapEquiv n ((TensorProduct.congr u v).restrictScalars R))) x =
      ((exteriorMapEquiv n (w.restrictScalars R)).trans
        (exteriorMapEquiv n (m'.symm.restrictScalars R))) x
    rw [exteriorMapEquiv_trans, exteriorMapEquiv_trans, hRestrict]
  apply LinearEquiv.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero =>
      simp
  | add z z' hz hz' =>
      simp only [LinearEquiv.map_add, hz, hz']
  | tmul x y =>
      change targetTransport u v
        (localFiniteNormSquare (P := P) (Q := Q) b
          (exteriorMapEquiv n (m.symm.restrictScalars R) x ⊗ₜ[R] y)) =
        localFiniteNormSquare (P := P') (Q := Q') b
          (exteriorMapEquiv n (m'.symm.restrictScalars R)
            (exteriorMapEquiv n (w.restrictScalars R) x) ⊗ₜ[R] y)
      have hn := LinearEquiv.congr_fun
        (localFiniteNormSquare_natural b u v)
        (exteriorMapEquiv n (m.symm.restrictScalars R) x ⊗ₜ[R] y)
      change targetTransport u v
        (localFiniteNormSquare (P := P) (Q := Q) b
          (exteriorMapEquiv n (m.symm.restrictScalars R) x ⊗ₜ[R] y)) =
        localFiniteNormSquare (P := P') (Q := Q') b
          (sourceTransport u v
            (exteriorMapEquiv n (m.symm.restrictScalars R) x ⊗ₜ[R] y)) at hn
      rw [hn, sourceTransport, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, hExterior]

end NaturalMultiplication

end ArithCoh.Mumford.FiniteNormSquare
