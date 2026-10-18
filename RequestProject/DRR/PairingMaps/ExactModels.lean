module

public import RequestProject.DRR.PairingMaps.Evaluation
public import RequestProject.DRR.InsertionMaps.TwoTerm

/-!
# Cross-effect maps from actual integral two-term insertion models

The input contains the modules, differential, actual integral exact rows and
their determinant data. The output is a linear equivalence on the actual
tensor/dual lines. There is no assumed cross-effect identity. Sections are
eliminated using the proved insertion-map independence. The quotient line
still includes degree one; identification with a finite-flat divisor norm
requires a genuine supported model and its geometric comparison.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.PairingMaps
open SerreLambda InsertionMaps

universe u v w

variable {R : Type u} [CommRing R] {K : Type v} [Field K]
  [Algebra R K] [FaithfulSMul R K]

/-- A supplied actual model; frames include equality to its actual image
lattice, not an arbitrary principal determinant class. -/
structure IntegralModel (R : Type u) [CommRing R] (K : Type v) [Field K]
    [Algebra R K] where
  term0 : ModuleCat.{w} R
  term1 : ModuleCat.{w} R
  differential : term0 →ₗ[R] term1
  frame0 : IntegralDeterminantData R K term0
  frame1 : IntegralDeterminantData R K term1

namespace IntegralModel

abbrev line (M : IntegralModel.{u,v,w} R K) :=
  LambdaLine M.frame0.lattice M.frame1.lattice

instance lineInvertible (M : IntegralModel.{u,v,w} R K) : Module.Invertible R M.line :=
  Module.Invertible.congr (lambdaLatticeEquiv M.frame0.lattice M.frame1.lattice).symm

abbrev Exact (A B C : IntegralModel.{u,v,w} R K) :=
  ExactTwoTerm A.differential B.differential C.differential

def insert (A B C : IntegralModel.{u,v,w} R K) (S : Exact A B C)
    (s0 : S.row0.Section) (s1 : S.row1.Section) : A.line ⊗[R] C.line ≃ₗ[R] B.line :=
  twoTermInsertionMap A.frame0 A.frame1 B.frame0 B.frame1 C.frame0 C.frame1 S s0 s1

theorem insert_section_independent (A B C : IntegralModel.{u,v,w} R K)
    (S : Exact A B C) (s0 t0 : S.row0.Section) (s1 t1 : S.row1.Section) :
    insert A B C S s0 s1 = insert A B C S t0 t1 := by
  exact (twoTermInsertionMap_section_independent A.frame0 A.frame1 B.frame0 B.frame1
    C.frame0 C.frame1 S s0 t0 s1 t1).symm

def canonicalInsert (A B C : IntegralModel.{u,v,w} R K) (S : Exact A B C)
    [Module.Projective R C.term0] [Module.Projective R C.term1] :
    A.line ⊗[R] C.line ≃ₗ[R] B.line :=
  canonicalInsertionMap A.frame0 A.frame1 B.frame0 B.frame1 C.frame0 C.frame1 S

theorem canonicalInsert_eq_insert (A B C : IntegralModel.{u,v,w} R K)
    (S : Exact A B C) [Module.Projective R C.term0] [Module.Projective R C.term1]
    (s0 : S.row0.Section) (s1 : S.row1.Section) :
    canonicalInsert A B C S = insert A B C S s0 s1 :=
  insert_section_independent A B C S _ _ _ _

end IntegralModel

open IntegralModel

/-- Actual line-level negative horizontal pairing comparison, for two
supplied degreewise exact models. Its target is the inverse quotient ratio. -/
def insertionPairing (A B C D E F : IntegralModel.{u,v,w} R K)
    (S : Exact A B C) (T : Exact D E F)
    (s0 : S.row0.Section) (s1 : S.row1.Section)
    (t0 : T.row0.Section) (t1 : T.row1.Section) :
    CrossEffectLine R A.line B.line D.line E.line ≃ₗ[R]
      Module.Dual R C.line ⊗[R] F.line :=
  crossEffect (R := R) (A := A.line) (B := B.line) (C := C.line)
    (D := D.line) (E := E.line) (F := F.line)
    (insert A B C S s0 s1) (insert D E F T t0 t1)

theorem insertionPairing_section_independent (A B C D E F : IntegralModel.{u,v,w} R K)
    (S : Exact A B C) (T : Exact D E F)
    (s0 s0' : S.row0.Section) (s1 s1' : S.row1.Section)
    (t0 t0' : T.row0.Section) (t1 t1' : T.row1.Section) :
    insertionPairing A B C D E F S T s0 s1 t0 t1 =
      insertionPairing A B C D E F S T s0' s1' t0' t1' := by
  unfold insertionPairing
  rw [insert_section_independent A B C S s0 s0' s1 s1',
    insert_section_independent D E F T t0 t0' t1 t1']

/-- Projectivity chooses integral sections, whose effect has already been
proved to disappear. No geometric model-existence theorem is asserted. -/
def canonicalPairing (A B C D E F : IntegralModel.{u,v,w} R K)
    (S : Exact A B C) (T : Exact D E F)
    [Module.Projective R C.term0] [Module.Projective R C.term1]
    [Module.Projective R F.term0] [Module.Projective R F.term1] :
    CrossEffectLine R A.line B.line D.line E.line ≃ₗ[R]
      Module.Dual R C.line ⊗[R] F.line :=
  crossEffect (R := R) (A := A.line) (B := B.line) (C := C.line)
    (D := D.line) (E := E.line) (F := F.line) (canonicalInsert A B C S) (canonicalInsert D E F T)

theorem canonicalPairing_eq_insertionPairing (A B C D E F : IntegralModel.{u,v,w} R K)
    (S : Exact A B C) (T : Exact D E F)
    [Module.Projective R C.term0] [Module.Projective R C.term1]
    [Module.Projective R F.term0] [Module.Projective R F.term1]
    (s0 : S.row0.Section) (s1 : S.row1.Section)
    (t0 : T.row0.Section) (t1 : T.row1.Section) :
    canonicalPairing A B C D E F S T = insertionPairing A B C D E F S T s0 s1 t0 t1 := by
  unfold canonicalPairing insertionPairing
  rw [canonicalInsert_eq_insert A B C S s0 s1, canonicalInsert_eq_insert D E F T t0 t1]

end ArithCoh.DRR.PairingMaps
