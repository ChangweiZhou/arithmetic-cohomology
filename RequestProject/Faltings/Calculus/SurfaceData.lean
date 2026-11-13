module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Module.Basic

/-!
# Faltings "Calculus on Arithmetic Surfaces" — surface data (formal skeleton)

§2 of the paper. `X` is a semi-stable curve over `B = Spec(R)` (`R = O_K`)
with smooth geometrically irreducible generic fibre of genus `g`.

This is the *formal* track (`...Calculus.Formal`): abstract structures
carrying exactly the properties the paper's arguments use. It is
complementary to the sibling computational track in this directory, which
builds the objects (Green functions, quadratic forms) directly.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

/-- An arithmetic surface: semi-stable model of a smooth geometrically
    irreducible curve of genus `g` over `Spec O_K`, `[K:ℚ] = fieldDegree`. -/
public structure ArithmeticSurface where
  genus : ℕ
  fieldDegree : ℕ
  fieldDegree_pos : 0 < fieldDegree

/-- `[K:ℚ]`, as a positive real (used in the Hodge index formula). -/
@[expose] public def ArithmeticSurface.fieldDegreeR (X : ArithmeticSurface) : ℝ :=
  (X.fieldDegree : ℝ)

public theorem ArithmeticSurface.fieldDegreeR_pos (X : ArithmeticSurface) :
    0 < X.fieldDegreeR := by
  unfold fieldDegreeR
  have h2 : ((0:ℕ):ℝ) < ((X.fieldDegree:ℕ):ℝ) := Nat.cast_lt.mpr X.fieldDegree_pos
  simpa using h2

end ArithCoh.Faltings.Calculus.Formal
