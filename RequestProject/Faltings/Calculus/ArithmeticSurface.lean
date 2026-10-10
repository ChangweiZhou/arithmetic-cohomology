module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Faltings (1984), §2: ABSTRACT INTERFACES ONLY

WARNING: None of the structures in this file constructs an arithmetic surface,
a scheme over `Spec(O_K)`, an Arakelov divisor, the Green-function metric,
or the arithmetic intersection number from local data.

`ArithmeticSurface` is merely a name for two numerical invariants; it
contains NO scheme, morphism, semistability proof, or geometric fibre.
`IntersectionPairing` *assumes* symmetry and bilinearity as structure
fields, so its elementary consequences are not proofs of Arakelov's
geometric intersection theory. `ArakelovSetup` similarly *assumes* a
degree function and a dualizing-class symbol.

See `Calculus/FormalArakelovDivisor.lean` for the actual formal
integral/real coefficient group of §2 and
`Calculus/WeightedFibreHodge.lean` for a genuine deduction of the
numerical Hodge-index equality case from original fibre multiplicities.

The theorem requiring constructed determinant-of-cohomology metrics
(Faltings 1984, Theorem 1) and the arithmetic RR/height/Noether
comparisons are NOT proved in this interface.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- ONLY numerical metadata associated with a hypothetical arithmetic
surface, NOT an actual semistable model over `Spec O_K`. -/
public structure ArithmeticSurface where
  genus : ℕ
  fieldDegree : ℕ
  fieldDegree_pos : 0 < fieldDegree

/-- An ABSTRACT symmetric bilinear pairing whose properties are FIELDS.
Not the intersection pairing constructed from finite intersections and
archimedean Green functions in Faltings 1984, §2. -/
public structure IntersectionPairing (Div : Type) [AddCommGroup Div] [Module ℝ Div] where
  pair : Div → Div → ℝ
  symm : ∀ D E, pair D E = pair E D
  add_left : ∀ D₁ D₂ E, pair (D₁ + D₂) E = pair D₁ E + pair D₂ E
  smul_left : ∀ (r : ℝ) D E, pair (r • D) E = r * pair D E

variable {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (ip : IntersectionPairing Div)

/-- Bilinearity on the right, from symmetry. -/
public theorem IntersectionPairing.add_right (D E₁ E₂ : Div) :
    ip.pair D (E₁ + E₂) = ip.pair D E₁ + ip.pair D E₂ := by
  rw [ip.symm, ip.symm D E₁, ip.symm D E₂, ip.add_left]

/-- Scalar linearity on the right. -/
public theorem IntersectionPairing.smul_right (r : ℝ) (D E : Div) :
    ip.pair D (r • E) = r * ip.pair D E := by
  rw [ip.symm, ip.symm D E, ip.smul_left]

public theorem IntersectionPairing.pair_zero_left (E : Div) :
    ip.pair 0 E = 0 := by
  have h := ip.add_left (0 : Div) 0 E
  simp at h; linarith

public theorem IntersectionPairing.pair_zero_right (D : Div) :
    ip.pair D 0 = 0 := by
  rw [ip.symm]; exact ip.pair_zero_left D

public theorem IntersectionPairing.pair_neg_left (D E : Div) :
    ip.pair (-D) E = -ip.pair D E := by
  have h := ip.add_left D (-D) E
  rw [add_neg_cancel] at h
  have z := ip.pair_zero_left E
  linarith

public theorem IntersectionPairing.pair_sub_left (D₁ D₂ E : Div) :
    ip.pair (D₁ - D₂) E = ip.pair D₁ E - ip.pair D₂ E := by
  rw [sub_eq_add_neg, ip.add_left, ip.pair_neg_left]; ring

/-- Full bilinear expansion of `(D₁ + D₂, E₁ + E₂)`. -/
public theorem IntersectionPairing.pair_add_add (D₁ D₂ E₁ E₂ : Div) :
    ip.pair (D₁ + D₂) (E₁ + E₂)
      = ip.pair D₁ E₁ + ip.pair D₁ E₂ + ip.pair D₂ E₁ + ip.pair D₂ E₂ := by
  rw [ip.add_left, ip.add_right, ip.add_right]; ring

/-- Abstract pairing/degree/dualizing-element interface. No actual
metrized line bundle, arithmetic divisor or dualizing sheaf is constructed. -/
public structure ArakelovSetup (X : ArithmeticSurface) (Div : Type)
    [AddCommGroup Div] [Module ℝ Div] extends IntersectionPairing Div where
  deg : Div → ℝ
  deg_add : ∀ D₁ D₂, deg (D₁ + D₂) = deg D₁ + deg D₂
  deg_smul : ∀ (r : ℝ) D, deg (r • D) = r * deg D
  omega : Div

variable {X : ArithmeticSurface}
variable (S : ArakelovSetup X Div)

public theorem ArakelovSetup.deg_zero : S.deg 0 = 0 := by
  have h := S.deg_add (0 : Div) 0; simp at h; linarith

public theorem ArakelovSetup.deg_neg (D : Div) : S.deg (-D) = -S.deg D := by
  have h := S.deg_add D (-D); rw [add_neg_cancel, S.deg_zero] at h; linarith

/-- A NUMERICAL EXPRESSION, **not** an Euler characteristic from
cohomology, Haar volumes, or determinant lines. Its name is historical;
do not cite this definition as the 1984 Riemann–Roch theorem. -/
@[expose] public def ArakelovSetup.eulerCharRR (D : Div) : ℝ :=
  S.deg D + 1 - (X.genus : ℝ)

public theorem ArakelovSetup.eulerCharRR_zero :
    S.eulerCharRR (0 : Div) = 1 - (X.genus : ℝ) := by
  rw [ArakelovSetup.eulerCharRR, S.deg_zero, zero_add]

end ArithCoh.Faltings.Calculus
