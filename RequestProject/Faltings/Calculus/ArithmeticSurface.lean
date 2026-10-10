module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Faltings "Calculus on Arithmetic Surfaces" — arithmetic surface setup

§2 of the paper. `X` is a semi-stable curve over `B = Spec(R)` (`R = O_K`)
with smooth geometrically irreducible generic fibre. An **Arakelov divisor**
is `D = Df + D∞` where `Df` is a Weil divisor on `X` and
`D∞ = Σ_{v ∈ S∞} r_v F_v` has real coefficients. The Arakelov intersection
pairing `(D, E)` is a symmetric bilinear form on Arakelov divisors:
`(D,E)_v = log(q_v)·(usual multiplicity)` for `v ∈ Sf`, and
`(D,E)_v = −ε_v·log G(D,E)` for `v ∈ S∞`.

We model the divisors as an abstract real vector space and the pairing as an
abstract symmetric bilinear form with exactly the paper's formal properties.
The analytic definitions (Green functions `G`, `q_v`) are not needed for the
formal consequences.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- An arithmetic surface: semi-stable model of a smooth geometrically
    irreducible curve of genus `g` over `Spec O_K`, `[K:ℚ] = fieldDegree`. -/
public structure ArithmeticSurface where
  genus : ℕ
  fieldDegree : ℕ
  fieldDegree_pos : 0 < fieldDegree

/-- The Arakelov intersection pairing: symmetric bilinear `Div × Div → ℝ`.
    §2: finite part `log(q_v)` times usual intersection multiplicity;
    infinite part `−ε_v log G(D,E)`. -/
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

/-- The full Arakelov package: intersection pairing, degree map, and the
    relative dualizing sheaf `ω_X` as an Arakelov divisor. The degree is
    defined in §2 via intersection against a fibre. -/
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

/-- The arithmetic genus formula target: `χ(𝒪(D)) = deg D + 1 − g`
    (used in Theorem 1, property ii). -/
@[expose] public def ArakelovSetup.eulerCharRR (D : Div) : ℝ :=
  S.deg D + 1 - (X.genus : ℝ)

public theorem ArakelovSetup.eulerCharRR_zero :
    S.eulerCharRR (0 : Div) = 1 - (X.genus : ℝ) := by
  rw [ArakelovSetup.eulerCharRR, S.deg_zero, zero_add]

end ArithCoh.Faltings.Calculus
