module

public import RequestProject.Faltings.Calculus.ZetaFunctions_Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Faltings §8 — lattice parametrization: the class data and bilinearity

§8, pp. 420–421. Fix `D₀` of degree `d`; every positive divisor `D` of
degree `d` is `D₀ + E` with `deg E = 0`. For one class the divisors are
`D = D₀ + E + (f) − Σ_v λ_v F_v + C`. Here: the class data and the
finite-part reduction by pure bilinearity.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Finset

variable {X : Formal.ArithmeticSurface}
variable {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable {Pl : Type} [Fintype Pl]

/-- `Z.pair D` as an additive monoid hom, from bilinearity hypotheses. -/
public def pairHom (S : ZetaSetup X Div)
    (hadd : ∀ D E₁ E₂ : Div, S.pair D (E₁ + E₂) = S.pair D E₁ + S.pair D E₂)
    (hzero : ∀ D : Div, S.pair D 0 = 0) (D : Div) : Div →+ ℝ :=
  { toFun := S.pair D
    map_zero' := hzero D
    map_add' := fun a b => hadd D a b }

/-- Pairing against a finite linear combination, by bilinearity.
    Uses `map_sum` to avoid any `DecidableEq` hypothesis on `Pl`. -/
public theorem pair_finsum_right (S : ZetaSetup X Div)
    (hadd : ∀ D E₁ E₂ : Div, S.pair D (E₁ + E₂) = S.pair D E₁ + S.pair D E₂)
    (hzero : ∀ D : Div, S.pair D 0 = 0)
    (hsmul : ∀ r : ℝ, ∀ D E : Div, S.pair D (r • E) = r * S.pair D E)
    (D : Div) (g : Pl → ℝ) (H : Pl → Div) :
    S.pair D (∑ v, g v • H v) = ∑ v, g v * S.pair D (H v) := by
  have h1 : S.pair D (∑ v, g v • H v) = ∑ v, S.pair D (g v • H v) :=
    map_sum (pairHom S hadd hzero D) _ _
  rw [h1]
  apply Finset.sum_congr rfl
  intro v _
  exact hsmul (g v) D (H v)

/-- The finite-part reduction identity: pairing `(L, D)` splits off the
    lattice sum. -/
public theorem reduction_finite (S : ZetaSetup X Div)
    (hadd : ∀ D E₁ E₂ : Div, S.pair D (E₁ + E₂) = S.pair D E₁ + S.pair D E₂)
    (hzero : ∀ D : Div, S.pair D 0 = 0)
    (hsmul : ∀ r : ℝ, ∀ D E : Div, S.pair D (r • E) = r * S.pair D E)
    (hsub : ∀ D E₁ E₂ : Div, S.pair D (E₁ - E₂) = S.pair D E₁ - S.pair D E₂)
    (D₀ E : Div) (F : Pl → Div) (P : Div) (lam : Pl → ℝ) (Cc : Div) :
    S.pair S.L (D₀ + E + (P - ∑ v, lam v • F v + Cc))
      = S.pair S.L (D₀ + E) + S.pair S.L P + S.pair S.L Cc
        - ∑ v, lam v * S.pair S.L (F v) := by
  have h1 : S.pair S.L (D₀ + E + (P - ∑ v, lam v • F v + Cc))
      = S.pair S.L (D₀ + E) + S.pair S.L (P - ∑ v, lam v • F v + Cc) :=
    hadd S.L (D₀ + E) (P - ∑ v, lam v • F v + Cc)
  have h2 : S.pair S.L (P - ∑ v, lam v • F v + Cc)
      = S.pair S.L (P - ∑ v, lam v • F v) + S.pair S.L Cc :=
    hadd S.L (P - ∑ v, lam v • F v) Cc
  have h3 : S.pair S.L (P - ∑ v, lam v • F v)
      = S.pair S.L P - S.pair S.L (∑ v, lam v • F v) :=
    hsub S.L P (∑ v, lam v • F v)
  have h4 : S.pair S.L (∑ v, lam v • F v)
      = ∑ v, lam v * S.pair S.L (F v) :=
    pair_finsum_right S hadd hzero hsmul S.L lam F
  rw [h1, h2, h3, h4]
  ring

/-- The lattice sum vanishes: `F_v` are −2-curves and `P` is principal. -/
public theorem reduction_vanishing (S : ZetaSetup X Div)
    (hadd : ∀ D E₁ E₂ : Div, S.pair D (E₁ + E₂) = S.pair D E₁ + S.pair D E₂)
    (hzero : ∀ D : Div, S.pair D 0 = 0)
    (hsmul : ∀ r : ℝ, ∀ D E : Div, S.pair D (r • E) = r * S.pair D E)
    (hsub : ∀ D E₁ E₂ : Div, S.pair D (E₁ - E₂) = S.pair D E₁ - S.pair D E₂)
    (D₀ E : Div) (F : Pl → Div) (Prin : Div → Prop)
    (hF : ∀ v, S.pair S.L (F v) = 0)
    (hPrin : ∀ P, Prin P → S.pair S.L P = 0)
    (P : Div) (hP : Prin P) (lam : Pl → ℝ) (Cc : Div)
    (hCc : S.pair S.L Cc = 0) :
    S.pair S.L (D₀ + E + (P - ∑ v, lam v • F v + Cc))
      = S.pair S.L (D₀ + E) := by
  rw [reduction_finite S hadd hzero hsmul hsub D₀ E F P lam Cc]
  have hsum : ∑ v, lam v * S.pair S.L (F v) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rw [hF v, mul_zero]
  rw [hsum, hPrin P hP, hCc]
  ring

end ArithCoh.Faltings.Calculus
