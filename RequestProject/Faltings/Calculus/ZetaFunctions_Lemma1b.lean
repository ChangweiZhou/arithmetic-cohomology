module

public import RequestProject.Faltings.Calculus.ZetaFunctions_Lemma1

/-!
# Faltings §8 — the reduction identity and the class sub-series

The archimedean evaluation (named) plus bilinearity gives §8's identity
`(L, D) = (L, D₀ + E) + r · Σ_v λ_v · m_v`, and the lattice
parametrization yields the sub-series with factored weight.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Finset

variable {X : Formal.ArithmeticSurface}
variable {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable {Pl : Type} [Fintype Pl]

/-- Named archimedean evaluation: `(L, (f) − Σ_v λ_v F_v + C)`
    `= r · Σ_v λ_v · m_v` with `m_v = ∫ log‖f‖_v dμ_v`, combining
    `(L, F_v) = r·ε_v` with the Green-function evaluation on `(f)`. -/
public structure ArchimedeanEval (S : ZetaSetup X Div) (F : Pl → Div)
    (Prin : Div → Prop) where
  m : Pl → ℝ
  eval : ∀ (P : Div), Prin P → ∀ (lam : Pl → ℝ) (Cc : Div),
    S.pair S.L (P - ∑ v, lam v • F v + Cc)
      = S.r * ∑ v, lam v * m v

/-- §8's reduction identity, from bilinearity and the named evaluation. -/
public theorem reduction_identity (S : ZetaSetup X Div)
    (hadd : ∀ D E₁ E₂ : Div, S.pair D (E₁ + E₂) = S.pair D E₁ + S.pair D E₂)
    (D₀ E : Div) (F : Pl → Div) (Prin : Div → Prop)
    (AE : ArchimedeanEval S F Prin)
    (P : Div) (hP : Prin P) (lam : Pl → ℝ) (Cc : Div)
    (D : Div) (hD : D = D₀ + E + (P - ∑ v, lam v • F v + Cc)) :
    S.pair S.L D = S.pair S.L (D₀ + E) + S.r * ∑ v, lam v * AE.m v := by
  have h1 : S.pair S.L (D₀ + E + (P - ∑ v, lam v • F v + Cc))
      = S.pair S.L (D₀ + E) + S.pair S.L (P - ∑ v, lam v • F v + Cc) :=
    hadd S.L (D₀ + E) (P - ∑ v, lam v • F v + Cc)
  rw [hD, h1, AE.eval P hP lam Cc]

/-- Named lattice parametrization for one class (§8, p. 420). -/
public structure LatticeParam (S : ZetaSetup X Div) (F : Pl → Div)
    (Prin : Div → Prop) (AE : ArchimedeanEval S F Prin)
    (D₀ E : Div) where
  Sec : Type
  lam : Sec → Pl → ℝ
  effSec : Sec → Prop
  wgt_pos : ∀ s, effSec s → 0 < S.pair S.L (D₀ + E) + S.r * ∑ v, lam s v * AE.m v

/-- The sub-series over one class, with factored weight. -/
@[expose] public def LatticeParam.subSeries {S : ZetaSetup X Div} {F : Pl → Div}
    {Prin : Div → Prop} {AE : ArchimedeanEval S F Prin} {D₀ E : Div}
    (LP : LatticeParam S F Prin AE D₀ E) : ZetaSeries where
  idx := { s : LP.Sec // LP.effSec s }
  w := fun s => S.pair S.L (D₀ + E) + S.r * ∑ v, LP.lam s.1 v * AE.m v
  w_pos := fun s => LP.wgt_pos s.1 s.2

end ArithCoh.Faltings.Calculus
