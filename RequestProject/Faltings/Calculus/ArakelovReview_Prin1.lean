module

public import RequestProject.Faltings.Calculus.ArakelovReview_Pair

/-!
# Faltings "Calculus on Arithmetic Surfaces" §2 — linear equivalence

A principal divisor `(f)` has intersection-product zero with any Arakelov
divisor (the paper p. 392), i.e. the product factors through linear
equivalence.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (Pl : Type) [Fintype Pl]
variable (ip : Formal.CalcPairing Div) (gs : GreenSystem Div Pl)
variable (ep : EpsilonData Pl) (fd : FibreDegree Div Pl)

/-- §2 (named analytic input): the product-formula package. For a principal
    divisor `(f)`, the finite intersection against any `E` is cancelled by
    the archimedean Green terms with the chosen coefficients
    `r_v = −∫ log|f| dμ_v`, and the archimedean fibre-degree of `(f)`'s
    finite part vanishes. -/
public structure ProductFormulaInput where
  cancel : ∀ (f : PrincipalDivisorData Div Pl) (E : Div),
    ip.pair f.finDiv E
      + ∑ v, ep.eps v * gs.greenLog v f.finDiv E
      + ∑ v, f.archCoeff v * fd.fibDeg v E = 0
  fibDeg_prin : ∀ (f : PrincipalDivisorData Div Pl) (v : Pl),
    fd.fibDeg v f.finDiv = 0

/-- §2: a principal divisor has intersection-product zero with any Arakelov
    divisor. -/
public theorem principal_divisor_orthogonal
    (pf : ProductFormulaInput Div Pl ip gs ep fd)
    (f : PrincipalDivisorData Div Pl)
    (E : ArakelovDivisor Div Pl) : totalPair Div Pl ip gs ep fd f.toArakelov E = 0 := by
  have h1 := pf.cancel f E.1
  have h2 : ∑ v, E.2 v * fd.fibDeg v f.finDiv = 0 :=
    Finset.sum_eq_zero (fun v _ => by rw [pf.fibDeg_prin f v, mul_zero])
  have h3 : ∑ v, (f.archCoeff v * fd.fibDeg v E.1
        + E.2 v * fd.fibDeg v f.finDiv)
      = ∑ v, f.archCoeff v * fd.fibDeg v E.1
        + ∑ v, E.2 v * fd.fibDeg v f.finDiv :=
    Finset.sum_add_distrib
  show ip.pair f.finDiv E.1 + ∑ v, ep.eps v * gs.greenLog v f.finDiv E.1
    + ∑ v, (f.archCoeff v * fd.fibDeg v E.1 + E.2 v * fd.fibDeg v f.finDiv)
    = 0
  rw [h3, h2, add_zero]
  exact h1

end ArithCoh.Faltings.Calculus
