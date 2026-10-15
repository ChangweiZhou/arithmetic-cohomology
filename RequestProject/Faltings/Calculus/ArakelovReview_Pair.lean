module

public import RequestProject.Faltings.Calculus.ArakelovReview_Divs
public import RequestProject.Faltings.Calculus.ArakelovReview_Green
public import RequestProject.Faltings.Calculus.CalcPairing
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith

/-!
# Faltings "Calculus on Arithmetic Surfaces" §2 — the intersection product

The Arakelov intersection product on Arakelov divisors:
`(D,E) = (Df,Ef)_fin + Σ_{v∈S∞} ε_v·(−log G_v) + fibre terms`.
The finite pairing is the formal track's `CalcPairing`.
Also the principal divisor `(f)` and canonical class `ω_X` data.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (Pl : Type) [Fintype Pl]
variable (ip : Formal.CalcPairing Div) (gs : GreenSystem Div Pl)
variable (ep : EpsilonData Pl) (fd : FibreDegree Div Pl)

/-- §2: the Arakelov intersection product on Arakelov divisors. -/
@[expose] public def totalPair (D E : ArakelovDivisor Div Pl) : ℝ :=
  ip.pair D.1 E.1
    + ∑ v, ep.eps v * gs.greenLog v D.1 E.1
    + ∑ v, (D.2 v * fd.fibDeg v E.1 + E.2 v * fd.fibDeg v D.1)

/-- Definitional expansion of `totalPair` (for use across files, since
    `unfold` cannot see through the auto-included variables). -/
public theorem totalPair_expand (D E : ArakelovDivisor Div Pl) :
    totalPair Div Pl ip gs ep fd D E
      = ip.pair D.1 E.1
        + ∑ v, ep.eps v * gs.greenLog v D.1 E.1
        + ∑ v, (D.2 v * fd.fibDeg v E.1 + E.2 v * fd.fibDeg v D.1) := rfl

public theorem GreenSystem.greenLog_zero_left (v : Pl) (E : Div) :
    gs.greenLog v 0 E = 0 := by
  have h := gs.add_left v (0 : Div) 0 E
  simp only [add_zero] at h
  linarith

public theorem FibreDegree.fibDeg_zero (v : Pl) : fd.fibDeg v 0 = 0 := by
  have h := fd.add v (0 : Div) 0
  simp only [add_zero] at h
  linarith

/-- §2: a principal Arakelov divisor `(f)`: `finDiv` is the usual divisor of
    the meromorphic function `f ≠ 0`; `archCoeff v = r_v = −∫ log|f| dμ_v`
    for the probability measure `μ_v` on `X_v`. -/
public structure PrincipalDivisorData where
  finDiv : Div
  archCoeff : Pl → ℝ

/-- The Arakelov divisor `(f) = Df + Σ_v r_v F_v`. -/
@[expose] public def PrincipalDivisorData.toArakelov
    (f : PrincipalDivisorData Div Pl) : ArakelovDivisor Div Pl :=
  (f.finDiv, f.archCoeff)

/-- §2: the canonical class `ω_X` (relative dualizing sheaf) with the data
    determining its Arakelov metric: `resLog v P` is the log-norm of the
    residue isomorphism at `P`. The paper: "There is then a unique metric on
    `ω_X` for which the residue mappings are isometries." -/
public structure CanonicalData where
  omega : Div
  resLog : Pl → Div → ℝ

/-- A hermitian metric on `ω_X` at the infinite places, as a log-norm
    function, satisfying the residue-isometry normalization. -/
public structure CanonicalMetric (cd : CanonicalData Div Pl) where
  logNorm : Pl → Div → ℝ
  residue_isometry : ∀ v P, logNorm v P = cd.resLog v P

end ArithCoh.Faltings.Calculus
