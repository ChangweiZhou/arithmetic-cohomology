module

public import RequestProject.Faltings.Calculus.EllipticCurves_Lemma1
public import RequestProject.Faltings.Calculus.EllipticCurves_Lemma2

/-!
# Faltings "Calculus on Arithmetic Surfaces", §7: assembly

Thin assembly for the elliptic-curves section: the genus-1 LEMMA (Green
function, `δ(X)`, metric on `Ω¹`) and THEOREM 7 (genus-1 Noether formula).
-/

namespace ArithCoh.Faltings.Calculus

variable (X : Formal.ArithmeticSurface) (Div : Type) [AddCommGroup Div] [Module ℝ Div]
  [DecidableEq Div]
variable (ιf ιi : Type) [Fintype ιf] [Fintype ιi]

/-- The §7 package: Theorem 7a and 7b together. -/
public theorem genus_one_noether_package
    (D : GenusOneArithmeticData X Div ιf ιi)
    (components : Finset Div) (coeffs : Div → ℝ)
    (FG : FibreGeometry X Div ιf ιi D components coeffs)
    (N : NoetherInput X Div ιf ιi D) :
    D.ip.pair D.canonicalDiv D.relDualizing = 0
      ∧ D.ip.pair D.relDualizing D.relDualizing
        = -totalNoetherV X Div ιf ιi D :=
  ⟨thm7a_canonical_omega X Div ιf ιi D components coeffs FG,
    thm7b_noether X Div ιf ιi D N⟩

end ArithCoh.Faltings.Calculus
