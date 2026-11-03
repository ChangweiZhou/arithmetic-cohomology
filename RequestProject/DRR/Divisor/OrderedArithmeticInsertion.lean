module

public import RequestProject.DRR.Divisor.CurveInsertionMaps
public import RequestProject.DRR.PairingMaps.InsertionCoherence

/-!
# Ordered finite-flat divisor insertions on the original S6 determinant

For the original LCI arithmetic curve, given finite-flat effective Cartier
divisors E,F and a genuine line sheaf N, construct

  lambda(N(-F)(-E)) tensor Q_E(N(-F)) tensor Q_F(N) → lambda(N),

where Q_D(M) is the *actual integral* determinant of H⁰(D,M|D), and the
arrow is the composition of the two independently constructed original
nonacyclic `arithmeticInsertion` equivalences.

No H¹ vanishing is assumed on N(-F)(-E), N(-F), or N. The original S6
determinant models retain all their degree-one cohomology and torsion.

The pure tensor theorem proves this really is the two-stage geometric
insertion (no freely chosen comparison scalar), while the three-stage
associativity specializes existing exact tensor coherence to three original
insertion maps.

Important open frontier: this is ordered composition. Exchanging E and F,
identifying the iterated twists, comparing supported quotients and proving
the graded Koszul sign remain separate. No general CUBE or Quillen metric.
No Lean compilation was run in this round.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Actual two-stage nonacyclic S6 insertion, first E on N(-F), then F on N.
The type is inferred from the two genuine integral determinant equivalences
and the exact (non-graded) tensor associator. -/
def arithmeticTwoStageInsertion
    (C : LCIProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  PairingMaps.composeInsertion
    (arithmeticInsertion C E (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN))
    (arithmeticInsertion C F N hN)

set_option maxRecDepth 10000 in
/-- The value of the two-stage insertion on ORIGINAL cohomological determinant
vectors and both ORIGINAL finite-flat supported quotient vectors. -/
theorem arithmeticTwoStageInsertion_tmul
    (C : LCIProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (a : arithmeticLambdaLine C (twistDown E.ι (twistDown F.ι N))
      (locallyRankOne_twistDown E.ι (twistDown F.ι N) E.cartier
        (locallyRankOne_twistDown F.ι N F.cartier hN)))
    (u : ↥((curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
      (twistDown F.ι N)
      (hN := locallyRankOne_twistDown F.ι N F.cartier hN)).lattice :
        Submodule (𝓞 K) K))
    (v : ↥((curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve F N
      (hN := hN)).lattice : Submodule (𝓞 K) K)) :
    arithmeticTwoStageInsertion C E F N hN
      (a ⊗ₜ[𝓞 K] (u ⊗ₜ[𝓞 K] v)) =
        arithmeticInsertion C F N hN
          ((arithmeticInsertion C E (twistDown F.ι N)
            (locallyRankOne_twistDown F.ι N F.cartier hN)
            (a ⊗ₜ[𝓞 K] u)) ⊗ₜ[𝓞 K] v) := by
  exact PairingMaps.composeInsertion_tmul
    (arithmeticInsertion C E (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN))
    (arithmeticInsertion C F N hN) a u v

/-- The original S6 three-stage insertion in left-bracketed quotient order:
E on N(-G)(-F), then F on N(-G), then G on N. -/
def arithmeticThreeStageInsertionLeft
    (C : LCIProjectiveFlatRelativeCurve K)
    (E F G : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  PairingMaps.composeInsertion
    (arithmeticTwoStageInsertion C E F (twistDown G.ι N)
      (locallyRankOne_twistDown G.ι N G.cartier hN))
    (arithmeticInsertion C G N hN)

/-- Same actual original S6 maps in right-bracketed quotient order. -/
def arithmeticThreeStageInsertionRight
    (C : LCIProjectiveFlatRelativeCurve K)
    (E F G : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  PairingMaps.composeInsertion
    (arithmeticInsertion C E (twistDown F.ι (twistDown G.ι N))
      (locallyRankOne_twistDown F.ι (twistDown G.ι N) F.cartier
        (locallyRankOne_twistDown G.ι N G.cartier hN)))
    (arithmeticTwoStageInsertion C F G N hN)

/-- For three *original* Cartier insertions the associativity square is
exactly the proved tensor reassociation, without an independent coherence
assumption. The theorem's full equality retains the actual S6 lines. -/
theorem arithmeticThreeStageInsertion_associator
    (C : LCIProjectiveFlatRelativeCurve K)
    (E F G : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    arithmeticThreeStageInsertionLeft C E F G N hN =
      (TensorProduct.congr (LinearEquiv.refl _ _)
        (TensorProduct.assoc _ _ _ _)).trans
        (arithmeticThreeStageInsertionRight C E F G N hN) :=
  PairingMaps.composeInsertion_assoc
    (arithmeticInsertion C E (twistDown F.ι (twistDown G.ι N))
      (locallyRankOne_twistDown F.ι (twistDown G.ι N) F.cartier
        (locallyRankOne_twistDown G.ι N G.cartier hN)))
    (arithmeticInsertion C F (twistDown G.ι N)
      (locallyRankOne_twistDown G.ι N G.cartier hN))
    (arithmeticInsertion C G N hN)

end ArithCoh.DRR.Divisor
