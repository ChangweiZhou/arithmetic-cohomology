module

public import RequestProject.DRR.Divisor.OriginalTwoStageFiniteInsertionDeterminant
public import RequestProject.DRR.Divisor.OrderedArithmeticInsertion

/-!
# The staged ORIGINAL finite determinant insertion equals published two-stage insertion

The previous source built the compatible original S6 tower
  M_A -> M_B -> M_C
from the genuine E-then-F Cartier short exact sequences and used
the EXACT existing `curveInsertionToModel` maps on each stage.
The published `arithmeticTwoStageInsertion` instead uses independently
chosen original `commonCechFiniteModel`s of M_B=N(-F) and M_C=N.

It is NOT enough to assert both constructions induce the same Picard
class; the complete integral line maps must agree after the actual
model comparisons, including their normalized cone signs.

Here we first prove a GENERAL algebraic cancellation lemma for
`PairingMaps.composeInsertion`: if two actual insertion maps are
related by a genuine intermediate line-model change beta and a
genuine final line-model change gamma, those intermediate
comparisons CANCEL INSIDE the actual two-stage tensor insertion.
The proof is on all pure threefold tensors, then by multilinearity
on the full original tensor products. No scalar is assumed.

We instantiate this algebraic lemma using:
  - `curveInsertionToModel_targetChange` for the actual first
    E-insertion and the independently chosen published N(-F) model;
  - `curveInsertionToModel_modelsChange` for the actual second
    F-insertion, relating BOTH its source and target models;
  - actual `modelDeterminantComparison` between independently
    chosen finite-projective original S6 models of N(-F) and N.

The conclusion identifies the new actual compatible two-stage
finite determinant map, after the ORIGINAL final normalized model
comparison, with the EXISTING published
`arithmeticTwoStageInsertion C E F N hN` as an equality of
`O_K`-LINEAR EQUIVALENCES, with the original nonacyclic H1/graded
cone conventions retained.

This result also holds for the opposite insertion order by
interchanging E and F. What is STILL OPEN is the E/F-versus-F/E
graded QUOTIENT-FACTOR exchange with its full Koszul sign,
and its compatibility with the two original finite towers
through the original source swap. This does not prove CUBE/VAR.

NO Lean compilation or #print axioms executed. Source candidate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps
open scoped TensorProduct

namespace ArithCoh.DRR.PairingMaps

variable {R : Type*} [CommRing R]
  {A B B' C D E E' : Type*}
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]
  [AddCommGroup B'] [Module R B']
  [AddCommGroup C] [Module R C]
  [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E]
  [AddCommGroup E'] [Module R E']

/-- EXACT two-stage insertion MODEL-CHANGE cancellation:
one intermediate model is transported forward in the first
insertion and backwards in the second, so its comparison
vanishes in the full two-stage map on original tensor products.
The final normalized comparison remains. -/
theorem composeInsertion_modelsChange
    (i : A ⊗[R] C ≃ₗ[R] B)
    (j : B ⊗[R] D ≃ₗ[R] E)
    (i' : A ⊗[R] C ≃ₗ[R] B')
    (j' : B' ⊗[R] D ≃ₗ[R] E')
    (β : B ≃ₗ[R] B') (γ : E ≃ₗ[R] E')
    (hi : i.trans β = i')
    (hj : j.trans γ =
      (β.rTensor D).trans j') :
    (composeInsertion i j).trans γ = composeInsertion i' j' := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro a z
  induction z using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero, TensorProduct.tmul_zero]
  | add c d hc hd =>
      simpa only [map_add, TensorProduct.tmul_add] using
        congrArg₂ (· + ·) hc hd
  | tmul c d =>
      have h1 := LinearEquiv.congr_fun hi (a ⊗ₜ[R] c)
      have h2 := LinearEquiv.congr_fun hj
        (i (a ⊗ₜ[R] c) ⊗ₜ[R] d)
      change β (i (a ⊗ₜ[R] c)) = i' (a ⊗ₜ[R] c) at h1
      change γ (j (i (a ⊗ₜ[R] c) ⊗ₜ[R] d)) =
        j' (β (i (a ⊗ₜ[R] c)) ⊗ₜ[R] d) at h2
      change γ (j (i (a ⊗ₜ[R] c) ⊗ₜ[R] d)) =
        j' (i' (a ⊗ₜ[R] c) ⊗ₜ[R] d)
      rw [h2, h1]

end ArithCoh.DRR.PairingMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ORIGINAL canonical determinant comparison from the
compatible original two-stage finite model of N to the
published originally chosen S6 finite-projective model of N. -/
def originalTwoStageFiniteToPublishedDeterminant
    (C : LCIProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  modelDeterminantComparison
    (originalTwoStageAmbientFiniteModel
      C.toProjectiveFlatRelativeCurve E F N hN)
    (commonCechFiniteModel
      C.toProjectiveFlatRelativeCurve N hN)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel
        C.toProjectiveFlatRelativeCurve E F N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (originalTwoStageAmbientFiniteModel
        C.toProjectiveFlatRelativeCurve E F N hN).P1)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN).P1)

/-- The ACTUAL compatible two-stage finite insertion map equals
the EXISTING published nonacyclic two-stage insertion after its
genuine original S6 target-model comparison.
All original degree-one cone/Koszul normalization is preserved
by the already-proved one-stage `curveInsertionToModel` model
change theorems. No CUBE or desired scalar equality is assumed. -/
theorem originalTwoStageFiniteInsertion_eq_published
    (C : LCIProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageFiniteInsertion
      C.toProjectiveFlatRelativeCurve E F N hN).trans
        (originalTwoStageFiniteToPublishedDeterminant C E F N hN) =
      arithmeticTwoStageInsertion C E F N hN := by
  let C₀ := C.toProjectiveFlatRelativeCurve
  let hNF : LocallyRankOne (twistDown F.ι N) :=
    locallyRankOne_twistDown F.ι N F.cartier hN
  let A := originalTwoStageKernelFiniteModel C₀ E F N hN
  let B := originalTwoStageIntermediateFiniteModel C₀ E F N hN
  let B' := commonCechFiniteModel C₀ (twistDown F.ι N) hNF
  let T := originalTwoStageAmbientFiniteModel C₀ E F N hN
  let T' := commonCechFiniteModel C₀ N hN
  let a0 := integralDeterminantData (𝓞 K) K A.P0
  let a1 := integralDeterminantData (𝓞 K) K A.P1
  let b0 := integralDeterminantData (𝓞 K) K B.P0
  let b1 := integralDeterminantData (𝓞 K) K B.P1
  let b0' := integralDeterminantData (𝓞 K) K B'.P0
  let b1' := integralDeterminantData (𝓞 K) K B'.P1
  let t0 := integralDeterminantData (𝓞 K) K T.P0
  let t1 := integralDeterminantData (𝓞 K) K T.P1
  let t0' := integralDeterminantData (𝓞 K) K T'.P0
  let t1' := integralDeterminantData (𝓞 K) K T'.P1
  let i := originalTwoStageFirstFiniteInsertion C₀ E F N hN
  let j := originalTwoStageSecondFiniteInsertion C₀ E F N hN
  let i' := arithmeticInsertion C E (twistDown F.ι N) hNF
  let j' := arithmeticInsertion C F N hN
  let β := modelDeterminantComparison B B' b0 b1 b0' b1'
  let γ := modelDeterminantComparison T T' t0 t1 t0' t1'
  have hi : i.trans β = i' :=
    originalTwoStageFirstFiniteInsertion_targetChange
      C₀ E F N hN B' b0' b1'
  have hj : j.trans γ = (β.rTensor
      ((curveAcyclicQuotientData C₀ F N (hN := hN)).lattice)).trans j' := by
    exact curveInsertionToModel_modelsChange
      C₀ F N hN B B'
      b0 b1 b0' b1'
      T T' t0 t1 t0' t1'
  change (PairingMaps.composeInsertion i j).trans γ =
    PairingMaps.composeInsertion i' j'
  exact PairingMaps.composeInsertion_modelsChange i j i' j' β γ hi hj

end ArithCoh.DRR.Divisor
