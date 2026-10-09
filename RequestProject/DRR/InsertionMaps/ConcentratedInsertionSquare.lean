module

public import RequestProject.DRR.InsertionMaps.AcyclicRowCoordinates

/-! The product/geometric determinant square before specialization to
derived curve cohomology. The actual curve adapter supplies every map and
component identity from the previously constructed geometric producers. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
universe u v
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace ArithCoh.DRR.InsertionMaps
open SerreLambda AcyclicModel ExtensionModel

variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K]
  [FaithfulSMul R K]
  {U0 U1 V0 V1 W0 W1 A B D : Type u}
  [AddCommGroup U0] [Module R U0] [AddCommGroup U1] [Module R U1]
  [AddCommGroup V0] [Module R V0] [AddCommGroup V1] [Module R V1]
  [AddCommGroup W0] [Module R W0] [AddCommGroup W1] [Module R W1]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup D] [Module R D]
  {dU : U0 →ₗ[R] U1} {dV : V0 →ₗ[R] V1} {dW : W0 →ₗ[R] W1}
  {E : ExactTwoTerm dU dV dW}
  [Module.Finite R A] [Module.Projective R A] [Subsingleton (TwoTermH1 dU)]
  [Module.Projective R (TwoTermH0 dW)] [Subsingleton (TwoTermH1 dW)]
  (e : A ≃ₗ[R] TwoTermH0 dU) (G : ExactRow R A B D)
  (γ : TwoTermH0 dW ≃ₗ[R] D) (s : G.Section)
  (L : CompatibleLift E (concentratedModel e))
  (f : TwoTermHom (P0 := A × TwoTermH0 dW) (P1 := PUnit.{u + 1})
    (Q0 := B) (Q1 := PUnit.{u + 1}) L.differential (0 : B →ₗ[R] PUnit.{u + 1}))
  (hf : IsQuasiIso f)
  (h0 : f.f0 = (acyclicRowSplit (concentratedModel e) G γ s).toLinearMap)
  (h1 : f.f1 = LinearMap.id)
  (a : IntegralDeterminantData R K A)
  (m : IntegralDeterminantData R K (A × TwoTermH0 dW))
  (b : IntegralDeterminantData R K B) (c : IntegralDeterminantData R K D)

include h0 h1 in
/-- The full integral line square, with the independently supplied middle
frame and the actual row and chain-map component data. -/
theorem concentratedInsertion_square :
    ((CompatibleLift.compatibleInsertion L a (zeroDeterminantData (R := R) (K := K))
      m (c.pullback γ)).trans
      (twoTermDetTransport m (zeroDeterminantData (R := R) (K := K))
        b (zeroDeterminantData (R := R) (K := K)) f hf)).trans
        (concentratedLambdaEquiv b.lattice) =
    (TensorProduct.congr (concentratedLambdaEquiv a.lattice)
      (LinearEquiv.refl R c.lattice)).trans (rowDeterminantMap a b c G s) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  apply Subtype.ext
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  haveI : Subsingleton (concentratedModel e).P1 :=
    inferInstanceAs (Subsingleton PUnit.{u + 1})
  have hz : L.differential = 0 := by
    apply LinearMap.ext
    intro z
    change (L.differential z : PUnit.{u + 1}) = 0
    exact Subsingleton.elim _ _
  have ht := degreeZeroTransport_coordinate_hom
    (dA := L.differential) (dB := (0 : B →ₗ[R] PUnit.{u + 1}))
    hz rfl
    (acyclicRowSplit (concentratedModel e) G γ s) f hf h0 h1 m b
    (CompatibleLift.compatibleInsertion L a
      (zeroDeterminantData (R := R) (K := K)) m (c.pullback γ) (x ⊗ₜ[R] y))
  rw [ht]
  have hi := KernelComparison.compatibleInsertion_coordinate_product L a
    (zeroDeterminantData (R := R) (K := K)) m (c.pullback γ) x y
  simp only [zeroDeterminantData, Nat.zero_mul, pow_zero, mul_one] at hi
  change (concentratedLambdaEquiv m.lattice
    (CompatibleLift.compatibleInsertion L a
      (zeroDeterminantData (R := R) (K := K)) m (c.pullback γ) (x ⊗ₜ[R] y)) : K) =
    rowScalar a m (c.pullback γ) (finiteRow0 (dC := dW) (concentratedModel e))
      (KernelComparison.productSection (concentratedModel e)) *
        ((concentratedLambdaEquiv a.lattice x : K) * (y : K)) at hi
  rw [hi, rowDeterminantMap_coordinate]
  have hm : (Submodule.tensorEquivMul a.lattice c.lattice
      (concentratedLambdaEquiv a.lattice x ⊗ₜ[R] y) : K) =
      (concentratedLambdaEquiv a.lattice x : K) * (y : K) := rfl
  change _ = rowScalar a b c G s *
    (Submodule.tensorEquivMul a.lattice c.lattice
      (concentratedLambdaEquiv a.lattice x ⊗ₜ[R] y) : K)
  rw [hm, ← mul_assoc, acyclicRowSplit_scalar (concentratedModel e) G γ s a m b c]

section ModelChange
variable {P P₀ Q T T₀ H J : Type u}
  [AddCommGroup P] [Module R P] [AddCommGroup P₀] [Module R P₀]
  [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module R T]
  [AddCommGroup T₀] [Module R T₀] [AddCommGroup H] [Module R H]
  [AddCommGroup J] [Module R J]

/-- Transport a proved geometric insertion square through independently
normalized source and target comparisons. The curve specialization supplies
all four diagram identities from the original S6 and actual geometric maps. -/
theorem insertionH0_transport_square
    (k : P ≃ₗ[R] P₀) (t : T₀ ≃ₗ[R] T)
    (i : (P ⊗[R] Q) ≃ₗ[R] T) (i₀ : (P₀ ⊗[R] Q) ≃ₗ[R] T₀)
    (hP : P ≃ₗ[R] H) (hP₀ : P₀ ≃ₗ[R] H)
    (hT : T ≃ₗ[R] J) (hT₀ : T₀ ≃ₗ[R] J) (j : (H ⊗[R] Q) ≃ₗ[R] J)
    (hi : i = ((TensorProduct.congr k (LinearEquiv.refl R Q)).trans i₀).trans t)
    (ht : t.trans hT = hT₀)
    (h₀ : i₀.trans hT₀ = (TensorProduct.congr hP₀ (LinearEquiv.refl R Q)).trans j)
    (hk : k.trans hP₀ = hP) :
    i.trans hT = (TensorProduct.congr hP (LinearEquiv.refl R Q)).trans j := by
  rw [hi, LinearEquiv.trans_assoc, ht, LinearEquiv.trans_assoc, h₀,
    ← LinearEquiv.trans_assoc]
  congr 1
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  change (hP₀ (k x)) ⊗ₜ[R] y = hP x ⊗ₜ[R] y
  exact congrArg (fun z => z ⊗ₜ[R] y) (LinearEquiv.congr_fun hk x)

end ModelChange
end ArithCoh.DRR.InsertionMaps
