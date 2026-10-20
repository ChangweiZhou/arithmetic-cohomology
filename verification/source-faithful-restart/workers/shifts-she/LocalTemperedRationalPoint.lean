import TemperedFundamentalGroups.Tempered.Galois
import TemperedFundamentalGroups.SemistableReduction.UniqueExtDVR
import Mathlib.FieldTheory.KrullTopology

/-!
# Full Galois action at a rational point of the actual tempered category

The base valuation ring is the original complete DVR, and its extension to an algebraic
geometric-point field is preserved by every base-field automorphism, by unique extension.
The action below is on the actual `TempObj` category, not replacement covering objects.
A tempered path from this rational point to the pinned generic point is not constructed here.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Pi1.Orbifold
open TemperedFundamentalGroups
universe u
namespace Iut.SourceFaithful.LocalTemperedRationalPoint

section Valuations
variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
variable (O : ValuationSubring K) [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Algebra.IsAlgebraic K Ω]
variable (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

include hV in
/-- Every base-field automorphism preserves the actual extending valuation ring.
No valuation-preservation premise is assumed. -/
theorem mem_valuation_iff (sigma : Ω ≃ₐ[K] Ω) (x : Ω) :
    sigma x ∈ V ↔ x ∈ V := by
  have hcomp : (V.comap sigma.toRingHom).comap (algebraMap K Ω) = O := by
    calc
      (V.comap sigma.toRingHom).comap (algebraMap K Ω) =
          V.comap (algebraMap K Ω) := by
        rw [ValuationSubring.comap_comap]
        congr 1
        ext a
        exact sigma.commutes a
      _ = O := hV
  have heq : V.comap sigma.toRingHom = V :=
    TemperedFundamentalGroups.SemistableReduction.CrossingAux.eq_of_comap_eq_dvr O hcomp hV
  change x ∈ V.comap sigma.toRingHom ↔ x ∈ V
  rw [heq]

end Valuations

section Action
variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
variable (O : ValuationSubring K) [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Algebra.IsAlgebraic K Ω]
variable (R : Type u) [CommRing R] [Algebra K R] [Algebra R K]
variable [Algebra R Ω] [IsScalarTower K R Ω] [IsScalarTower R K Ω]
variable (A : Type u) [Group A] [MulSemiringAction A R] [SMulCommClass A K R]
variable (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

/-- At a rational point `R → K`, base-field automorphisms are `R`-linear. -/
def rationalAut (sigma : Ω ≃ₐ[K] Ω) : Ω ≃ₐ[R] Ω :=
  { sigma.toRingEquiv with
    commutes' r := by
      rw [IsScalarTower.algebraMap_apply R K Ω]
      exact sigma.commutes (algebraMap R K r) }

include hV in
/-- The full absolute Galois group maps to the decomposition group at a rational point. -/
def rationalDecomposition : (Ω ≃ₐ[K] Ω) →* decompositionGroup R V where
  toFun sigma := ⟨rationalAut R sigma, mem_valuation_iff O V hV sigma⟩
  map_one' := Subtype.ext (AlgEquiv.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (AlgEquiv.ext fun _ => rfl)

include hV in
/-- Full Galois action on every actual tempered cover at the rational point. -/
def rationalAction : (Ω ≃ₐ[K] Ω) →* temperedPi1 O R A V hV :=
  (galoisToTempered O R A hV).comp (rationalDecomposition O R V hV)

include hV in
/-- On every actual representative, act on its algebraic coordinate and retain its
special-fibre cover point; unique extension proves that this is well defined. -/
theorem rationalAction_app_mk (sigma : Ω ≃ₐ[K] Ω) (X : TempObj O R A)
    (q : TempObj.PreFibre Ω V hV X) :
    (rationalAction O R A V hV sigma).app X (Quotient.mk _ q) =
      Quotient.mk _ (TempObj.preGalois hV X (rationalAut R sigma)
        (mem_valuation_iff O V hV sigma) q) := rfl

include hV in
/-- The action commutes with the original tempered-to-etale comparison, without changing
any covering object or defining a new comparison. -/
theorem rationalAction_comparison (sigma : Ω ≃ₐ[K] Ω) :
    temperedToEtale O R A V hV (rationalAction O R A V hV sigma) =
      galoisToEtale R A Ω (rationalAut R sigma) :=
  temperedToEtale_galoisToTempered hV (rationalDecomposition O R V hV sigma)

include hV in
/-- The action is continuous in the original Krull and full fibre-automorphism topologies.
A finite set of fibre elements is fixed by fixing finitely many algebraic cover coordinates. -/
theorem rationalAction_continuous : Continuous (rationalAction O R A V hV) := by
  classical
  haveI : Algebra.IsIntegral K Ω := Algebra.IsAlgebraic.isIntegral
  refine FibreAut.continuous_of_stabilizer _ _ fun T => ?_
  let q (p : Σ X : TempObj O R A, (tempFibre O R A V hV).obj X) := Quotient.out p.2
  let U : Set (Ω ≃ₐ[K] Ω) := ⋂ p ∈ T, ⋂ i : Fin p.1.Lv.L.n,
    {sigma | sigma ((q p).1.1 (Ideal.Quotient.mk p.1.Lv.L.I (MvPolynomial.X i))) =
      (q p).1.1 (Ideal.Quotient.mk p.1.Lv.L.I (MvPolynomial.X i))}
  have hU : IsOpen U := isOpen_biInter_finset fun p _ => isOpen_iInter_of_finite fun i =>
    stabilizer_isOpen_of_isIntegral _
  refine Filter.mem_of_superset (hU.mem_nhds ?_) ?_
  · simp only [U, Set.mem_iInter, Set.mem_setOf_eq]
    intro p hp i
    rfl
  · intro sigma hs p hp
    simp only [U, Set.mem_iInter, Set.mem_setOf_eq] at hs
    have ht : ((rationalAut R sigma : Ω →ₐ[R] Ω).comp (q p).1.1) = (q p).1.1 := by
      apply Ideal.Quotient.algHom_ext _
      apply MvPolynomial.algHom_ext
      intro i
      exact hs p hp i
    have hq : TempObj.preGalois hV p.1 (rationalAut R sigma)
        (mem_valuation_iff O V hV sigma) (q p) = q p := by
      apply Subtype.ext
      change (((rationalAut R sigma : Ω →ₐ[R] Ω).comp (q p).1.1), (q p).1.2) =
        ((q p).1.1, (q p).1.2)
      exact congrArg (fun t => (t, (q p).1.2)) ht
    have hpq : Quotient.mk _ (q p) = p.2 := Quotient.out_eq _
    rw [← hpq, rationalAction_app_mk, hq]

end Action
end Iut.SourceFaithful.LocalTemperedRationalPoint

#print axioms Iut.SourceFaithful.LocalTemperedRationalPoint.mem_valuation_iff
#print axioms Iut.SourceFaithful.LocalTemperedRationalPoint.rationalDecomposition
#print axioms Iut.SourceFaithful.LocalTemperedRationalPoint.rationalAction
#print axioms Iut.SourceFaithful.LocalTemperedRationalPoint.rationalAction_comparison

#print axioms Iut.SourceFaithful.LocalTemperedRationalPoint.rationalAction_continuous
