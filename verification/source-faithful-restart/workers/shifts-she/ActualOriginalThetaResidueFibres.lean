import SourceThetaDataCarrier
import ActualOriginalThetaResidueLocal
import ActualNativeKummerTwist
import Pi1.Orbifold.GaloisAction

/-!
# Genuine native GK action on EVERY cover fiber at the ORIGINAL marked residue

All algebra maps are actual finite-etale-cover fibers of nativeAffine.R and
its original residue restriction. The action is literal postcomposition by
native field Galois automorphisms. Naturality, the group law and continuity
are derived; no arbitrary GK->PiX map is supplied.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaResidueFibres
open NumberField CategoryTheory WeierstrassCurve Iut.Anabelian
open Pi1.Orbifold
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D) (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)
variable (S : OriginalPointResidue h27 D w htwo hw z j)

/-- The SAME original residue point, without an independent evaluation parameter. -/
abbrev point := nativeEvaluation h27 D w htwo hw z j S
/-- EVERY genuine equivariant finite-etale cover of the original local curve. -/
abbrev Covers := EquivEtale (nativeAffine h27 D w).R (nativeAffine h27 D w).A
/-- Literal true cover fibers at the original normalization residue. -/
abbrev fibre := evaluationFibre h27 D w (point h27 D w htwo hw z j S)

/-- Galois postcomposition is invertible on every actual geometric cover fiber. -/
def fibreEquiv (sigma : GK h27 D w) (X : Covers h27 D w) :
    (fibre h27 D w htwo hw z j S).obj X ≃ (fibre h27 D w htwo hw z j S).obj X where
  toFun := evaluationGaloisMap h27 D w (point h27 D w htwo hw z j S) sigma X
  invFun := evaluationGaloisMap h27 D w (point h27 D w htwo hw z j S) sigma⁻¹ X
  left_inv t := by
    letI := (evaluationEmbedding h27 D w (point h27 D w htwo hw z j S)).toAlgebra
    apply AlgHom.ext
    intro x
    change (galoisAction h27 D w sigma)⁻¹
      (galoisAction h27 D w sigma
        (evaluationValue h27 D w (point h27 D w htwo hw z j S) X t x)) =
        evaluationValue h27 D w (point h27 D w htwo hw z j S) X t x
    exact (galoisAction h27 D w sigma).symm_apply_apply _
  right_inv t := by
    letI := (evaluationEmbedding h27 D w (point h27 D w htwo hw z j S)).toAlgebra
    apply AlgHom.ext
    intro x
    change galoisAction h27 D w sigma
      ((galoisAction h27 D w sigma)⁻¹
        (evaluationValue h27 D w (point h27 D w htwo hw z j S) X t x)) =
        evaluationValue h27 D w (point h27 D w htwo hw z j S) X t x
    exact (galoisAction h27 D w sigma).apply_symm_apply _

/-- This is a homomorphism into the actual natural-automorphism group of ALL cover fibers. -/
def evaluationAction : GK h27 D w →* FibreAut (fibre h27 D w htwo hw z j S) where
  toFun sigma := FibreAut.ofEquivs
    (fibreEquiv h27 D w htwo hw z j S sigma)
    (fun phi t => evaluationGaloisMap_natural h27 D w
      (point h27 D w htwo hw z j S) sigma phi t)
  map_one' := FibreAut.ext fun X t => by
    letI := (evaluationEmbedding h27 D w (point h27 D w htwo hw z j S)).toAlgebra
    apply AlgHom.ext
    intro x
    rfl
  map_mul' sigma tau := FibreAut.ext fun X t => by
    letI := (evaluationEmbedding h27 D w (point h27 D w htwo hw z j S)).toAlgebra
    apply AlgHom.ext
    intro x
    rfl

/-- Action is literally the original field Galois action on algebraic cover values. -/
theorem evaluationAction_value (sigma : GK h27 D w) (X : Covers h27 D w)
    (t : (fibre h27 D w htwo hw z j S).obj X) (x : X.B) :
    evaluationValue h27 D w (point h27 D w htwo hw z j S) X
      ((evaluationAction h27 D w htwo hw z j S sigma).app X t) x =
    galoisAction h27 D w sigma
      (evaluationValue h27 D w (point h27 D w htwo hw z j S) X t x) := rfl

/-- Every actual algebraic value has an open native GK stabilizer. -/
theorem isOpen_value_stabilizer
    (x : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :
    IsOpen {sigma : GK h27 D w | galoisAction h27 D w sigma x = x} := by
  let K0 := ActualNonarchPrimeStrip.localField D w
  let O := PadicAlgCl (ActualNonarchPrimeStrip.prime D w)
  letI : Algebra.IsIntegral K0 O := ⟨fun a =>
    (Algebra.IsIntegral.isIntegral (R := ℚ_[ActualNonarchPrimeStrip.prime D w]) a).tower_top⟩
  exact stabilizer_isOpen_of_isIntegral x

/-- The native field action is CONTINUOUS in the actual full fiber-automorphism topology. -/
theorem evaluationAction_continuous :
    Continuous (evaluationAction h27 D w htwo hw z j S) := by
  let e := point h27 D w htwo hw z j S
  letI := (evaluationEmbedding h27 D w e).toAlgebra
  refine FibreAut.continuous_of_stabilizer _ _ fun T => ?_
  let U : Set (GK h27 D w) := ⋂ p ∈ T, ⋂ i : Fin p.1.n,
    {sigma | galoisAction h27 D w sigma
      (evaluationValue h27 D w e p.1 p.2 (Ideal.Quotient.mk p.1.I (MvPolynomial.X i))) =
      evaluationValue h27 D w e p.1 p.2 (Ideal.Quotient.mk p.1.I (MvPolynomial.X i))}
  have hU : IsOpen U := isOpen_biInter_finset fun p _ => isOpen_iInter_of_finite fun i =>
    isOpen_value_stabilizer h27 D w _
  refine Filter.mem_of_superset (hU.mem_nhds ?_) ?_
  · simp only [U,Set.mem_iInter,Set.mem_setOf_eq]
    intro p hp i
    rfl
  · intro sigma hs p hp
    simp only [U,Set.mem_iInter,Set.mem_setOf_eq] at hs
    change evaluationGaloisMap h27 D w e sigma p.1 p.2 = p.2
    apply Ideal.Quotient.algHom_ext _
    apply MvPolynomial.algHom_ext
    intro i
    exact hs p hp i

end Iut.SourceFaithful.ActualOriginalThetaResidueFibres
