import GateAFiniteThetaWeightThree
import Mathlib.RingTheory.Norm.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.AlgebraTower

/-!
# Faithful evaluation of the actual Tate coordinate ring

The coordinate ring is evaluated at the original pinned Tate X,Y series on
the complement of the literal q-orbit. The proved Weierstrass equation makes
this an actual ring map. Its injectivity follows by the algebra norm and the
infinitely many distinct X(sphereWitness n), not by an assumed algebraization.
This is the independence input for higher-weight coordinate-span arguments.
-/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaCoordinateEvaluation
open TateCurvesTheta Polynomial WeierstrassCurve.Affine
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (T : TateParameter K)
abbrev OffOrbit := {u : Kˣ // ∀ n : ℤ, (T.q : K) ^ n * (u : K) ≠ 1}
abbrev Curve := T.tateCurve.toAffine

/-- Genuine coordinate-ring evaluation into functions of actual Tate representatives. -/
def evaluation (h12 : (12 : K) ≠ 0) :
    WeierstrassCurve.Affine.CoordinateRing (Curve T) →+* (OffOrbit T → K) :=
  RingHom.pi fun u => AdjoinRoot.evalEval (T.tatePoint_mem' h12 u.2)

theorem evaluation_basis (h12 : (12 : K) ≠ 0) (p q : K[X]) (u : OffOrbit T) :
    evaluation T h12 (p • (1 : WeierstrassCurve.Affine.CoordinateRing (Curve T)) +
      q • CoordinateRing.mk (Curve T) (Polynomial.X : K[X][X])) u =
      p.eval (T.X u.1) + q.eval (T.X u.1) * T.Y u.1 := by
  change AdjoinRoot.evalEval (T.tatePoint_mem' h12 u.2) (p • (1 : WeierstrassCurve.Affine.CoordinateRing (Curve T)) +
    q • CoordinateRing.mk (Curve T) (Polynomial.X : K[X][X])) = _
  rw [CoordinateRing.smul, CoordinateRing.smul, map_add, map_mul, map_mul, map_one,
    mul_one]
  have hof (a : K[X]) :
      AdjoinRoot.evalEval (T.tatePoint_mem' h12 u.2)
        ((AdjoinRoot.of (Curve T).polynomial) a) = a.eval (T.X u.1) := by
    change AdjoinRoot.evalEval (T.tatePoint_mem' h12 u.2)
      (AdjoinRoot.mk (Curve T).polynomial (C a)) = _
    rw [AdjoinRoot.evalEval_mk]
    simp [Polynomial.evalEval]
  have hroot : AdjoinRoot.evalEval (T.tatePoint_mem' h12 u.2)
      (AdjoinRoot.root (Curve T).polynomial) = T.Y u.1 := by
    change AdjoinRoot.evalEval (T.tatePoint_mem' h12 u.2)
      (AdjoinRoot.mk (Curve T).polynomial (Polynomial.X : K[X][X])) = _
    rw [AdjoinRoot.evalEval_mk]
    simp [Polynomial.evalEval]
  erw [hof, hof, hroot]

/-- No nonzero algebraic coordinate function vanishes on every actual Tate representative. -/
theorem evaluation_injective (h12 : (12 : K) ≠ 0) :
    Function.Injective (evaluation T h12) := by
  apply (injective_iff_map_eq_zero (evaluation T h12)).mpr
  intro r hr
  obtain ⟨p, q, hpq⟩ := CoordinateRing.exists_smul_basis_eq r
  let P := Algebra.norm K[X] r
  have hroot (n : ℕ) : P.IsRoot (T.X (T.sphereWitness n)) := by
    let u : OffOrbit T := ⟨T.sphereWitness n, T.sphereWitness_off_orbit n⟩
    have hz : p.eval (T.X u.1) + q.eval (T.X u.1) * T.Y u.1 = 0 := by
      rw [← evaluation_basis T h12 p q u, hpq, hr]
      rfl
    have heq := (T.tateCurve_equation_iff (T.X u.1) (T.Y u.1)).mp
      (T.tatePoint_mem' h12 u.2)
    change Polynomial.eval (T.X u.1) (Algebra.norm K[X] r) = 0
    rw [← hpq, CoordinateRing.norm_smul_basis]
    simp only [Curve, eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_C,
      TateParameter.tateCurve_a₁, TateParameter.tateCurve_a₂,
      TateParameter.tateCurve_a₃, TateParameter.tateCurve_a₄, TateParameter.tateCurve_a₆,
      one_mul, zero_mul, add_zero, zero_add]
    linear_combination
      (p.eval (T.X u.1) - q.eval (T.X u.1) * (T.Y u.1 + T.X u.1)) * hz +
        q.eval (T.X u.1) ^ 2 * heq
  have hpzero : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.infinite_range_of_injective (GateAFiniteThetaWeightThree.X_witness_injective T)).mono
      (by rintro x ⟨n, rfl⟩; exact hroot n))
  exact (Algebra.norm_eq_zero_iff_of_basis (CoordinateRing.basis (Curve T))).mp hpzero

/-- Evaluation fixes the literal scalar coefficients of the original curve. -/
theorem evaluation_algebraMap (h12 : (12 : K) ≠ 0) (a : K) (u : OffOrbit T) :
    evaluation T h12 (algebraMap K (WeierstrassCurve.Affine.CoordinateRing (Curve T)) a) u = a := by
  have h := evaluation_basis T h12 (C a) 0 u
  have hCA : (C a) • (1 : WeierstrassCurve.Affine.CoordinateRing (Curve T)) =
      algebraMap K (WeierstrassCurve.Affine.CoordinateRing (Curve T)) a := by
    change (algebraMap K K[X] a) • (1 : WeierstrassCurve.Affine.CoordinateRing (Curve T)) = _
    rw [IsScalarTower.algebraMap_smul, Algebra.smul_def, mul_one]
  simpa only [hCA, zero_smul, add_zero, eval_C, eval_zero, zero_mul] using h

/-- The actual coordinate evaluation is a K-algebra map, not merely a set map. -/
def evaluationAlg (h12 : (12 : K) ≠ 0) :
    WeierstrassCurve.Affine.CoordinateRing (Curve T) →ₐ[K] (OffOrbit T → K) where
  toRingHom := evaluation T h12
  commutes' a := by
    funext u
    exact evaluation_algebraMap T h12 a u

/-- All reduced coordinate monomials form the genuine K-basis of the curve ring. -/
def coordinateBasis : Module.Basis (ℕ × Fin 2) K
    (WeierstrassCurve.Affine.CoordinateRing (Curve T)) :=
  (Polynomial.basisMonomials K).smulTower (CoordinateRing.basis (Curve T))

/-- All-degree polynomial independence after evaluation at literal Tate representatives. -/
theorem coordinate_monomials_independent (h12 : (12 : K) ≠ 0) :
    LinearIndependent K (fun ij => evaluationAlg T h12 (coordinateBasis T ij)) :=
  (coordinateBasis T).linearIndependent.map' (evaluationAlg T h12).toLinearMap
    (LinearMap.ker_eq_bot.mpr (evaluation_injective T h12))

end Iut.SourceFaithful.GateAFiniteThetaCoordinateEvaluation
#print axioms Iut.SourceFaithful.GateAFiniteThetaCoordinateEvaluation.evaluation_injective

#print axioms Iut.SourceFaithful.GateAFiniteThetaCoordinateEvaluation.coordinate_monomials_independent
