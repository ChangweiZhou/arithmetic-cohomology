import RequestProject.Parshin.PrymFixedModelRealization.BasepointSurface
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.Stability
import Mathlib.Tactic.ComputeDegree

/-!
# Actual affine charts of the fixed pencil over the parameter axis

These are coordinate rings over `K[s]` and `K[r]`, with variable parameters,
not the rings of a single fibre. On `Z = 1` the finite chart eliminates
`x = y² + sw`; the infinity chart eliminates `w = r(x-y²)`.
The defining polynomial is monic of degree eight in `y` on the first chart,
and monic of degree four in `x` on the second. Their power bases prove
flatness of the actual affine scheme morphisms without a flatness input.

This file does not construct the global projective family or identify its
relative dualizing sheaf.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ArithCoh.Parshin.PrymFixedModelRealization.AffinePencil

open Polynomial CategoryTheory AlgebraicGeometry

variable (K : Type) [Field K]

abbrev Parameter := Polynomial K
abbrev Coefficients := Polynomial (Parameter K)

/-- Here the outer variable is `y`; the coefficient variable is `w`. -/
def finiteEquation : Polynomial (Coefficients K) :=
  let a := C (C (X : Parameter K) * X)
  (X^2 + a)^4 + (X^2 + a)^3 * X + 2*(X^2 + a)*X +
    X^4 + X^3 + 3*X + 1 - C (X^2)

/-- Here the outer variable is `x`; the coefficient variable is `y`. -/
def infinityEquation : Polynomial (Coefficients K) :=
  X^4 + X^3*C X + 2*X*C X + C (X^4 + X^3 + 3*X + 1) -
    C ((C (X : Parameter K))^2) * (X - C (X^2))^2

theorem finiteEquation_expanded :
    finiteEquation K =
      let a : Coefficients K := C X * X
      X^8 + X^7 + C (4*a)*X^6 + C (3*a)*X^5 + C (6*a^2+1)*X^4 +
        C (3*a^2+3)*X^3 + C (4*a^3)*X^2 + C (a^3+2*a+3)*X +
        C (a^4+1-X^2) := by
  simp only [finiteEquation, map_add, map_mul, map_pow, map_sub, map_one, map_ofNat]
  ring

theorem finiteEquation_monic : (finiteEquation K).Monic := by
  rw [finiteEquation_expanded]
  dsimp only
  generalize (C (X : Parameter K) * X : Coefficients K) = a
  generalize (X : Coefficients K) = b
  monicity!

theorem finiteEquation_natDegree : (finiteEquation K).natDegree = 8 := by
  rw [finiteEquation_expanded]
  dsimp only
  generalize (C (X : Parameter K) * X : Coefficients K) = a
  generalize (X : Coefficients K) = b
  compute_degree!

theorem infinityEquation_monic : (infinityEquation K).Monic := by
  unfold infinityEquation
  monicity!

theorem infinityEquation_natDegree : (infinityEquation K).natDegree = 4 := by
  unfold infinityEquation
  compute_degree!

abbrev FiniteChart := AdjoinRoot (finiteEquation K)
abbrev InfinityChart := AdjoinRoot (infinityEquation K)

def finiteS : FiniteChart K := AdjoinRoot.of (finiteEquation K) (C X)
def finiteW : FiniteChart K := AdjoinRoot.of (finiteEquation K) X
def finiteY : FiniteChart K := AdjoinRoot.root (finiteEquation K)
def finiteX : FiniteChart K := finiteY K ^ 2 + finiteS K * finiteW K

def infinityR : InfinityChart K := AdjoinRoot.of (infinityEquation K) (C X)
def infinityY : InfinityChart K := AdjoinRoot.of (infinityEquation K) X
def infinityX : InfinityChart K := AdjoinRoot.root (infinityEquation K)
def infinityW : InfinityChart K := infinityR K * (infinityX K - infinityY K ^ 2)

theorem finiteEquation_eval {R : Type*} [CommRing R]
    (φ : Coefficients K →+* R) (y : R) :
    (finiteEquation K).eval₂ φ y =
      (y^2 + φ (C X) * φ X)^4 + (y^2 + φ (C X) * φ X)^3*y +
      2*(y^2 + φ (C X) * φ X)*y + y^4 + y^3 + 3*y + 1 - (φ X)^2 := by
  simp only [finiteEquation, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow,
    eval₂_X, eval₂_C, eval₂_ofNat, eval₂_one, map_mul, map_pow]

theorem infinityEquation_eval {R : Type*} [CommRing R]
    (φ : Coefficients K →+* R) (x : R) :
    (infinityEquation K).eval₂ φ x =
      x^4 + x^3*φ X + 2*x*φ X + (φ X)^4 + (φ X)^3 + 3*φ X + 1 -
      (φ (C X))^2 * (x-(φ X)^2)^2 := by
  simp only [infinityEquation, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow,
    eval₂_X, eval₂_C, eval₂_ofNat, eval₂_one, map_add, map_mul, map_pow,
    map_ofNat, map_one]
  ring

theorem finite_incidence :
    finiteX K - finiteY K ^ 2 = finiteS K * finiteW K := by
  unfold finiteX
  ring

theorem infinity_incidence :
    infinityW K = infinityR K * (infinityX K - infinityY K ^ 2) := rfl

theorem finite_surface_equation :
    finiteW K ^ 2 = finiteX K ^ 4 + finiteX K ^ 3 * finiteY K +
      2 * finiteX K * finiteY K + finiteY K ^ 4 + finiteY K ^ 3 +
      3 * finiteY K + 1 := by
  have h := AdjoinRoot.eval₂_root (finiteEquation K)
  rw [finiteEquation_eval] at h
  exact (sub_eq_zero.mp h).symm

theorem infinity_surface_equation :
    infinityW K ^ 2 = infinityX K ^ 4 + infinityX K ^ 3 * infinityY K +
      2 * infinityX K * infinityY K + infinityY K ^ 4 + infinityY K ^ 3 +
      3 * infinityY K + 1 := by
  have h := AdjoinRoot.eval₂_root (infinityEquation K)
  rw [infinityEquation_eval] at h
  dsimp [infinityW, infinityR, infinityX, infinityY]
  simpa only [mul_pow] using (sub_eq_zero.mp h).symm

/-- The actual finite coordinate ring has basis `1,y,…,y⁷` over `K[s,w]`. -/
def finitePowerBasis : PowerBasis (Coefficients K) (FiniteChart K) :=
  AdjoinRoot.powerBasis' (finiteEquation_monic K)

theorem finitePowerBasis_dim : (finitePowerBasis K).dim = 8 :=
  finiteEquation_natDegree K

/-- The actual infinity coordinate ring has basis `1,x,x²,x³` over `K[r,y]`. -/
def infinityPowerBasis : PowerBasis (Coefficients K) (InfinityChart K) :=
  AdjoinRoot.powerBasis' (infinityEquation_monic K)

theorem infinityPowerBasis_dim : (infinityPowerBasis K).dim = 4 :=
  infinityEquation_natDegree K

instance : Module.Free (Coefficients K) (FiniteChart K) :=
  (finiteEquation_monic K).free_adjoinRoot

instance : Module.Free (Coefficients K) (InfinityChart K) :=
  (infinityEquation_monic K).free_adjoinRoot

instance : Module.Flat (Parameter K) (FiniteChart K) :=
  Module.Flat.trans (Parameter K) (Coefficients K) (FiniteChart K)

instance : Module.Flat (Parameter K) (InfinityChart K) :=
  Module.Flat.trans (Parameter K) (Coefficients K) (InfinityChart K)

def finiteProjection : Spec (CommRingCat.of (FiniteChart K)) ⟶
    Spec (CommRingCat.of (Parameter K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Parameter K) (FiniteChart K)))

def infinityProjection : Spec (CommRingCat.of (InfinityChart K)) ⟶
    Spec (CommRingCat.of (Parameter K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Parameter K) (InfinityChart K)))

instance finiteProjection_flat : Flat (finiteProjection K) := by
  rw [finiteProjection, HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

instance infinityProjection_flat : Flat (infinityProjection K) := by
  rw [infinityProjection, HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

end ArithCoh.Parshin.PrymFixedModelRealization.AffinePencil
