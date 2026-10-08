import RequestProject.Parshin.PrymFixedModelRealization.AffinePencil

/-! The constructed variable-parameter affine charts map to the very same
double-plane surface used in the basepoint and Rees calculation. -/

noncomputable section
set_option autoImplicit false

namespace ArithCoh.Parshin.PrymFixedModelRealization.AffinePencil

open Polynomial CategoryTheory AlgebraicGeometry
variable (K : Type) [Field K]

theorem translatedQuartic_eval₂ {R : Type*} [CommRing R]
    (φ : Polynomial K →+* R) (Q : R) :
    (Basepoints.translatedQuartic (K := K)).eval₂ φ Q =
      (Q+(φ X)^2)^4 + (Q+(φ X)^2)^3*φ X + 2*(Q+(φ X)^2)*φ X +
        (φ X)^4 + (φ X)^3 + 3*φ X + 1 := by
  simp only [Basepoints.translatedQuartic, eval₂_add, eval₂_mul, eval₂_pow,
    eval₂_X, eval₂_C, eval₂_ofNat, eval₂_one, map_add, map_mul, map_pow, map_one, map_ofNat]
  ring

def finitePlaneMap : Basepoints.Plane (K := K) →+* FiniteChart K :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap K (FiniteChart K)) (finiteY K))
    (finiteS K * finiteW K)

def infinityPlaneMap : Basepoints.Plane (K := K) →+* InfinityChart K :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap K (InfinityChart K)) (infinityY K))
    (infinityX K - infinityY K ^ 2)

theorem finitePlaneMap_quartic :
    finitePlaneMap K Basepoints.translatedQuartic = finiteW K ^ 2 := by
  change (Basepoints.translatedQuartic (K := K)).eval₂ _ _ = _
  rw [translatedQuartic_eval₂]
  simp only [coe_eval₂RingHom, eval₂_X]
  rw [finite_surface_equation]
  unfold finiteX
  ring

theorem infinityPlaneMap_quartic :
    infinityPlaneMap K Basepoints.translatedQuartic = infinityW K ^ 2 := by
  change (Basepoints.translatedQuartic (K := K)).eval₂ _ _ = _
  rw [translatedQuartic_eval₂]
  simp only [coe_eval₂RingHom, eval₂_X]
  rw [infinity_surface_equation]
  ring

theorem finitePlaneMap_equation :
    (Basepoints.surfaceEquation (K := K)).eval₂ (finitePlaneMap K) (finiteW K) = 0 := by
  simp only [Basepoints.surfaceEquation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  rw [finitePlaneMap_quartic, sub_self]

theorem infinityPlaneMap_equation :
    (Basepoints.surfaceEquation (K := K)).eval₂ (infinityPlaneMap K) (infinityW K) = 0 := by
  simp only [Basepoints.surfaceEquation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
  rw [infinityPlaneMap_quartic, sub_self]

/-- The map to the original surface, constructed from its actual equation. -/
def finiteSurfaceMap : Basepoints.Surface (K := K) →+* FiniteChart K :=
  AdjoinRoot.lift (finitePlaneMap K) (finiteW K) (finitePlaneMap_equation K)

def infinitySurfaceMap : Basepoints.Surface (K := K) →+* InfinityChart K :=
  AdjoinRoot.lift (infinityPlaneMap K) (infinityW K) (infinityPlaneMap_equation K)

@[simp] theorem finiteSurfaceMap_q :
    finiteSurfaceMap K Basepoints.q = finiteS K * finiteW K := by
  simp [finiteSurfaceMap, Basepoints.q, finitePlaneMap]

@[simp] theorem finiteSurfaceMap_y :
    finiteSurfaceMap K Basepoints.y = finiteY K := by
  simp [finiteSurfaceMap, Basepoints.y, finitePlaneMap]

@[simp] theorem finiteSurfaceMap_w :
    finiteSurfaceMap K Basepoints.w = finiteW K := by
  simp [finiteSurfaceMap, Basepoints.w]

@[simp] theorem finiteSurfaceMap_x :
    finiteSurfaceMap K Basepoints.x = finiteX K := by
  simp only [Basepoints.x, map_add, map_pow, finiteSurfaceMap_q, finiteSurfaceMap_y]
  unfold finiteX
  ring

@[simp] theorem infinitySurfaceMap_q :
    infinitySurfaceMap K Basepoints.q = infinityX K - infinityY K ^ 2 := by
  simp [infinitySurfaceMap, Basepoints.q, infinityPlaneMap]

@[simp] theorem infinitySurfaceMap_y :
    infinitySurfaceMap K Basepoints.y = infinityY K := by
  simp [infinitySurfaceMap, Basepoints.y, infinityPlaneMap]

@[simp] theorem infinitySurfaceMap_w :
    infinitySurfaceMap K Basepoints.w = infinityW K := by
  simp [infinitySurfaceMap, Basepoints.w]

@[simp] theorem infinitySurfaceMap_x :
    infinitySurfaceMap K Basepoints.x = infinityX K := by
  simp only [Basepoints.x, map_add, map_pow, infinitySurfaceMap_q, infinitySurfaceMap_y]
  ring

/-- The finite chart solves `Q=sw` on the actual surface. -/
theorem finiteSurfaceMap_incidence :
    finiteSurfaceMap K Basepoints.q = finiteS K * finiteSurfaceMap K Basepoints.w := by simp

/-- The infinity chart solves `w=rQ` on that same surface. -/
theorem infinitySurfaceMap_incidence :
    infinitySurfaceMap K Basepoints.w = infinityR K * infinitySurfaceMap K Basepoints.q := by
  simp only [infinitySurfaceMap_w, infinitySurfaceMap_q, infinityW]

def finiteToSurface : Spec (CommRingCat.of (FiniteChart K)) ⟶
    Spec (CommRingCat.of (Basepoints.Surface (K := K))) :=
  Spec.map (CommRingCat.ofHom (finiteSurfaceMap K))

def infinityToSurface : Spec (CommRingCat.of (InfinityChart K)) ⟶
    Spec (CommRingCat.of (Basepoints.Surface (K := K))) :=
  Spec.map (CommRingCat.ofHom (infinitySurfaceMap K))

end ArithCoh.Parshin.PrymFixedModelRealization.AffinePencil
