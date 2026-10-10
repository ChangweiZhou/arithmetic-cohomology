module

public import RequestProject.TwistGeneration.AffineKernels
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.GroupWithZero.Regular
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Actual two-equation Cartier restriction on an affine chart

For actual equations `f,g` in an affine ring, this constructs the actual quotient
algebras `A/(f)` and `A/(f,g)`. Multiplication by `g` on `A/(f)` and the quotient
projection form the actual second restriction row. Its short exactness is proved
from regularity of `g mod f`, rather than supplied as a row assumption. The
existing exact tilde construction transports both rows to actual sheaves on
`Spec A`.

Regularity of the equations and finite support of their intersection on a given
surface are geometric inputs still to be produced from that surface. No finite
support, surface dimension theorem, or determinant comparison is asserted here.
-/

@[expose] public section
noncomputable section

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace ArithCoh.Mumford.SurfaceCartierIntersection

variable (A : Type u) [CommRing A]

abbrev firstIdeal (f : A) : Ideal A := Ideal.span {f}
abbrev intersectionIdeal (f g : A) : Ideal A := Ideal.span {f, g}
abbrev FirstRing (f : A) := A ⧸ firstIdeal A f
abbrev IntersectionRing (f g : A) := A ⧸ intersectionIdeal A f g

theorem firstIdeal_le_intersectionIdeal (f g : A) :
    firstIdeal A f ≤ intersectionIdeal A f g := by
  apply Ideal.span_mono
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  exact Set.mem_insert f {g}

/-- Actual multiplication by the first equation. -/
def firstMultiplication (f : A) : A →ₗ[A] A := f • LinearMap.id

/-- The actual first quotient projection. -/
def firstProjection (f : A) : A →ₗ[A] FirstRing A f :=
  (Ideal.Quotient.mkₐ A (firstIdeal A f)).toLinearMap

/-- Actual multiplication by the second equation on the actual first quotient. -/
def secondMultiplication (f g : A) : FirstRing A f →ₗ[A] FirstRing A f :=
  g • LinearMap.id

/-- The actual quotient by both equations, as a projection from the first quotient. -/
def intersectionProjection (f g : A) : FirstRing A f →ₗ[A] IntersectionRing A f g :=
  (Ideal.Quotient.factorₐ A (firstIdeal_le_intersectionIdeal A f g)).toLinearMap

theorem firstProjection_comp (f : A) :
    (firstProjection A f).comp (firstMultiplication A f) = 0 := by
  apply LinearMap.ext
  intro x
  change Ideal.Quotient.mk (firstIdeal A f) (f * x) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mul_mem_right x _ (Ideal.subset_span (Set.mem_singleton f))

theorem intersectionProjection_comp (f g : A) :
    (intersectionProjection A f g).comp (secondMultiplication A f g) = 0 := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk (intersectionIdeal A f g) (g * x) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mul_mem_right x _ (Ideal.subset_span (Set.mem_insert_of_mem f (Set.mem_singleton g)))

/-- The first row uses the actual quotient algebra, rather than an abstract supplied target. -/
def firstModuleRow (f : A) : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.moduleCatMk (firstMultiplication A f) (firstProjection A f)
    (firstProjection_comp A f)

/-- The second row is multiplication on `A/(f)` followed by the actual quotient `A/(f,g)`. -/
def secondModuleRow (f g : A) : ShortComplex (ModuleCat.{u} A) :=
  ShortComplex.moduleCatMk (secondMultiplication A f g) (intersectionProjection A f g)
    (intersectionProjection_comp A f g)

theorem firstModuleRow_exact (f : A) : (firstModuleRow A f).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  refine ⟨a, ?_⟩
  change f * a = x
  simpa only [mul_comm] using ha

theorem secondModuleRow_exact (f g : A) : (secondModuleRow A f g).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hx : x ∈ intersectionIdeal A f g := Ideal.Quotient.eq_zero_iff_mem.mp hq
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hx
  refine ⟨Ideal.Quotient.mk (firstIdeal A f) b, ?_⟩
  change Ideal.Quotient.mk (firstIdeal A f) (g * b) = Ideal.Quotient.mk (firstIdeal A f) x
  rw [← hab, map_add, map_mul, map_mul]
  have hf : Ideal.Quotient.mk (firstIdeal A f) f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton f))
  simp only [map_mul, hf, mul_comm, zero_mul, zero_add]

/-- Regularity of the first actual equation proves the first row short exact. -/
theorem firstModuleRow_shortExact (f : A) (hf : IsRegular f) :
    (firstModuleRow A f).ShortExact := by
  refine { exact := firstModuleRow_exact A f
           mono_f := ?_
           epi_g := ?_ }
  · change Mono (ModuleCat.ofHom (firstMultiplication A f))
    apply (ModuleCat.mono_iff_injective _).mpr
    exact hf.left
  · change Epi (ModuleCat.ofHom (firstProjection A f))
    apply (ModuleCat.epi_iff_surjective _).mpr
    exact Ideal.Quotient.mk_surjective

/-- Regularity of the actual second coefficient in `A/(f)` proves the second row short exact. -/
theorem secondModuleRow_shortExact (f g : A)
    (hg : IsRegular (Ideal.Quotient.mk (firstIdeal A f) g)) :
    (secondModuleRow A f g).ShortExact := by
  refine { exact := secondModuleRow_exact A f g
           mono_f := ?_
           epi_g := ?_ }
  · change Mono (ModuleCat.ofHom (secondMultiplication A f g))
    apply (ModuleCat.mono_iff_injective _).mpr
    change Function.Injective (fun q : FirstRing A f =>
      Ideal.Quotient.mk (firstIdeal A f) g * q)
    exact hg.left
  · change Epi (ModuleCat.ofHom (intersectionProjection A f g))
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨Ideal.Quotient.mk (firstIdeal A f) x, rfl⟩

local instance : (tilde.functor (CommRingCat.of A)).PreservesZeroMorphisms where
  map_zero _ _ := tilde.map_zero

local instance : (tilde.functor (CommRingCat.of A)).IsLeftAdjoint :=
  (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint

/-- The actual first Cartier restriction sheaf row on `Spec A`. -/
def firstSheafRow (f : A) : ShortComplex ((Spec (.of A)).Modules) :=
  (firstModuleRow A f).map (tilde.functor (.of A))

/-- The actual second Cartier restriction sheaf row on `Spec A`. -/
def secondSheafRow (f g : A) : ShortComplex ((Spec (.of A)).Modules) :=
  (secondModuleRow A f g).map (tilde.functor (.of A))

theorem firstSheafRow_shortExact (f : A) (hf : IsRegular f) :
    (firstSheafRow A f).ShortExact := by
  letI := ArithCoh.TwistGeneration.tilde_preservesFiniteLimits (R := .of A)
  exact (firstModuleRow_shortExact A f hf).map_of_exact (tilde.functor (.of A))

theorem secondSheafRow_shortExact (f g : A)
    (hg : IsRegular (Ideal.Quotient.mk (firstIdeal A f) g)) :
    (secondSheafRow A f g).ShortExact := by
  letI := ArithCoh.TwistGeneration.tilde_preservesFiniteLimits (R := .of A)
  exact (secondModuleRow_shortExact A f g hg).map_of_exact (tilde.functor (.of A))

/-- The actual affine scheme cut out by both equations. -/
def intersectionScheme (f g : A) : Scheme := Spec (.of (IntersectionRing A f g))

/-- Its actual closed-subscheme morphism comes from the actual two-equation quotient map. -/
def intersectionToAmbient (f g : A) : intersectionScheme A f g ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (intersectionIdeal A f g)))

instance intersectionToAmbient_isClosedImmersion (f g : A) :
    IsClosedImmersion (intersectionToAmbient A f g) := by
  exact IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Ideal.Quotient.mk (intersectionIdeal A f g)))
    Ideal.Quotient.mk_surjective

end ArithCoh.Mumford.SurfaceCartierIntersection
