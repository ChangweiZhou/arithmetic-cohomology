module

public import RequestProject.Mumford.PlaneDiagonalClosedImmersion
public import RequestProject.Mumford.PrincipalConormalFrame

/-!
# The actual principal conormal of the localized plane diagonal

The actual closed-immersion kernel has a frame derived from its actual regular
coordinate difference. The quotient ring is identified with the derivative
chart by the proved surjective diagonal restriction. No conormal frame or
quotient identification is supplied as an input.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.Mumford.PlaneDiagonalScheme

open PlaneSmoothResidue PlaneDiagonalCoordinates PlaneDiagonalDerivativeChart
open PlaneDiagonalClosedImmersion

variable (R : Type*) [CommRing R] (F : Ambient R)

local instance : CommSemiring (ProductRing R F) :=
  (inferInstance : CommRing (ProductRing R F)).toCommSemiring
local instance : Module (ProductRing R F) (ProductRing R F) := Semiring.toModule
local instance : DistribMulAction (ProductRing R F) (ProductRing R F) :=
  { Monoid.toMulAction (ProductRing R F) with
    smul_zero := fun a => mul_zero a
    smul_add := fun a b c => mul_add a b c }
local instance : MulAction (ProductRing R F) (ProductRing R F) := Monoid.toMulAction _

local instance : Module (ProductNeighborhood R F) (ProductNeighborhood R F) := Semiring.toModule
local instance : DistribMulAction (ProductNeighborhood R F) (ProductNeighborhood R F) :=
  (Semiring.toModule : Module (ProductNeighborhood R F) (ProductNeighborhood R F)).toDistribMulAction
local instance : MulAction (ProductNeighborhood R F) (ProductNeighborhood R F) := Monoid.toMulAction _

abbrev DiagonalIdeal := RingHom.ker (localizedDiagonal R F)
abbrev DiagonalQuotient := ProductNeighborhood R F ⧸ DiagonalIdeal R F
abbrev DiagonalConormal := (DiagonalIdeal R F).Cotangent

local instance : Module (DiagonalQuotient R F) (DiagonalQuotient R F) := Semiring.toModule
local instance : DistribMulAction (DiagonalQuotient R F) (DiagonalQuotient R F) :=
  (Semiring.toModule : Module (DiagonalQuotient R F) (DiagonalQuotient R F)).toDistribMulAction
local instance : MulAction (DiagonalQuotient R F) (DiagonalQuotient R F) := Monoid.toMulAction _
local instance : Monoid (DiagonalQuotient R F) :=
  (Ideal.Quotient.commRing (DiagonalIdeal R F)).toMonoid

def coordinateDifferenceElement : DiagonalIdeal R F :=
  ⟨localEquation R F, by
    change localEquation R F ∈ RingHom.ker (localizedDiagonal R F)
    rw [localizedDiagonal_kernel]
    exact Ideal.subset_span (Set.mem_singleton _)⟩

def coordinateDifferenceClass : DiagonalConormal R F :=
  (DiagonalIdeal R F).toCotangent (coordinateDifferenceElement R F)

/-- The actual quotient is the actual derivative chart, by surjectivity. -/
def quotientDerivativeChart : DiagonalQuotient R F ≃+* DerivativeChart R F :=
  (localizedDiagonal R F).quotientKerEquivOfSurjective (localizedDiagonal_surjective R F)

@[simp] theorem quotientDerivativeChart_mk (a : ProductNeighborhood R F) :
    quotientDerivativeChart R F (Ideal.Quotient.mk (DiagonalIdeal R F) a) =
      localizedDiagonal R F a := rfl

def conormalGenerator :
    DiagonalQuotient R F →ₗ[DiagonalQuotient R F] DiagonalConormal R F :=
  (LinearMap.id : DiagonalQuotient R F →ₗ[DiagonalQuotient R F] DiagonalQuotient R F).smulRight
    (coordinateDifferenceClass R F)

theorem conormalGenerator_mk (a : ProductNeighborhood R F) :
    conormalGenerator R F (Ideal.Quotient.mk (DiagonalIdeal R F) a) =
      (DiagonalIdeal R F).toCotangent (a • coordinateDifferenceElement R F) := by
  change a • (DiagonalIdeal R F).toCotangent (coordinateDifferenceElement R F) = _
  exact ((DiagonalIdeal R F).toCotangent.map_smul a (coordinateDifferenceElement R F)).symm

theorem conormalGenerator_surjective : Function.Surjective (conormalGenerator R F) := by
  intro c
  obtain ⟨x, rfl⟩ := (DiagonalIdeal R F).toCotangent_surjective c
  have hx : (x : ProductNeighborhood R F) ∈ Ideal.span {localEquation R F} := by
    rw [← localizedDiagonal_kernel]
    exact x.2
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hx
  refine ⟨Ideal.Quotient.mk _ a, ?_⟩
  rw [conormalGenerator_mk]
  congr 1
  exact Subtype.ext ha

theorem conormalGenerator_zero (q : DiagonalQuotient R F)
    (hq : conormalGenerator R F q = 0) : q = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [conormalGenerator_mk, Ideal.toCotangent_eq_zero] at hq
  change a * localEquation R F ∈ DiagonalIdeal R F ^ 2 at hq
  change a * localEquation R F ∈ RingHom.ker (localizedDiagonal R F) ^ 2 at hq
  rw [localizedDiagonal_kernel, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hq
  obtain ⟨b, hb⟩ := hq
  have hmul : (b * localEquation R F - a) * localEquation R F = 0 := by
    rw [sub_mul, sub_eq_zero]
    simpa only [pow_two, mul_assoc] using hb
  have hcancel := (mem_nonZeroDivisors_iff.mp (localEquation_regular R F)).2 _ hmul
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change a ∈ RingHom.ker (localizedDiagonal R F)
  rw [localizedDiagonal_kernel]
  exact Ideal.mem_span_singleton'.mpr ⟨b, sub_eq_zero.mp hcancel⟩

theorem conormalGenerator_injective : Function.Injective (conormalGenerator R F) := by
  intro q q' h
  apply sub_eq_zero.mp
  apply conormalGenerator_zero R F
  rw [map_sub, h, sub_self]

/-- The actual regular kernel gives the actual conormal frame. -/
def diagonalConormalFrame :
    DiagonalQuotient R F ≃ₗ[DiagonalQuotient R F] DiagonalConormal R F :=
  LinearEquiv.ofBijective (conormalGenerator R F)
    ⟨conormalGenerator_injective R F, conormalGenerator_surjective R F⟩

@[simp] theorem diagonalConormalFrame_one :
    diagonalConormalFrame R F 1 = coordinateDifferenceClass R F := by
  change (1 : DiagonalQuotient R F) • coordinateDifferenceClass R F = _
  exact one_smul (DiagonalQuotient R F) (coordinateDifferenceClass R F)

end ArithCoh.Mumford.PlaneDiagonalScheme
