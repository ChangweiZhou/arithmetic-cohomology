import RequestProject.DRR.Noether.TorsionPresentationCoordinate
import RequestProject.Mumford.NodeCotangentDefect

/-! The literal base-ring presentation of the original nodal cotangent cokernel.
The quotient map is built from the original dualizing frame and the quotient
by the image of `nodeCanonicalMap`. Its relation ideal is computed, not supplied.
The resulting tensor/dual presentation determinant has the same canonical
generic section 1 and the proved inverse-ideal coordinate lattice. This is a
local node attachment; global Mumford-section gluing is not asserted. -/

noncomputable section
set_option autoImplicit false
open NumberField IsDedekindDomain
open ArithCoh.Mumford
open scoped nonZeroDivisors

namespace ArithCoh.DRR.Noether

section BasePresentation
variable {R : Type*} [CommRing R] (π : R)
  (hπ : ∀ r : R, π * r = 0 → r = 0)

local instance nodePresentationSelfMulAction :
    MulAction (NodeRing R π) (NodeRing R π) := Monoid.toMulAction _
local instance nodePresentationSelfModule :
    Module (NodeRing R π) (NodeRing R π) := Semiring.toModule

/-- Original cotangent cokernel, with no replacement scalar quotient. -/
abbrev OriginalNodeCokernel :=
  NodeOmega R π ⧸ LinearMap.range (nodeCanonicalMap R π)

/-- Constants in the original dualizing frame, followed by the actual cokernel
projection. This map is not defined by postulating its kernel or inverse ideal. -/
def nodeCokernelBaseProjection : R →ₗ[R] OriginalNodeCokernel π :=
  ((LinearMap.range (nodeCanonicalMap R π)).mkQ.restrictScalars R).comp
    (((nodeOmegaEquiv hπ).symm.restrictScalars R).toLinearMap.comp
      (Algebra.ofId R (NodeRing R π)).toLinearMap)

/-- The actual node-residue comparison evaluates the literal projection on
constants as the original structural map. -/
theorem nodeCokernelBaseProjection_residue (r : R) :
    nodeDefectEquiv hπ (nodeCokernelBaseProjection π hπ r) =
      algebraMap R (NodeResidue R π) r := by
  change Submodule.Quotient.mk
    (nodeOmegaEquiv hπ ((nodeOmegaEquiv hπ).symm
      (algebraMap R (NodeRing R π) r))) = _
  rw [LinearEquiv.apply_symm_apply]
  change algebraMap (NodeRing R π) (NodeResidue R π)
    (algebraMap R (NodeRing R π) r) = _
  exact (IsScalarTower.algebraMap_apply R (NodeRing R π) (NodeResidue R π) r).symm

/-- The relations are the kernel of the actual geometric projection. -/
def nodeCokernelRelationIdeal : Ideal R :=
  LinearMap.ker (nodeCokernelBaseProjection π hπ)

/-- The original geometry forces the relation ideal to be the node parameter. -/
theorem nodeCokernelRelationIdeal_eq :
    nodeCokernelRelationIdeal π hπ = Ideal.span {π} := by
  ext r
  rw [← nodeResidue_ker (R := R) (π := π)]
  change nodeCokernelBaseProjection π hπ r = 0 ↔
    algebraMap R (NodeResidue R π) r = 0
  constructor
  · intro h
    rw [← nodeCokernelBaseProjection_residue π hπ r, h, map_zero]
  · intro h
    apply (nodeDefectEquiv hπ).injective
    rw [map_zero, nodeCokernelBaseProjection_residue, h]

/-- Every actual cotangent-cokernel class comes from a base-ring constant. -/
theorem nodeCokernelBaseProjection_surjective :
    Function.Surjective (nodeCokernelBaseProjection π hπ) := by
  intro z
  obtain ⟨r, hr⟩ := nodeResidue_algebraMap_surjective
    (R := R) (π := π) (nodeDefectEquiv hπ z)
  refine ⟨r, (nodeDefectEquiv hπ).injective ?_⟩
  rw [nodeCokernelBaseProjection_residue]
  exact hr

/-- Exactness uses the literal kernel inclusion and geometric projection. -/
theorem nodeCokernelBasePresentation_exact :
    Function.Exact (nodeCokernelRelationIdeal π hπ).subtype
      (nodeCokernelBaseProjection π hπ) :=
  (nodeCokernelBaseProjection π hπ).exact_subtype_ker_map

end BasePresentation

variable {K : Type} [Field K] [NumberField K]
  (π : 𝓞 K) (hπ : ∀ r : 𝓞 K, π * r = 0 → r = 0)

theorem nodeCokernelRelationIdeal_ne_bot :
    nodeCokernelRelationIdeal π hπ ≠ ⊥ := by
  rw [nodeCokernelRelationIdeal_eq, ne_eq, Ideal.span_singleton_eq_bot]
  intro hzero
  exact one_ne_zero (hπ 1 (by rw [hzero, zero_mul]))

/-- Tensor/dual determinant of the proved original kernel presentation. -/
abbrev nodeCokernelPresentationDetLine :=
  quotientPresentationDetLine (nodeCokernelRelationIdeal π hπ)
    (nodeCokernelRelationIdeal_ne_bot π hπ)

/-- The actual presentation's coordinate uses the original evaluation map. -/
def nodeCokernelPresentationCoordinate :
    nodeCokernelPresentationDetLine π hπ →ₗ[𝓞 K] K :=
  quotientPresentationCoordinate (nodeCokernelRelationIdeal π hπ)
    (nodeCokernelRelationIdeal_ne_bot π hπ)

/-- Its image is the inverse of the geometric node ideal, derived from the
literal kernel calculation rather than supplied as a comparison premise. -/
theorem nodeCokernelPresentationCoordinate_range :
    LinearMap.range (nodeCokernelPresentationCoordinate π hπ) =
      torsionQuotientDetLattice (K := K) (Ideal.span {π}) := by
  rw [nodeCokernelPresentationCoordinate, quotientPresentationCoordinate_range,
    nodeCokernelRelationIdeal_eq]

/-- The same canonical generic section 1 records the original node parameter's
finite-place multiplicity on the actual presentation determinant lattice. -/
theorem nodeCokernelPresentationCoordinate_sectionOrd
    (v : HeightOneSpectrum (𝓞 K)) :
    sectionOrd K v (LinearMap.range (nodeCokernelPresentationCoordinate π hπ))
      (1 : K) =
      FractionalIdeal.count K v
        ((Ideal.span {π} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [nodeCokernelPresentationCoordinate, quotientPresentationCoordinate_sectionOrd,
    nodeCokernelRelationIdeal_eq]

end ArithCoh.DRR.Noether
