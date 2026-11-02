module

public import RequestProject.Round4E.ProjectiveSpaceCover
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.KrullDimension

/-!
# Round 4E: geometric projective-curve inputs

Projectivity is witnessed by an actual closed immersion into actual projective
space over the base. No cohomology finiteness, resolution, model, or duality is
included in the input. Properness is derived from the projective embedding.

This file supplies input geometry only; it does not prove the C7 conclusion.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

/-- Constants in the degree-zero ring of the standard grading. -/
def constants : R →+* grading R N 0 where
  toFun r := ⟨MvPolynomial.C r,
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ r)⟩
  map_one' := Subtype.ext (map_one MvPolynomial.C)
  map_mul' r s := Subtype.ext (map_mul MvPolynomial.C r s)
  map_zero' := Subtype.ext (map_zero MvPolynomial.C)
  map_add' r s := Subtype.ext (map_add MvPolynomial.C r s)

/-- Degree zero really is the base ring; no formal base identification is assumed. -/
theorem constants_bijective : Function.Bijective (constants R N) := by
  constructor
  · intro r s h
    exact MvPolynomial.C_injective (Fin (N + 1)) R (congrArg Subtype.val h)
  · intro p
    refine ⟨MvPolynomial.coeff 0 (p : MvPolynomial (Fin (N + 1)) R), ?_⟩
    apply Subtype.ext
    have hp : (p : MvPolynomial (Fin (N + 1)) R) =
        MvPolynomial.C (MvPolynomial.coeff 0 (p : MvPolynomial (Fin (N + 1)) R)) := by
      rw [← MvPolynomial.totalDegree_eq_zero_iff_eq_C,
        MvPolynomial.totalDegree_zero_iff_isHomogeneous]
      exact p.2
    exact hp.symm

/-- Polynomial projective space is finite-type over its actual degree-zero ring. -/
theorem grading_finiteType :
    Algebra.FiniteType (grading R N 0) (MvPolynomial (Fin (N + 1)) R) := by
  classical
  refine ⟨⟨Finset.univ.image (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R), ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact coordinates_adjoin_top R N

/-- The actual morphism `Pᴺ_R → Spec R`. -/
def structureMap : space R N ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (grading R N) ≫ Spec.map (CommRingCat.ofHom (constants R N))

/-- Properness follows from Mathlib's projective-spectrum theorem. -/
theorem structureMap_isProper : IsProper (structureMap R N) := by
  letI : Algebra.FiniteType (grading R N 0) (MvPolynomial (Fin (N + 1)) R) :=
    grading_finiteType R N
  haveI : IsIso (CommRingCat.ofHom (constants R N)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (constants_bijective R N)
  unfold structureMap
  infer_instance

end ArithCoh.Projective

namespace ArithCoh.Curves

open NumberField

/-- A projective flat relative curve with genuinely geometric projectivity data.
There are deliberately no cohomology, finite-model, or resolution fields. -/
structure ProjectiveFlatRelativeCurve (K : Type) [Field K] [NumberField K] where
  X : Scheme
  f : X ⟶ Spec (CommRingCat.of (𝓞 K))
  dimension : ℕ
  embedding : X ⟶ ArithCoh.Projective.space (𝓞 K) dimension
  closed : IsClosedImmersion embedding
  overBase : embedding ≫ ArithCoh.Projective.structureMap (𝓞 K) dimension = f
  flat : Flat f
  relDimOne : ∀ s, topologicalKrullDim (f.fiber s) = 1

namespace ProjectiveFlatRelativeCurve

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- A closed projective embedding proves properness; it is not an extra input. -/
theorem proper : IsProper C.f := by
  haveI := C.closed
  haveI := ArithCoh.Projective.structureMap_isProper (𝓞 K) C.dimension
  rw [← C.overBase]
  infer_instance

end ProjectiveFlatRelativeCurve

end ArithCoh.Curves
