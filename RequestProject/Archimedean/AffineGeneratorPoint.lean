module

public import RequestProject.Archimedean.AffineComplexPoint
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Closed coordinates from the specified algebra generators

For the specified family `v`, the hypothesis that its algebraic adjoin is the
whole coordinate algebra makes polynomial evaluation surjective. Actual
complex algebra points are then homeomorphic to the common zero locus of the
entire kernel of that polynomial evaluation. The coordinate map is a closed
embedding into the product of copies of `ℂ` indexed by this same family.

The coordinatewise unit-bound set is compact by the compactness of the product
of closed complex unit disks. Neither the family nor its kernel needs a finite
generation hypothesis. In particular, this does not replace the specified
generators by the generators of another finite presentation.

These are topological-algebraic statements. They assert no manifold structure,
properness of a whole complex fibre, or construction of forms or currents.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace ArithCoh.Archimedean

variable {S ι : Type*} [CommRing S] [Algebra ℂ S]

/-- The coordinates are evaluations of exactly the supplied family. -/
def coordinateEvaluation (v : ι → S) (x : AffineComplexPoint S) : ι → ℂ :=
  fun i => x (v i)

@[simp]
theorem coordinateEvaluation_apply (v : ι → S) (x : AffineComplexPoint S) (i : ι) :
    coordinateEvaluation v x i = x (v i) := rfl

/-- Algebraic generation gives surjectivity for the specified polynomial map. -/
theorem generator_aeval_surjective (v : ι → S)
    (hv : Algebra.adjoin ℂ (Set.range v) = ⊤) :
    Function.Surjective (aeval v : MvPolynomial ι ℂ →ₐ[ℂ] S) := by
  apply (AlgHom.range_eq_top (aeval v)).mp
  rw [← Algebra.adjoin_range_eq_range_aeval]
  exact hv

/-- All equations in the actual kernel, without choosing defining relations. -/
def generatorKernelZeroSet (v : ι → S) : Set (ι → ℂ) :=
  {z | ∀ p ∈ RingHom.ker (aeval v : MvPolynomial ι ℂ →ₐ[ℂ] S).toRingHom,
    eval z p = 0}

/-- The exact kernel zero locus, with its product-subspace topology. -/
abbrev GeneratorKernelZeroLocus (v : ι → S) :=
  {z : ι → ℂ // z ∈ generatorKernelZeroSet v}

/-- Polynomial evaluation in point coordinates evaluates the corresponding
regular function. -/
theorem eval_coordinateEvaluation (v : ι → S) (x : AffineComplexPoint S)
    (p : MvPolynomial ι ℂ) :
    eval (coordinateEvaluation v x) p = x (aeval v p) := by
  exact (MvPolynomial.comp_aeval_apply v x.toAlgHom p).symm

/-- Every actual algebra point satisfies every equation in the actual kernel. -/
theorem coordinateEvaluation_mem_kernelZeroSet (v : ι → S)
    (x : AffineComplexPoint S) :
    coordinateEvaluation v x ∈ generatorKernelZeroSet v := by
  intro p hp
  rw [eval_coordinateEvaluation]
  have hp' : aeval v p = 0 := hp
  rw [hp']
  exact map_zero x.toAlgHom

/-- The specified coordinate map with codomain restricted to its equations. -/
def generatorToZeroLocus (v : ι → S)
    (x : AffineComplexPoint S) : GeneratorKernelZeroLocus v :=
  ⟨coordinateEvaluation v x, coordinateEvaluation_mem_kernelZeroSet v x⟩

@[simp]
theorem generatorToZeroLocus_apply (v : ι → S)
    (x : AffineComplexPoint S) (i : ι) :
    (generatorToZeroLocus v x).val i = x (v i) := rfl

/-- The zero-locus equations are exactly the kernel inclusion needed to descend
evaluation through the specified surjective polynomial map. -/
theorem generatorKernelZeroLocus_ker (v : ι → S) (z : GeneratorKernelZeroLocus v) :
    RingHom.ker (aeval v : MvPolynomial ι ℂ →ₐ[ℂ] S).toRingHom ≤
      RingHom.ker (aeval z.val : MvPolynomial ι ℂ →ₐ[ℂ] ℂ).toRingHom := by
  intro p hp
  change eval z.val p = 0
  exact z.property p hp

/-- Descend while the algebra maps are abstract. A pointwise vanishing hypothesis
keeps specialization from elaborating the quotient construction through the
concrete multivariate-polynomial maps. -/
def descendAlgebraMap {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (g : A →ₐ[ℂ] ℂ)
    (hf : Function.Surjective f) (hfg : ∀ p, f p = 0 → g p = 0) : B →ₐ[ℂ] ℂ :=
  AlgHom.liftOfSurjective f hf g (fun p hp => hfg p hp)

/-- Abstract algebra descent agrees with the original map on every polynomial
preimage; the statement holds for arbitrary source algebras. -/
theorem descendAlgebraMap_apply {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (g : A →ₐ[ℂ] ℂ)
    (hf : Function.Surjective f) (hfg : ∀ p, f p = 0 → g p = 0) (p : A) :
    descendAlgebraMap f g hf hfg (f p) = g p := by
  exact AlgHom.liftOfSurjective_apply f hf g (fun q hq => hfg q hq) p

/-- An actual complex algebra point, constructed by descent from a point of the
entire kernel zero locus. -/
def generatorFromZeroLocus (v : ι → S)
    (hv : Algebra.adjoin ℂ (Set.range v) = ⊤)
    (z : GeneratorKernelZeroLocus v) : AffineComplexPoint S where
  toAlgHom := descendAlgebraMap
    (aeval v : MvPolynomial ι ℂ →ₐ[ℂ] S)
    (aeval z.val : MvPolynomial ι ℂ →ₐ[ℂ] ℂ)
    (generator_aeval_surjective v hv) (fun p hp => z.property p hp)

/-- The descended algebra point evaluates every polynomial representative as
prescribed by the kernel zero-locus point. -/
theorem generatorFromZeroLocus_aeval (v : ι → S)
    (hv : Algebra.adjoin ℂ (Set.range v) = ⊤)
    (z : GeneratorKernelZeroLocus v) (p : MvPolynomial ι ℂ) :
    generatorFromZeroLocus v hv z (aeval v p) = eval z.val p := by
  exact descendAlgebraMap_apply
    (aeval v : MvPolynomial ι ℂ →ₐ[ℂ] S)
    (aeval z.val : MvPolynomial ι ℂ →ₐ[ℂ] ℂ)
    (generator_aeval_surjective v hv) (fun q hq => z.property q hq) p

/-- Descent recovers the original algebra point. -/
theorem generatorFromZeroLocus_toZeroLocus (v : ι → S)
    (hv : Algebra.adjoin ℂ (Set.range v) = ⊤) (x : AffineComplexPoint S) :
    generatorFromZeroLocus v hv (generatorToZeroLocus v x) = x := by
  apply AffineComplexPoint.ext
  intro s
  obtain ⟨p, rfl⟩ := generator_aeval_surjective v hv s
  rw [generatorFromZeroLocus_aeval]
  exact eval_coordinateEvaluation v x p

/-- Descent preserves precisely the specified generator coordinates. -/
theorem generatorToZeroLocus_fromZeroLocus (v : ι → S)
    (hv : Algebra.adjoin ℂ (Set.range v) = ⊤) (z : GeneratorKernelZeroLocus v) :
    generatorToZeroLocus v (generatorFromZeroLocus v hv z) = z := by
  apply Subtype.ext
  funext i
  change generatorFromZeroLocus v hv z (v i) = z.val i
  simpa only [aeval_X, eval_X] using generatorFromZeroLocus_aeval v hv z (X i)

/-- Coordinates are continuous for the intrinsic evaluation topology. -/
theorem continuous_coordinateEvaluation (v : ι → S) :
    Continuous (coordinateEvaluation v) :=
  continuous_pi fun i => AffineComplexPoint.continuous_eval (v i)

/-- Continuity of the coordinate map into its exact kernel zero locus. -/
theorem continuous_generatorToZeroLocus (v : ι → S) :
    Continuous (generatorToZeroLocus v) :=
  (continuous_coordinateEvaluation v).subtype_mk
    (coordinateEvaluation_mem_kernelZeroSet v)

/-- Each regular function has a polynomial representative by surjectivity.
This proves inverse continuity without choosing a global polynomial section. -/
theorem continuous_generatorFromZeroLocus (v : ι → S)
    (hv : Algebra.adjoin ℂ (Set.range v) = ⊤) :
    Continuous (generatorFromZeroLocus v hv) := by
  apply (AffineComplexPoint.continuous_iff _).mpr
  intro s
  obtain ⟨p, rfl⟩ := generator_aeval_surjective v hv s
  have h : Continuous (fun z : GeneratorKernelZeroLocus v => eval z.val p) :=
    (MvPolynomial.continuous_eval p).comp continuous_subtype_val
  simpa only [generatorFromZeroLocus_aeval] using h

/-- The actual affine point space is homeomorphic to the entire kernel zero
locus in the specified generator coordinates. -/
def generatorPointHomeomorph (v : ι → S)
    (hv : Algebra.adjoin ℂ (Set.range v) = ⊤) :
    AffineComplexPoint S ≃ₜ GeneratorKernelZeroLocus v where
  toFun := generatorToZeroLocus v
  invFun := generatorFromZeroLocus v hv
  left_inv := generatorFromZeroLocus_toZeroLocus v hv
  right_inv := generatorToZeroLocus_fromZeroLocus v hv
  continuous_toFun := continuous_generatorToZeroLocus v
  continuous_invFun := continuous_generatorFromZeroLocus v hv

@[simp]
theorem generatorPointHomeomorph_apply (v : ι → S)
    (hv : Algebra.adjoin ℂ (Set.range v) = ⊤) (x : AffineComplexPoint S) (i : ι) :
    (generatorPointHomeomorph v hv x).val i = x (v i) := rfl

/-- The common zero locus of the whole kernel is closed, even if the kernel
has not been given any finite generating family. -/
theorem generatorKernelZeroSet_isClosed (v : ι → S) :
    IsClosed (generatorKernelZeroSet v) := by
  have hset : generatorKernelZeroSet v =
      ⋂ p ∈ RingHom.ker (aeval v : MvPolynomial ι ℂ →ₐ[ℂ] S).toRingHom,
        {z : ι → ℂ | eval z p = 0} := by
    ext z
    simp [generatorKernelZeroSet]
  rw [hset]
  exact isClosed_biInter fun p _ =>
    isClosed_eq (MvPolynomial.continuous_eval p) continuous_const

/-- Evaluation on the specified algebra-generating family is a closed
embedding into its standard complex product coordinate space. -/
theorem coordinateEvaluation_isClosedEmbedding (v : ι → S)
    (hv : Algebra.adjoin ℂ (Set.range v) = ⊤) :
    Topology.IsClosedEmbedding (coordinateEvaluation v) := by
  exact (generatorKernelZeroSet_isClosed v).isClosedEmbedding_subtypeVal.comp
    (generatorPointHomeomorph v hv).isClosedEmbedding

/-- The product of closed complex unit disks is compact for any index type. -/
theorem unitCoordinatePolydisk_isCompact (ι : Type*) :
    IsCompact {z : ι → ℂ | ∀ i, ‖z i‖ ≤ 1} := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (isCompact_pi_infinite fun _ : ι => isCompact_closedBall (0 : ℂ) 1)

/-- The actual affine points bounded by one on exactly the specified
generators form a compact set in the intrinsic evaluation topology. -/
theorem boundedGeneratorCoordinates_isCompact (v : ι → S)
    (hv : Algebra.adjoin ℂ (Set.range v) = ⊤) :
    IsCompact {x : AffineComplexPoint S | ∀ i, ‖x (v i)‖ ≤ 1} := by
  exact (coordinateEvaluation_isClosedEmbedding v hv).isCompact_preimage
    (unitCoordinatePolydisk_isCompact ι)

end ArithCoh.Archimedean
