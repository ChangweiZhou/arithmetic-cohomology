module

public import RequestProject.Archimedean.AffineComplexPoint
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor pairs and underlying Zariski points

Two actual complex algebra points determine a complex algebra point of the
tensor product. This construction is jointly continuous for the intrinsic
evaluation topologies: evaluation on every tensor is a finite sum of products
of coordinate evaluations.

For algebras in the universe of `ℂ`, an algebra point also determines its
underlying point of the scheme spectrum. This latter map has Zariski codomain,
and continuity follows from the nonvanishing description of basic opens.
No finite-type, smoothness, separatedness, or analytic Hausdorffness hypothesis
is used or supplied here.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace ArithCoh.Archimedean.AffineComplexPoint

section TensorPair

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

/-- The algebra point of the tensor product induced by two actual algebra points. -/
def tensorPair (p : AffineComplexPoint A × AffineComplexPoint B) :
    AffineComplexPoint (A ⊗[ℂ] B) :=
  ⟨Algebra.TensorProduct.productMap p.1.toAlgHom p.2.toAlgHom⟩

/-- Evaluation on a pure tensor is the product of the two actual evaluations. -/
@[simp]
theorem tensorPair_apply_tmul (p : AffineComplexPoint A × AffineComplexPoint B)
    (a : A) (b : B) : tensorPair p (a ⊗ₜ[ℂ] b) = p.1 a * p.2 b :=
  Algebra.TensorProduct.productMap_apply_tmul p.1.toAlgHom p.2.toAlgHom a b

/-- Restriction to the left factor recovers the first algebra point. -/
@[simp]
theorem tensorPair_comp_includeLeft (p : AffineComplexPoint A × AffineComplexPoint B) :
    (tensorPair p).toAlgHom.comp
      (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B) = p.1.toAlgHom :=
  Algebra.TensorProduct.productMap_left p.1.toAlgHom p.2.toAlgHom

/-- Restriction to the right factor recovers the second algebra point. -/
@[simp]
theorem tensorPair_comp_includeRight (p : AffineComplexPoint A × AffineComplexPoint B) :
    (tensorPair p).toAlgHom.comp
      (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B) = p.2.toAlgHom :=
  Algebra.TensorProduct.productMap_right p.1.toAlgHom p.2.toAlgHom

/-- Pairing algebra points is jointly continuous for the evaluation topologies. -/
theorem continuous_tensorPair : Continuous (tensorPair (A := A) (B := B)) := by
  apply (continuous_iff _).mpr
  intro z
  refine TensorProduct.induction_on z ?_ ?_ ?_
  · change Continuous (fun p : AffineComplexPoint A × AffineComplexPoint B =>
      (tensorPair p).toAlgHom 0)
    simpa only [map_zero] using
      (continuous_const : Continuous
        (fun _ : AffineComplexPoint A × AffineComplexPoint B => (0 : ℂ)))
  · intro a b
    simpa only [tensorPair_apply_tmul] using
      ((continuous_eval a).comp continuous_fst).mul
        ((continuous_eval b).comp continuous_snd)
  · intro x y hx hy
    change Continuous (fun p : AffineComplexPoint A × AffineComplexPoint B =>
      (tensorPair p).toAlgHom (x + y))
    simpa only [map_add] using hx.add hy

end TensorPair

section UnderlyingPoint

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

/-- The underlying scheme point of the actual `Spec ℂ`-valued algebra point.
The target carries its scheme Zariski topology. -/
def underlyingPoint (p : AffineComplexPoint A) : Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom p.toAlgHom.toRingHom) default

/-- Membership in a Zariski basic open is exactly nonvanishing of evaluation. -/
@[simp]
theorem underlyingPoint_mem_basicOpen (p : AffineComplexPoint A) (a : A) :
    underlyingPoint p ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ↔
      p a ≠ 0 := by
  change p.toAlgHom a ∉ (⊥ : Ideal ℂ) ↔ p a ≠ 0
  exact not_congr Ideal.mem_bot

/-- The inverse image of a Zariski basic open in the analytic point topology. -/
theorem preimage_underlyingPoint_basicOpen (a : A) :
    underlyingPoint ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) =
      {p : AffineComplexPoint A | p a ≠ 0} := by
  ext p
  exact underlyingPoint_mem_basicOpen p a

/-- Forgetting to the underlying Zariski point is continuous. -/
theorem continuous_underlyingPoint : Continuous (underlyingPoint (A := A)) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨a, rfl⟩
  rw [preimage_underlyingPoint_basicOpen]
  exact isOpen_ne_fun (continuous_eval a) continuous_const

/-- The actual scheme morphism associated to the tensor pair projects to the
first actual scheme morphism. -/
@[reassoc (attr := simp)]
theorem spec_tensorPair_comp_includeLeft
    (p : AffineComplexPoint A × AffineComplexPoint B) :
    Spec.map (CommRingCat.ofHom (tensorPair p).toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B).toRingHom) =
      Spec.map (CommRingCat.ofHom p.1.toAlgHom.toRingHom) := by
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
      ((tensorPair p).toAlgHom.comp
        (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B)).toRingHom) = _
  rw [tensorPair_comp_includeLeft]

/-- The actual scheme morphism associated to the tensor pair projects to the
second actual scheme morphism. -/
@[reassoc (attr := simp)]
theorem spec_tensorPair_comp_includeRight
    (p : AffineComplexPoint A × AffineComplexPoint B) :
    Spec.map (CommRingCat.ofHom (tensorPair p).toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B).toRingHom) =
      Spec.map (CommRingCat.ofHom p.2.toAlgHom.toRingHom) := by
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
      ((tensorPair p).toAlgHom.comp
        (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B)).toRingHom) = _
  rw [tensorPair_comp_includeRight]

/-- The first spectrum projection recovers the underlying first point. -/
@[simp]
theorem underlyingPoint_tensorPair_fst
    (p : AffineComplexPoint A × AffineComplexPoint B) :
    Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] B).toRingHom)
      (underlyingPoint (tensorPair p)) = underlyingPoint p.1 := by
  exact congrArg (fun g : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of A) => g default)
    (spec_tensorPair_comp_includeLeft p)

/-- The second spectrum projection recovers the underlying second point. -/
@[simp]
theorem underlyingPoint_tensorPair_snd
    (p : AffineComplexPoint A × AffineComplexPoint B) :
    Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] A ⊗[ℂ] B).toRingHom)
      (underlyingPoint (tensorPair p)) = underlyingPoint p.2 := by
  exact congrArg (fun g : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of B) => g default)
    (spec_tensorPair_comp_includeRight p)

end UnderlyingPoint

end ArithCoh.Archimedean.AffineComplexPoint
