module

public import RequestProject.SerreLambda.FullCechFlatness
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Actual flat tensor rows of the full Cech comparison

Tensoring an original cochain map with one genuine flat Cech term preserves
its quasi-isomorphism. Flatness is derived from the original flat morphism
and actual line frames. No flatness of cohomology is assumed. Assembling
these rows into the tensor total remains a separate finite-filtration step.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace ArithCoh.Mumford.FlatTensorRows

universe u
variable {R : Type u} [CommRing R]

/-- The actual complex obtained by tensoring every original differential. -/
abbrev tensorRow (M : ModuleCat.{u} R) (C : CochainComplex (ModuleCat.{u} R) ℕ) :=
  ((tensorLeft M).mapHomologicalComplex (.up ℕ)).obj C

/-- The actual original cochain map tensored with the identity of the fixed term. -/
abbrev tensorRowMap (M : ModuleCat.{u} R)
    {C D : CochainComplex (ModuleCat.{u} R) ℕ} (f : C ⟶ D) :
    tensorRow M C ⟶ tensorRow M D :=
  ((tensorLeft M).mapHomologicalComplex (.up ℕ)).map f

theorem tensorRow_differential_tmul (M : ModuleCat.{u} R)
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (p q : ℕ) (m : M) (x : C.X p) :
    (tensorRow M C).d p q (m ⊗ₜ[R] x) = m ⊗ₜ[R] C.d p q x := rfl

theorem tensorRowMap_tmul (M : ModuleCat.{u} R)
    {C D : CochainComplex (ModuleCat.{u} R) ℕ} (f : C ⟶ D)
    (p : ℕ) (m : M) (x : C.X p) :
    (tensorRowMap M f).f p (m ⊗ₜ[R] x) = m ⊗ₜ[R] f.f p x := rfl

/-- Flatness of the original fixed term proves preservation of the original quasi-isomorphism. -/
theorem tensorRowMap_quasiIso (M : ModuleCat.{u} R) [Module.Flat R M]
    {C D : CochainComplex (ModuleCat.{u} R) ℕ} (f : C ⟶ D) [QuasiIso f] :
    QuasiIso (tensorRowMap M f) := by
  infer_instance

open ArithCoh.SerreLambda ArithCoh.Curves

variable {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of R)) [Flat g]
  [X.IsSeparated] (F : X.Modules) (U : FiniteAffineCover X)
  [LinearOrder U.ι] (A : LineBundleAtlas F U)

include A in
/-- Every genuine atlas term gives a proved exact tensor row, including all higher degrees. -/
theorem atlasTensorRowMap_quasiIso (p : ℕ)
    {C D : CochainComplex (ModuleCat.{u} R) ℕ} (f : C ⟶ D) [QuasiIso f] :
    QuasiIso (tensorRowMap ((fullAtlasCechComplex g F U).X p) f) := by
  letI := fullAtlasCechComplex_term_flat g F U A p
  exact tensorRowMap_quasiIso _ f

end ArithCoh.Mumford.FlatTensorRows
