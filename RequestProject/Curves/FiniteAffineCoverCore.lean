module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore

/-! Original finite affine cover and actual line-atlas definitions, without unrelated cohomology.
Verification status is recorded in the accompanying focused receipt. -/
@[expose] public noncomputable section
universe u
open AlgebraicGeometry TopologicalSpace
namespace ArithCoh.Curves

/-- **A finite affine open cover** of a scheme `X`: a finite index type `ι`, opens `U i`, each
affine, whose union is `X`.  Nothing about cohomology is recorded here. -/
structure FiniteAffineCover (X : Scheme.{u}) where
  /-- The index type. -/
  ι : Type u
  /-- The index type is finite. -/
  [finite : Finite ι]
  /-- The opens of the cover. -/
  U : ι → X.Opens
  /-- Each open is affine. -/
  isAffine : ∀ i, IsAffineOpen (U i)
  /-- The opens cover `X`. -/
  covers : iSup U = ⊤

attribute [instance] FiniteAffineCover.finite


variable {X : Scheme.{u}}

/-- A **line-bundle atlas** of `L` on a finite affine cover: a trivialisation (local frame) of `L`
on every member of the cover. -/
abbrev LineBundleAtlas (L : X.Modules) (𝔘 : FiniteAffineCover X) : Type u :=
  ∀ i, ModuleTrivialOn L (𝔘.U i)


end ArithCoh.Curves
