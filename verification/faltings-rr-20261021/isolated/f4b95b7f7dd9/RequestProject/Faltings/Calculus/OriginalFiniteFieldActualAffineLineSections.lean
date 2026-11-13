module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.DRR.Divisor.AffineChartSectionsCore
public import RequestProject.ClosedImmersion.FiniteLineBundleAtlasCore
public import RequestProject.RelativeCanonical.LocalLineFramesCore
public import RequestProject.RelativeCanonical.LineRepresentationCore
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated


/-!
# Invertibility of ACTUAL affine global line-sheaf sections

For a genuine affine separated scheme X and a locally rank-one
O_X-module sheaf L, show that the ACTUAL global sections
Γ(X,L) are invertible over Γ(X,O_X).

All ingredients already existed elsewhere in arithmetic-cohomology:
* finite affine trivializing atlas from local frames + compactness;
* lineFrameCocycle from the SAME local section frames;
* lineFrameIso identifying the original L with chartModule of those frames;
* DRR.Divisor.chartSec_invertible on the ACTUAL global chart sections.

The latter uses the original chart-section tensor multiplication and
its inverse cocycle, proving an invertible module rather than simply
a finite projective module. Transport by the genuine frame isomorphism
preserves the module action and constructs precisely the needed
Module.Invertible instance on Γ(X,L).

No artificial finite-field line, replacement scheme, free rank
assumption, global basis or Picard-class input is introduced.

This generic result is the missing algebraic bridge from the line
sheaf on the original zero-cycle Z to its actual coordinate ring.
It does NOT assume Z is reduced, regular or a disjoint collection
of field-valued points.

Verification status is recorded in the accompanying focused receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 8000

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.DRR.Divisor ArithCoh.Geom

namespace ArithCoh.Faltings.Calculus

/-- The true original global section module of a genuine line sheaf
on an affine separated scheme is invertible over its own global
function ring. The inverse is supplied by existing DRR chart
cocycle mathematics, NOT a new rank-one projectivity argument. -/
theorem originalAffine_lineSheafSections_invertible
    {X : Scheme.{0}} [IsAffine X] [X.IsSeparated]
    (L : X.Modules) (hL : LocallyRankOne L) :
    Module.Invertible Γ(X, ⊤) Γ(L, ⊤) := by
  haveI : CompactSpace X := inferInstance
  have hLocal (y : X) :
      ∃ U : X.Opens, y ∈ U ∧ Nonempty (ModuleTrivialOn L U) := by
    obtain ⟨U, hy, ⟨e⟩⟩ := hL y
    exact ⟨U, hy, ⟨lineCoordinatesOfRestrictionIso e⟩⟩
  obtain ⟨𝔘, ⟨A⟩⟩ := exists_finiteAffineAtlas L hLocal
  letI : Fintype 𝔘.ι := Fintype.ofFinite 𝔘.ι
  have hCompact (j : 𝔘.ι) : IsCompact (𝔘.U j : Set X) :=
    (𝔘.isAffine j).isCompact
  have hQS (j : 𝔘.ι) : IsQuasiSeparated (𝔘.U j : Set X) :=
    (𝔘.isAffine j).isQuasiSeparated
  have hInter (j k : 𝔘.ι) : IsCompact ((𝔘.U j ⊓ 𝔘.U k : X.Opens) : Set X) :=
    (hCompact j).inter_of_isOpen (hCompact k) (𝔘.U j).isOpen (𝔘.U k).isOpen
  let g : ChartCocycle 𝔘.U := lineFrameCocycle 𝔘.U A
  haveI : Module.Invertible Γ(X, ⊤) (ChartSec 𝔘.U g ⊤) :=
    chartSec_invertible (Y := X) (V := 𝔘.U)
      𝔘.covers hCompact hQS hInter g
  let e : ChartSec 𝔘.U g ⊤ ≃ₗ[Γ(X, ⊤)] Γ(L, ⊤) :=
    appLinearEquiv (lineFrameIso 𝔘.U A 𝔘.covers) ⊤
  exact Module.Invertible.congr e

end ArithCoh.Faltings.Calculus
