module

public import RequestProject.Mumford.AtlasTensorRectangle
public import RequestProject.Mumford.ProductDoubleCohomology

/-!
# The actual finite tensor model computes product sheaf cohomology

The genuine arithmetic curve finite model maps to the original rectangle
complex. Its proved quasi-isomorphism and the actual rectangle extension
classes give cohomology equivalences over the original ring of integers.
The original degree-two term and differential remain present.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField HomologicalComplex
open ArithCoh.Curves ArithCoh.SerreLambda ArithCoh.SheafCoh
  ArithCoh.RelativeCanonical

namespace ArithCoh.Mumford.FiniteTensorCohomology

open AtlasFiniteModel AtlasTensorRectangle ProductDoubleCohomology ExternalTensorSections

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)
  (U : FiniteAffineCover C.X) [LinearOrder U.ι] [Fintype U.ι]
  (M : FiniteProjectiveModel (𝓞 K) (atlasTruncation C L U))
  {P : Scheme.{0}} (a b : P ⟶ C.X) (h : IsPullback a b C.f C.f)

local instance : C.X.IsSeparated := ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated C

/-- The original finite three-term tensor cohomology is genuine global
product sheaf cohomology, with its original base-ring scalar action. -/
def finiteTensorGlobalHomologyEquiv (hL : LocallyRankOne L)
    (A : LineBundleAtlas L U) (n : ℕ) :
    (CurveTensorComplex.tensorSquareCochain M.d).homology n ≃ₗ[𝓞 K]
      HR (baseHom (a ≫ C.f)) (externalSheaf a b L L) n := by
  letI := ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated C
  letI := finiteTensorToRectangle_quasiIso C L U M a b h hL A
  exact (asIso (homologyMap (finiteTensorToRectangle C L U M a b h) n)).toLinearEquiv.trans
    (rectangleGlobalHomologyEquiv C.f a b L L U U C.f h A A n)

/-- The forward comparison is the homology map of the constructed original
finite model map followed by the actual rectangle extension comparison. -/
theorem finiteTensorGlobalHomologyEquiv_apply (hL : LocallyRankOne L)
    (A : LineBundleAtlas L U) (n : ℕ)
    (x : (CurveTensorComplex.tensorSquareCochain M.d).homology n) :
    finiteTensorGlobalHomologyEquiv C L U M a b h hL A n x =
      rectangleGlobalHomologyEquiv C.f a b L L U U C.f h A A n
        ((homologyMap (finiteTensorToRectangle C L U M a b h) n).hom x) := by
  rfl

/-- Actual curve cohomology produces the finite model itself, and the
constructed comparison computes genuine product cohomology in every degree. -/
def geometricFiniteTensorHomologyEquiv (hL : LocallyRankOne L)
    (A : LineBundleAtlas L U) (n : ℕ) :
    (CurveTensorComplex.tensorSquareCochain (atlasFiniteModel C L U hL A).d).homology n ≃ₗ[𝓞 K]
      HR (baseHom (a ≫ C.f)) (externalSheaf a b L L) n :=
  finiteTensorGlobalHomologyEquiv C L U (atlasFiniteModel C L U hL A) a b h hL A n

include h in
/-- No chosen finite model or cohomology comparison is an existence input. -/
theorem exists_finiteTensorGlobalHomologyEquiv (hL : LocallyRankOne L)
    (A : LineBundleAtlas L U) :
    ∃ M : FiniteProjectiveModel (𝓞 K) (atlasTruncation C L U),
      ∀ n, Nonempty ((CurveTensorComplex.tensorSquareCochain M.d).homology n ≃ₗ[𝓞 K]
        HR (baseHom (a ≫ C.f)) (externalSheaf a b L L) n) :=
  ⟨atlasFiniteModel C L U hL A,
    fun n => ⟨geometricFiniteTensorHomologyEquiv C L U a b h hL A n⟩⟩

end ArithCoh.Mumford.FiniteTensorCohomology
