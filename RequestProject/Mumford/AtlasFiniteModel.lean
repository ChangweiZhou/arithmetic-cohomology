module

public import RequestProject.SerreLambda.CommonCechFiniteModel
public import RequestProject.SerreLambda.FullCechAtlasComparison
public import RequestProject.Mumford.CechTensorTotal

/-!
# A finite projective model of the actual curve-atlas complex

The original flat arithmetic curve and actual line-bundle affine atlas
produce a finite projective model and an actual quasi-isomorphism into that
same full atlas Cech complex. Thus the product comparison can use the flat
terms proved for precisely this target, retaining the genuine degree-one
torsion in the two-term model. No geometric Kunneth theorem is an input.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.PNSerre
  ArithCoh.PNCoh ArithCoh.ProjectiveFiniteness ArithCoh.RelativeCanonical
  ArithCoh.SerreLambda ArithCoh.ClosedImmersion

namespace ArithCoh.Mumford.AtlasFiniteModel

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)
  (U : FiniteAffineCover C.X) [LinearOrder U.ι] [Fintype U.ι]

abbrev atlasTruncation :=
  baseCechBoundary (baseAction (baseHom C.f) L) (stdSys (⊤ : C.X.Opens) U.U) 1

/-- The actual smart-truncation kernel is actual curve sheaf H0. -/
def atlasTruncationH0 : TwoTermH0 (atlasTruncation C L U) ≃ₗ[𝓞 K]
    HR (baseHom C.f) L 0 := by
  have e := ((fullCechTruncationKernelEquiv (baseAction (baseHom C.f) L)
    (stdSys (⊤ : C.X.Opens) U.U)).trans
      ((fullCechSectionsEquiv (baseAction (baseHom C.f) L)
        (stdSys (⊤ : C.X.Opens) U.U) (atlasCech_cover U)).symm.trans
        (fullCechH0Sections (baseAction (baseHom C.f) L)
          ((stdSys (⊤ : C.X.Opens) U.U).O ∅)).symm))
  rw [show (stdSys (⊤ : C.X.Opens) U.U).O ∅ = ⊤ by simp [stdSys_O]] at e
  exact e

/-- Actual affine acyclicity identifies the original truncation cokernel with H1. -/
def atlasTruncationH1 (A : LineBundleAtlas L U) :
    TwoTermH1 (atlasTruncation C L U) ≃ₗ[𝓞 K] HR (baseHom C.f) L 1 := by
  haveI := arithmeticCurve_isSeparated C
  have e := baseCechCohomologyEquiv (baseAction (baseHom C.f) L)
    (stdSys (⊤ : C.X.Opens) U.U) (atlasCech_cover U) (atlasCech_acyclic L U A) 0
  rw [show (stdSys (⊤ : C.X.Opens) U.U).O ∅ = ⊤ by simp [stdSys_O]] at e
  exact e

/-- Finite cohomology and actual flat-chart H0 give the model existence hypotheses. -/
theorem exists_atlasFiniteModel (hL : LocallyRankOne L) (A : LineBundleAtlas L U) :
    Nonempty (FiniteProjectiveModel (𝓞 K) (atlasTruncation C L U)) := by
  have hframes := localFrames_of_locallyRankOne L hL
  haveI := arithmeticCurve_compactSpace C
  haveI := C.flat
  refine exists_finiteProjectiveModel ?_ ?_ ?_
  · haveI := arithmeticCurve_H0_finite C L hframes
    exact Module.Finite.equiv (atlasTruncationH0 C L U).symm
  · haveI := cechComplexR_H0_torsionFree (baseHom C.f) A
      (fun i => isTorsionFree_ΓR_of_flat C.f (U.isAffine i))
    let e : TwoTermH0 (atlasTruncation C L U) ≃ₗ[𝓞 K]
        TwoTermH0 (cechComplexR (baseHom C.f) L U) :=
      (atlasTruncationH0 C L U).trans (cechComplexR_H0_sheaf (baseHom C.f) L U).symm
    refine ArithCoh.isTorsionFree_of_injective (R := 𝓞 K)
      (M := TwoTermH0 (atlasTruncation C L U))
      (N := TwoTermH0 (cechComplexR (baseHom C.f) L U)) e.toLinearMap ?_
    exact e.injective
  · haveI := arithmeticCurve_H1_finite C L hframes
    exact Module.Finite.equiv (atlasTruncationH1 C L U A).symm

def atlasFiniteModel (hL : LocallyRankOne L) (A : LineBundleAtlas L U) :
    FiniteProjectiveModel (𝓞 K) (atlasTruncation C L U) :=
  Classical.choice (exists_atlasFiniteModel C L U hL A)

/-- Higher actual atlas homology vanishes by the original curve amplitude theorem. -/
theorem atlasHomologySubsingleton (hL : LocallyRankOne L) (A : LineBundleAtlas L U)
    (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton ((fullAtlasCechComplex C.f L U).homology q) := by
  haveI := arithmeticCurve_isSeparated C
  haveI := arithmetic_HR_subsingleton C L hL q hq
  exact (fullAtlasHomologyEquiv C.f L U A q).toEquiv.subsingleton

/-- Original model map followed by the genuine smart-truncation inclusion. -/
def atlasModelToFull (M : FiniteProjectiveModel (𝓞 K) (atlasTruncation C L U)) :
    twoTermCochain M.d ⟶ fullAtlasCechComplex C.f L U :=
  twoTermCochainMap M.toC ≫ fullCechTruncationInclusion
    (baseAction (baseHom C.f) L) (stdSys (⊤ : C.X.Opens) U.U)

/-- This specific actual curve-atlas map is a quasi-isomorphism in every degree. -/
theorem atlasModelToFull_quasiIso (hL : LocallyRankOne L) (A : LineBundleAtlas L U)
    (M : FiniteProjectiveModel (𝓞 K) (atlasTruncation C L U)) :
    QuasiIso (atlasModelToFull C L U M) := by
  haveI := twoTermCochainMap_quasiIso M.toC M.quasiIso
  haveI := fullCechTruncationInclusion_quasiIso
    (baseAction (baseHom C.f) L) (stdSys (⊤ : C.X.Opens) U.U)
    (atlasHomologySubsingleton C L U hL A)
  exact quasiIso_comp _ _

/-- The genuine finite-model tensor map into the same full atlas tensor total. -/
def atlasModelTensorToFull (M : FiniteProjectiveModel (𝓞 K) (atlasTruncation C L U)) :
    CechTensorTotal.tensorTotal (twoTermCochain M.d) (twoTermCochain M.d) ⟶
      CechTensorTotal.fullProductTensorTotal C.f C.f L L U U :=
  CechTensorTotal.tensorTotalMap (atlasModelToFull C L U M) (atlasModelToFull C L U M)

end ArithCoh.Mumford.AtlasFiniteModel
