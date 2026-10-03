module

public import RequestProject.SerreLambda.ArithmeticAmplitude
public import RequestProject.DRR.Formality

/-!
# AMP2: the two-term truncation computes the whole full Čech complex

With the general amplitude theorem, the full alternating atlas complex has no
cohomology above degree one. Its two-term truncation `C⁰ → Z¹`, whose cohomology is the
actual sheaf cohomology in degrees zero and one, therefore has the same cohomology
as the full complex in every degree. Finite projective models of the truncation exist
and any two models, alternating or ordered (the S4 complex), are connected by an
actual quasi-isomorphism through the algebraic chain-map lemma.

This identifies the S4 two-term model with the full derived global sections at the level
of cohomology and of chain maps between finite projective models. It does not assert
any duality.
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite NumberField
open ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.PNSerre
  ArithCoh.Curves ArithCoh.Projective ArithCoh.ProjectiveFiniteness ArithCoh.ClosedImmersion
  ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (L : C.X.Modules) (𝔘 : FiniteAffineCover C.X) [LinearOrder 𝔘.ι] [Fintype 𝔘.ι]

/-- The alternating two-term truncation `C⁰ → Z¹` of the full atlas Čech complex. -/
abbrev fullAtlasTruncation :
    concentratedCochains (atlasCechSystem C.f L 𝔘) 1 →ₗ[𝓞 K]
      baseCechCycles (baseAction (baseHom C.f) L) (stdSys (⊤ : C.X.Opens) 𝔘.U) 2 :=
  baseCechBoundary (baseAction (baseHom C.f) L) (stdSys (⊤ : C.X.Opens) 𝔘.U) 1

variable {L 𝔘}

/-- `H⁰` of the truncation is the actual sheaf `H⁰`. -/
def fullAtlasTruncationH0 :
    TwoTermH0 (fullAtlasTruncation C L 𝔘) ≃ₗ[𝓞 K] HR (baseHom C.f) L 0 := by
  have e := (fullCechSectionsEquiv (baseAction (baseHom C.f) L)
      (stdSys (⊤ : C.X.Opens) 𝔘.U) (atlasCech_cover 𝔘)).symm.trans
    (fullCechH0Sections (baseAction (baseHom C.f) L)
      ((stdSys (⊤ : C.X.Opens) 𝔘.U).O ∅)).symm
  rw [show (stdSys (⊤ : C.X.Opens) 𝔘.U).O ∅ = ⊤ by simp [stdSys_O]] at e
  refine (LinearEquiv.ofEq _ _ ?_).trans e
  exact LinearMap.ker_codRestrict _ _ _

/-- `H¹` of the truncation is the actual sheaf `H¹`. -/
def fullAtlasTruncationH1 [C.X.IsSeparated] (A : LineBundleAtlas L 𝔘) :
    TwoTermH1 (fullAtlasTruncation C L 𝔘) ≃ₗ[𝓞 K] HR (baseHom C.f) L 1 := by
  have e := baseCechCohomologyEquiv (baseAction (baseHom C.f) L)
    (stdSys (⊤ : C.X.Opens) 𝔘.U) (atlasCech_cover 𝔘) (atlasCech_acyclic L 𝔘 A) 0
  rw [show (stdSys (⊤ : C.X.Opens) 𝔘.U).O ∅ = ⊤ by simp [stdSys_O]] at e
  exact e

/-- **AMP2, vanishing half.** The full atlas complex has no homology above degree one. -/
theorem fullAtlas_homology_subsingleton (hL : LocallyRankOne L) (A : LineBundleAtlas L 𝔘)
    (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton ((fullAtlasCechComplex C.f L 𝔘).homology q) := by
  haveI := arithmeticCurve_isSeparated C
  haveI := arithmetic_HR_subsingleton C L hL q hq
  exact (fullAtlasHomologyEquiv C.f L 𝔘 A q).toEquiv.subsingleton

/-- Finite projective models of the alternating truncation exist. -/
theorem exists_fullAtlasModel (A : LineBundleAtlas L 𝔘) :
    Nonempty (FiniteProjectiveModel (𝓞 K) (fullAtlasTruncation C L 𝔘)) := by
  haveI := arithmeticCurve_isSeparated C
  haveI := C.flat
  have hfr := localFrames_of_atlas C L A
  have hflat : Module.Flat (𝓞 K) (concentratedCochains (atlasCechSystem C.f L 𝔘) 1) :=
    fullAtlasCechTerm_flat C.f L 𝔘 A 0
  haveI : Module.IsTorsionFree (𝓞 K) (concentratedCochains (atlasCechSystem C.f L 𝔘) 1) :=
    ArithCoh.isTorsionFree_of_flat_dedekind
  refine exists_finiteProjectiveModel ?_ ?_ ?_
  · haveI := arithmeticCurve_H0_finite C L hfr
    exact Module.Finite.equiv (fullAtlasTruncationH0 C).symm
  · exact ArithCoh.isTorsionFree_of_injective (R := 𝓞 K)
      (M := LinearMap.ker (fullAtlasTruncation C L 𝔘))
      (N := concentratedCochains (atlasCechSystem C.f L 𝔘) 1)
      (LinearMap.ker (fullAtlasTruncation C L 𝔘)).subtype (Submodule.injective_subtype _)
  · haveI := arithmeticCurve_H1_finite C L hfr
    exact Module.Finite.equiv (fullAtlasTruncationH1 (L := L) (𝔘 := 𝔘) C A).symm

/-- **AMP2, model half.** Any finite projective model of the alternating truncation is
connected by an actual quasi-isomorphism to any S4 geometric model of the ordered Čech
complex of the same atlas: both compute the sheaf cohomology of `L` in degrees `0, 1`. -/
theorem exists_quasiIso_altModel_to_ordModel (A : LineBundleAtlas L 𝔘)
    (M : FiniteProjectiveModel (𝓞 K) (fullAtlasTruncation C L 𝔘))
    (N : OKGeomModel (baseHom C.f) L 𝔘) :
    ∃ u : TwoTermHom M.d N.d, IsQuasiIso u := by
  haveI := arithmeticCurve_isSeparated C
  obtain ⟨e0⟩ : Nonempty (TwoTermH0 M.d ≃ₗ[𝓞 K] TwoTermH0 N.d) :=
    ⟨(M.H0_equiv.trans (fullAtlasTruncationH0 (L := L) (𝔘 := 𝔘) C)).trans (N.H0_sheaf).symm⟩
  obtain ⟨e1⟩ : Nonempty (TwoTermH1 M.d ≃ₗ[𝓞 K] TwoTermH1 N.d) :=
    ⟨(M.H1_equiv.trans (fullAtlasTruncationH1 (L := L) (𝔘 := 𝔘) C A)).trans (N.H1_sheaf A).symm⟩
  exact DRR.exists_quasiIso_of_cohomology_equiv (dP := M.d) (dQ := N.d) e0 e1

end ArithCoh.SerreLambda
