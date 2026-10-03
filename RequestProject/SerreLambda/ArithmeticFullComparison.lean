module

public import RequestProject.SerreLambda.ArithmeticModelComparison
public import RequestProject.SerreLambda.TwoTermCochainMaps

/-!
# Strict AMP2: actual cochain maps from finite projective models to full Čech cohomology

The alternating smart truncation maps canonically into the full complex. For any S4 model,
there is an actual quasi-isomorphism zigzag from that model to the full Čech realization.
The leg comparing ordered and alternating finite models uses the existing noncanonical
Formality map. This is an equivalence of the represented derived objects, not a canonical
determinant-line isomorphism or new coherence between the two Čech realizations.
-/

@[expose] public section
noncomputable section
open CategoryTheory NumberField ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.PNSerre
  ArithCoh.SheafCech ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (L : C.X.Modules) (𝔘 : FiniteAffineCover C.X) [LinearOrder 𝔘.ι] [Fintype 𝔘.ι]

/-- The precise alternating smart truncation used by the finite models. -/
abbrev fullAtlasTruncationComplex : CochainComplex (ModuleCat (𝓞 K)) ℕ :=
  twoTermCochain (fullAtlasTruncation C L 𝔘)

/-- The canonical identity/kernel-inclusion/zero map to the full Čech complex. -/
def fullAtlasTruncationInclusion :
    fullAtlasTruncationComplex C L 𝔘 ⟶ fullAtlasCechComplex C.f L 𝔘 :=
  fullCechTruncationInclusion (baseAction (baseHom C.f) L)
    (stdSys (⊤ : C.X.Opens) 𝔘.U)

variable {L 𝔘}

/-- The existing degree-zero sheaf comparison, starting with genuine Čech cycles. -/
def fullAtlasCyclesToH0 :
    baseCechCycles (baseAction (baseHom C.f) L) (stdSys (⊤ : C.X.Opens) 𝔘.U) 1 ≃ₗ[𝓞 K]
      HR (baseHom C.f) L 0 := by
  have e := (fullCechSectionsEquiv (baseAction (baseHom C.f) L)
      (stdSys (⊤ : C.X.Opens) 𝔘.U) (atlasCech_cover 𝔘)).symm.trans
    (fullCechH0Sections (baseAction (baseHom C.f) L)
      ((stdSys (⊤ : C.X.Opens) 𝔘.U).O ∅)).symm
  rw [show (stdSys (⊤ : C.X.Opens) 𝔘.U).O ∅ = ⊤ by simp [stdSys_O]] at e
  exact e

/-- The actual H⁰ map of the inclusion, under its explicit homology data,
is precisely the already accepted `fullAtlasTruncationH0` comparison. -/
theorem fullAtlasTruncationInclusion_H0_comparison :
    (fullAtlasCyclesToH0 (L := L) (𝔘 := 𝔘) C).toLinearMap ∘ₗ
      (fullCechTruncationH0MapData (baseAction (baseHom C.f) L)
        (stdSys (⊤ : C.X.Opens) 𝔘.U)).φH.hom =
      (fullAtlasTruncationH0 (L := L) (𝔘 := 𝔘) C).toLinearMap := by
  rfl

/-- The actual H¹ map is identity on the same quotient, hence preserves the
already accepted `fullAtlasTruncationH1` comparison, including torsion. -/
theorem fullAtlasTruncationInclusion_H1_comparison [C.X.IsSeparated]
    (A : LineBundleAtlas L 𝔘) :
    (fullAtlasTruncationH1 (L := L) (𝔘 := 𝔘) C A).toLinearMap ∘ₗ
      (fullCechTruncationH1MapData (baseAction (baseHom C.f) L)
        (stdSys (⊤ : C.X.Opens) 𝔘.U)).φH.hom =
      (fullAtlasTruncationH1 (L := L) (𝔘 := 𝔘) C A).toLinearMap := by
  rw [fullCechTruncationH1MapData_hom, LinearMap.comp_id]

/-- **Strict AMP2 inclusion gate.** AMP1 makes this particular canonical map a
categorical quasi-isomorphism in every natural-number degree. -/
theorem fullAtlasTruncationInclusion_quasiIso (hL : LocallyRankOne L)
    (A : LineBundleAtlas L 𝔘) : QuasiIso (fullAtlasTruncationInclusion C L 𝔘) :=
  fullCechTruncationInclusion_quasiIso _ _ (fullAtlas_homology_subsingleton C hL A)

/-- The actual finite-projective-model map to the full cochain complex. -/
def fullAtlasModelToFull
    (M : FiniteProjectiveModel (𝓞 K) (fullAtlasTruncation C L 𝔘)) :
    twoTermCochain M.d ⟶ fullAtlasCechComplex C.f L 𝔘 :=
  twoTermCochainMap M.toC ≫ fullAtlasTruncationInclusion C L 𝔘

theorem fullAtlasModelToFull_quasiIso (hL : LocallyRankOne L) (A : LineBundleAtlas L 𝔘)
    (M : FiniteProjectiveModel (𝓞 K) (fullAtlasTruncation C L 𝔘)) :
    QuasiIso (fullAtlasModelToFull C M) := by
  haveI := twoTermCochainMap_quasiIso M.toC M.quasiIso
  haveI := fullAtlasTruncationInclusion_quasiIso C hL A
  exact quasiIso_comp _ _

/-- **Actual S4/full-RΓ comparison.** Each S4 model is connected to the full
alternating Čech realization by a zigzag of actual categorical quasi-isomorphisms.
The S4-directed leg is the existing noncanonical Formality comparison. -/
theorem exists_S4_fullCech_quasiIso_zigzag (hL : LocallyRankOne L)
    (A : LineBundleAtlas L 𝔘) (N : OKGeomModel (baseHom C.f) L 𝔘) :
    ∃ (M : FiniteProjectiveModel (𝓞 K) (fullAtlasTruncation C L 𝔘))
      (u : twoTermCochain M.d ⟶ twoTermCochain N.d)
      (v : twoTermCochain M.d ⟶ fullAtlasCechComplex C.f L 𝔘),
      QuasiIso u ∧ QuasiIso v := by
  obtain ⟨M⟩ := exists_fullAtlasModel C A
  obtain ⟨u, hu⟩ := exists_quasiIso_altModel_to_ordModel C A M N
  exact ⟨M, twoTermCochainMap u, fullAtlasModelToFull C M,
    twoTermCochainMap_quasiIso u hu, fullAtlasModelToFull_quasiIso C hL A M⟩

end ArithCoh.SerreLambda
