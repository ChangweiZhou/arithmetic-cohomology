module

public import RequestProject.SerreLambda.FullCechCohomology
public import RequestProject.SerreLambda.FullCechFlatness
public import RequestProject.PNCohomology.AffineAcyclic
public import RequestProject.ProjectiveFiniteness.ArithmeticCurve

/-!
# The full arithmetic Čech complex and actual cohomology

All acyclicity hypotheses of the Čech comparison are discharged on the actual
affine line-bundle atlas. The conclusion identifies every cohomology module of
the full complex. It does not claim that degrees above one vanish.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Finset NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.PNSerre
  ArithCoh.AffineAcyclic ArithCoh.ProjectiveFiniteness ArithCoh.ClosedImmersion

namespace ArithCoh.SerreLambda

variable {X : Scheme} {R : Type} [CommRing R]
  (f : X ⟶ Spec (CommRingCat.of R)) (F : X.Modules)
  (𝔘 : FiniteAffineCover X) [LinearOrder 𝔘.ι] [Fintype 𝔘.ι]

/-- The actual cover supplies exactly the cover condition of the comparison. -/
theorem atlasCech_cover : (stdSys (⊤ : X.Opens) 𝔘.U).O ∅ ≤
    ⨆ i, (stdSys (⊤ : X.Opens) 𝔘.U).O {i} := by
  simpa [stdSys_O] using 𝔘.covers.ge

variable [X.IsSeparated] (A : LineBundleAtlas F 𝔘)

include A in
/-- Actual affine acyclicity on every nonempty intersection, in all positive
degrees. No vanishing premise is added to the geometry. -/
theorem atlasCech_acyclic : ∀ I : Finset 𝔘.ι, I.Nonempty → ∀ q, 0 < q →
    Subsingleton ((modAb F).H' q ((stdSys (⊤ : X.Opens) 𝔘.U).O I)) := by
  intro I hI q hq
  obtain ⟨i, hi⟩ := hI
  have ha : IsAffineOpen ((stdSys (⊤ : X.Opens) 𝔘.U).O I) := by
    simpa [stdSys_O] using affineCover_intersection_isAffine 𝔘 I ⟨i, hi⟩
  exact affine_Hq_subsingleton_of_localizesOn ha
    (ArithCoh.Projective.ModuleTrivialOn.localizesOn ha ((A i).mono (stdSys_le _ _ hi))) q hq

/-- Every positive categorical cohomology module of the full complex is
canonically the actual base-linear sheaf cohomology module. -/
def fullAtlasPositiveHomologyEquiv (A : LineBundleAtlas F 𝔘) (m : ℕ) :
    (fullAtlasCechComplex f F 𝔘).homology (m + 1) ≃ₗ[R] HR (baseHom f) F (m + 1) := by
  have e := fullCechPositiveHomologyEquiv (baseAction (baseHom f) F)
    (stdSys (⊤ : X.Opens) 𝔘.U) (atlasCech_cover 𝔘) (atlasCech_acyclic F 𝔘 A) m
  rw [show (stdSys (⊤ : X.Opens) 𝔘.U).O ∅ = ⊤ by simp [stdSys_O]] at e
  exact e

/-- The degree-zero comparison uses the actual sheaf-gluing map. -/
def fullAtlasZeroHomologyEquiv :
    (fullAtlasCechComplex f F 𝔘).homology 0 ≃ₗ[R] HR (baseHom f) F 0 := by
  have e := fullCechZeroHomologyEquiv (baseAction (baseHom f) F)
    (stdSys (⊤ : X.Opens) 𝔘.U) (atlasCech_cover 𝔘)
  rw [show (stdSys (⊤ : X.Opens) 𝔘.U).O ∅ = ⊤ by simp [stdSys_O]] at e
  exact e

/-- A single all-degree interface, without dropping any higher cohomology. -/
def fullAtlasHomologyEquiv (A : LineBundleAtlas F 𝔘) (q : ℕ) :
    (fullAtlasCechComplex f F 𝔘).homology q ≃ₗ[R] HR (baseHom f) F q :=
  match q with
  | 0 => fullAtlasZeroHomologyEquiv f F 𝔘
  | m + 1 => fullAtlasPositiveHomologyEquiv f F 𝔘 A m

section Arithmetic

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)
  (𝔙 : FiniteAffineCover C.X) [LinearOrder 𝔙.ι] [Fintype 𝔙.ι]
  (B : LineBundleAtlas L 𝔙)

include B in
/-- S4 finiteness now applies to the homology of this full concrete complex;
there is still no conclusion of amplitude [0,1]. -/
theorem fullArithmeticCechHomology_finite (q : ℕ) :
    Module.Finite (𝓞 K) ((fullAtlasCechComplex C.f L 𝔙).homology q) := by
  haveI := arithmeticCurve_isSeparated C
  haveI := arithmeticCurve_Hq_finite C L (localFrames_of_atlas C L B) q
  exact Module.Finite.equiv (fullAtlasHomologyEquiv C.f L 𝔙 B q).symm

end Arithmetic

end ArithCoh.SerreLambda
