import FaltingsRRCechCohomologyCompatibility
import RequestProject.ClosedImmersion.FiniteLineBundleAtlasCore
import RequestProject.PNCohomology.AffineDerivedAcyclicCore
import RequestProject.ClosedImmersion.AffineLocalization
import RequestProject.ProjectiveFiniteness.ArithmeticCurve

/- Private exact existing-source prefix. Only import/public-module compatibility headers differ; declaration bodies unchanged. Uncompiled pending receipt. -/


/-!
# The full arithmetic Čech complex and actual cohomology

All acyclicity hypotheses of the Čech comparison are discharged on the actual
affine line-bundle atlas. The conclusion identifies every cohomology module of
the full complex. It does not claim that degrees above one vanish.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Finset NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.PNSerre
  ArithCoh.AffineAcyclic ArithCoh.ProjectiveFiniteness ArithCoh.ClosedImmersion

namespace ArithCoh.SerreLambda

/- Exact existing FullCechFlatness declaration excerpt, revision8682951.
The omitted flatness/complex tail is not imported or reconstructed. -/
section OriginalAffineIntersections
universe u
variable {X : Scheme.{u}} {R : Type u} [CommRing R]
/-- Every nonempty finite intersection from an actual affine cover is affine. -/
theorem affineCover_intersection_isAffine [X.IsSeparated] (𝔘 : FiniteAffineCover X)
    (I : Finset 𝔘.ι) (hI : I.Nonempty) : IsAffineOpen (I.inf 𝔘.U) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp at hI
  | @insert i I hi ih =>
    rw [Finset.inf_insert]
    by_cases h : I.Nonempty
    · exact isAffineOpen_inf_of_isSeparated (𝔘.isAffine i) (ih h)
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simpa using 𝔘.isAffine i

end OriginalAffineIntersections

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


end ArithCoh.SerreLambda
