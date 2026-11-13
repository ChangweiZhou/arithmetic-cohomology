module

public import RequestProject.ClosedImmersion.LineBundleCoherenceCore
public import RequestProject.ClosedImmersion.AffineLocalization
public import RequestProject.Curves.FiniteAffineCoverCore
public import Mathlib.AlgebraicGeometry.AffineScheme

/-! A genuine finite affine trivializing atlas from local rank-one frames.
Compactness supplies a finite subcover after refinement to affine neighborhoods. -/

@[expose] public section
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace



namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves
variable {X : Scheme.{u}} (L : X.Modules)

/-- Local rank-one frames on a quasi-compact scheme yield an actual finite affine atlas.
The finiteness is proved from compactness, not supplied as part of the invertibility input. -/
theorem exists_finiteAffineAtlas [CompactSpace X]
    (hL : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn L U)) :
    ∃ 𝔘 : FiniteAffineCover X, Nonempty (LineBundleAtlas L 𝔘) := by
  classical
  have hlocal (x : X) : ∃ V : X.Opens,
      IsAffineOpen V ∧ x ∈ V ∧ Nonempty (ModuleTrivialOn L V) := by
    obtain ⟨U, hx, ⟨A⟩⟩ := hL x
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
    exact ⟨V, hV, hxV, ⟨A.mono hVU⟩⟩
  choose V hV hxV A using hlocal
  have hcover : IsOpenCover V := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxV x⟩
  obtain ⟨s, hs⟩ := hcover.exists_finite_of_compactSpace
  let 𝔘 : FiniteAffineCover X :=
    { ι := s
      U x := V x.1
      isAffine x := hV x.1
      covers := hs }
  exact ⟨𝔘, ⟨fun x ↦ Classical.choice (A x.1)⟩⟩

end ArithCoh.ClosedImmersion
