module

public import RequestProject.Reuse.AnthropicSectionCartier
public import RequestProject.Vasiu.IdealSheafModuleFrames
public import RequestProject.RelativeCanonical.SectionFrameIso
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore

@[expose] public section

/-! Generic original section-ideal frames extracted from the universal source.
The two declaration bodies are unchanged. Their previously checked regular-equation
and sheaf-frame inputs are reused without rebuilding their dependency chain. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

/-- The original smooth relative-dimension-one SECTION theorem proves
global invertibility of the actual *ideal sheaf* of that section.
The regular local equation exists at every point, not merely on
the section's support. -/
theorem smoothCurveSection_idealIsInvertible
    {X B : Scheme.{0}} (π : X ⟶ B)
    [IsSeparated π] [SmoothOfRelativeDimension 1 π]
    (s : B ⟶ X) (hs : s ≫ π = 𝟙 B) :
    (s.ker).IsInvertible := by
  intro x
  exact section_local_equation π s hs x

/-- Every invertible ideal in the ACTUAL original scheme's
IdealSheafData sense defines a genuinely locally rank-one
module sheaf. The basis on ALL subopens is derived from
VasiuICM's regular-equation frame proof, not assumed. -/
theorem invertibleIdeal_toModules_locallyRankOne
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (hI : I.IsInvertible) :
    LocallyRankOne I.toModules := by
  intro x
  obtain ⟨U, a, hxa, t, ht, hCartier⟩ := hI x
  let W : X.affineOpens := X.affineBasicOpen a
  let s : Γ(I.toModules, W.1) :=
    I.regularEquationSection W t hCartier
  have hs : Scheme.Modules.IsFrameOn s W.1 :=
    I.isFrameOn_regularEquationSection W ht hCartier
  exact ⟨W.1, hxa,
    ⟨ArithCoh.RelativeCanonical.sectionFrameRestrictionUnitIso
      I.toModules W.1 s hs⟩⟩

end ArithCoh.Archimedean

