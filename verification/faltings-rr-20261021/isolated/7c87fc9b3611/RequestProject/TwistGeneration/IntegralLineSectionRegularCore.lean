module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.RelativeCanonical.LocalLineFramesCore
public import RequestProject.TwistGeneration.ChartMapCore
public import Mathlib.AlgebraicGeometry.Properties


/-! A nonzero actual section of a line on an integral scheme has nonzero,
nonzerodivisor coordinates on every nonempty trivializing open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.TwistGeneration
variable {X : Scheme.{0}} [IsIntegral X] (L : X.Modules) (hL : LocallyRankOne L)
include hL

/-- Vanishing on a nonempty open propagates through the genuine local frames,
using injective restrictions of integral structure-sheaf sections. -/
theorem line_globalSection_eq_zero_of_restrict_eq_zero
    (U : X.Opens) [hU : Nonempty U] (s : Γ(L, ⊤))
    (hs : moduleRes L (le_top : U ≤ ⊤) s = 0) : s = 0 := by
  classical
  let u : U := Classical.choice hU
  choose V hx e using hL
  let A (x : X) : ModuleTrivialOn L (V x) :=
    lineCoordinatesOfRestrictionIso (e x).some
  have hcov : (⨆ x, V x) = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨L.presheaf, L.isSheaf⟩
    V ⊤ (fun x => homOfLE (le_top : V x ≤ ⊤)) hcov.ge s 0 ?_
  intro x
  change moduleRes L (le_top : V x ≤ ⊤) s = moduleRes L le_top 0
  rw [map_zero]
  obtain ⟨y, hyU, hyV⟩ := nonempty_preirreducible_inter U.isOpen (V x).isOpen
    (show (U : Set X).Nonempty from ⟨u.1, u.2⟩) ⟨x, hx x⟩
  letI : Nonempty (U ⊓ V x : X.Opens) := ⟨⟨y, hyU, hyV⟩⟩
  apply ((A x).e (V x) le_rfl).injective
  rw [map_zero]
  apply map_injective_of_isIntegral X (homOfLE (inf_le_right : U ⊓ V x ≤ V x))
  rw [map_zero]
  have hsmall : moduleRes L (inf_le_right : U ⊓ V x ≤ V x)
      (moduleRes L (le_top : V x ≤ ⊤) s) = 0 := by
    have hh := congrArg (moduleRes L (inf_le_left : U ⊓ V x ≤ U)) hs
    simpa only [moduleRes_comp, map_zero] using hh
  have hh := congrArg ((A x).e (U ⊓ V x) inf_le_right) hsmall
  rw [(A x).res (V x) (U ⊓ V x) le_rfl inf_le_right, map_zero] at hh
  exact hh

/-- Any genuine local coordinate of a globally nonzero section is nonzero
on a nonempty frame open. No nonvanishing local equation is assumed. -/
theorem line_globalSection_coordinate_ne_zero
    (s : Γ(L, ⊤)) (hs : s ≠ 0) (U : X.Opens) [Nonempty U]
    (A : ModuleTrivialOn L U) : A.e U le_rfl (moduleRes L le_top s) ≠ 0 := by
  intro hz
  apply hs
  apply line_globalSection_eq_zero_of_restrict_eq_zero L hL U s
  apply (A.e U le_rfl).injective
  simpa only [map_zero] using hz

/-- The exact same coordinate is a regular local equation in the actual
integral section ring, allowing unit equations when the section has no zero. -/
theorem line_globalSection_coordinate_mem_nonZeroDivisors
    (s : Γ(L, ⊤)) (hs : s ≠ 0) (U : X.Opens) [Nonempty U]
    (A : ModuleTrivialOn L U) :
    A.e U le_rfl (moduleRes L le_top s) ∈ nonZeroDivisors Γ(X, U) :=
  mem_nonZeroDivisors_of_ne_zero (line_globalSection_coordinate_ne_zero L hL s hs U A)

end ArithCoh.TwistGeneration
