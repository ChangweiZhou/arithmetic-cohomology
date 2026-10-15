module

public import RequestProject.TwistGeneration.InverseLineNativeIdealMapCore
public import RequestProject.TwistGeneration.IntegralLineSectionRegularCore
public import RequestProject.TwistGeneration.AffineLocalIsomorphismCore

/-! The normalized inverse-line factor is an isomorphism onto the actual native
zero-immersion ideal. Surjectivity uses its literal principal kernel on affine
subopens; injectivity uses the nonzero coordinate of the original global section
on the integral scheme. The isomorphism retains the original ideal inclusion. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Faltings.Calculus
namespace ArithCoh.TwistGeneration
variable {X : Scheme.{0}} [X.IsSeparated] (L : X.Modules)
  (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas L 𝔘) (s : Γ(L, ⊤))

/-- The actual native kernel is the original coordinate ideal on every affine
subopen of a frame, by the native ideal sheaf's genuine restriction law. -/
lemma finiteFrameSectionZeroImmersion_kernel_on_affine
    (j : 𝔘.ι) (W : X.Opens) (hWaff : IsAffineOpen W) (hW : W ≤ 𝔘.U j) :
    RingHom.ker ((finiteFrameSectionZeroImmersion L 𝔘 A s).app W).hom =
      Ideal.span {(A j).e W hW (moduleRes L le_top s)} := by
  letI : IsClosedImmersion (finiteFrameSectionZeroImmersion L 𝔘 A s) :=
    finiteFrameSectionZeroImmersion_isClosed L 𝔘 A s
  have hmap := (finiteFrameSectionZeroImmersion L 𝔘 A s).ker.map_ideal
    (U := ⟨W, hWaff⟩) (V := ⟨𝔘.U j, 𝔘.isAffine j⟩) hW
  rw [finiteFrameSectionZeroImmersion_ideal] at hmap
  have hcoord := lineSectionCoordinateIdeal_map L (A j) le_rfl hW s
  simpa only [Scheme.Hom.ker_apply, lineSectionCoordinateIdeal] using
    hmap.symm.trans hcoord

/-- The factor's inclusion is still multiplication by the exact section coordinate
on every chart subopen. -/
lemma inverseLineToNativeZeroIdeal_app_inclusion
    (j : 𝔘.ι) (W : X.Opens) (hW : W ≤ 𝔘.U j)
    (t : ChartSec 𝔘.U (cocycleInv (lineFrameCocycle 𝔘.U A)) W) :
    (immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s)).app W
        ((inverseLineToNativeZeroIdeal L 𝔘 A s).app W t) =
      chartSections (cocycleInv (lineFrameCocycle 𝔘.U A)) j hW t *
        (A j).e W hW (moduleRes L le_top s) := by
  have h := congrArg (fun f => f.app W t)
    (inverseLineToNativeZeroIdeal_inclusion L 𝔘 A s)
  change (immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s)).app W
      ((inverseLineToNativeZeroIdeal L 𝔘 A s).app W t) =
    (inverseLineSectionToUnit L 𝔘.U A s 𝔘.covers).app W t at h
  exact h.trans (inverseLineSectionToUnit_app L 𝔘.U A s 𝔘.covers j W hW t)

/-- The actual factor is bijective on nonempty affine chart subopens. Neither
regularity of a supplied equation nor freeness of the ideal is assumed. -/
theorem inverseLineToNativeZeroIdeal_app_bijective [IsIntegral X]
    (hL : LocallyRankOne L) (hs : s ≠ 0)
    (j : 𝔘.ι) (W : X.Opens) (hWaff : IsAffineOpen W) [Nonempty W]
    (hW : W ≤ 𝔘.U j) :
    Function.Bijective ((inverseLineToNativeZeroIdeal L 𝔘 A s).app W) := by
  have hr : (A j).e W hW (moduleRes L le_top s) ≠ 0 :=
    line_globalSection_coordinate_ne_zero L hL s hs W ((A j).mono hW)
  constructor
  · intro t u htu
    apply (chartSections (cocycleInv (lineFrameCocycle 𝔘.U A)) j hW).injective
    apply mul_right_cancel₀ hr
    have h := congrArg
      ((immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s)).app W) htu
    exact (inverseLineToNativeZeroIdeal_app_inclusion L 𝔘 A s j W hW t).symm.trans
      (h.trans (inverseLineToNativeZeroIdeal_app_inclusion L 𝔘 A s j W hW u))
  · intro q
    have hmem : (show Γ(X, W) from (immersionIdealInclusion
        (finiteFrameSectionZeroImmersion L 𝔘 A s)).app W q) ∈
        Ideal.span {(A j).e W hW (moduleRes L le_top s)} := by
      rw [← finiteFrameSectionZeroImmersion_kernel_on_affine L 𝔘 A s j W hWaff hW,
        immersionIdealInclusion_app_eq]
      exact ((immersionIdealSectionsIso
        (finiteFrameSectionZeroImmersion L 𝔘 A s) W).hom q).property
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
    refine ⟨(chartSections (cocycleInv (lineFrameCocycle 𝔘.U A)) j hW).symm a, ?_⟩
    apply immersionIdealInclusion_app_injective
      (finiteFrameSectionZeroImmersion L 𝔘 A s) W
    rw [inverseLineToNativeZeroIdeal_app_inclusion L 𝔘 A s j W hW,
      LinearEquiv.apply_symm_apply]
    exact ha

/-- The original normalized factor is an isomorphism of actual module sheaves. -/
theorem inverseLineToNativeZeroIdeal_isIso [IsIntegral X]
    (hL : LocallyRankOne L) (hs : s ≠ 0) :
    IsIso (inverseLineToNativeZeroIdeal L 𝔘 A s) := by
  apply sheafMap_isIso_of_nonempty_affine_cover 𝔘.U 𝔘.covers
  intro j W hWaff hn hW
  letI : Nonempty W := hn
  exact inverseLineToNativeZeroIdeal_app_bijective L 𝔘 A s hL hs j W hWaff hW

/-- The inverse frame-cocycle line is identified with the literal native ideal,
using the section-induced map itself as the forward isomorphism. -/
def inverseLineNativeZeroIdealIso [IsIntegral X]
    (hL : LocallyRankOne L) (hs : s ≠ 0) :
    chartModule 𝔘.U (cocycleInv (lineFrameCocycle 𝔘.U A)) ≅
      immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s) := by
  letI := inverseLineToNativeZeroIdeal_isIso L 𝔘 A s hL hs
  exact asIso (inverseLineToNativeZeroIdeal L 𝔘 A s)

/-- This identification retains the literal ideal inclusion and original section,
rather than merely asserting an unspecified isomorphism of lines. -/
theorem inverseLineNativeZeroIdealIso_inclusion [IsIntegral X]
    (hL : LocallyRankOne L) (hs : s ≠ 0) :
    (inverseLineNativeZeroIdealIso L 𝔘 A s hL hs).hom ≫
      immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s) =
    inverseLineSectionToUnit L 𝔘.U A s 𝔘.covers :=
  inverseLineToNativeZeroIdeal_inclusion L 𝔘 A s

end ArithCoh.TwistGeneration
