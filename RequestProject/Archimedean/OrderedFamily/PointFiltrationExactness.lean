import RequestProject.Archimedean.OrderedFamily.LocalFiltrationSplitting
import RequestProject.Archimedean.OrderedFamily.IteratedSectionQuotient
import RequestProject.RelativeCanonical.GeometricComplexRankPointFibre

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The original pushed filtration remains exact at an actual complex point

SOURCE ONLY, UNCOMPILED. The local splitting prerequisite is still pending.
The actual finite rank frame produces the local split original row. The
original point factors through that neighborhood because Spec C has one
point. Arbitrary pullback is used only on this constructed split row.
The second endpoint constructs its right-hand frame from the original
iterated supported quotient, on the same family and for arbitrary lists.
No kernel-preservation, splitting, frame, or base-change premise is added
to that endpoint. The categorical foundations used by the accepted
pushforward filtration remain explicit.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor

namespace ArithCoh.Archimedean.OrderedFamily

/-- A genuine local rank frame gives exactness at the original complex point
by factoring that same point through the constructed splitting neighborhood. -/
theorem complexPoint_pullback_shortExact_of_rankFrame
    {B : Scheme.{0}} {S : ShortComplex B.Modules} (hS : S.ShortExact)
    (b : Spec (CommRingCat.of ℂ) ⟶ B) {U : B.Opens} {k : ℕ}
    (C : ModuleRankFrameOn S.X₃ U k)
    (hb : b (default : Spec (CommRingCat.of ℂ)) ∈ U) :
    (S.map (Scheme.Modules.pullback b)).ShortExact := by
  obtain ⟨V, _hVU, hxV, hV⟩ :=
    LocalFiltrationSplitting.exists_local_original_pullback_shortExact
      hS C (b (default : Spec (CommRingCat.of ℂ))) hb
  have hRange : Set.range b ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨b x, ?_⟩, rfl⟩
    simpa only [Subsingleton.elim x (default : Spec (CommRingCat.of ℂ))] using hxV
  let a : Spec (CommRingCat.of ℂ) ⟶ V.toScheme :=
    IsOpenImmersion.lift V.ι b hRange
  have ha : a ≫ V.ι = b := by
    dsimp [a]
    apply IsOpenImmersion.lift_fac
  simpa only [ha] using hV (Spec (CommRingCat.of ℂ)) a

variable {X B : Scheme.{0}} (π : X ⟶ B)
  [IsSeparated π] [SmoothOfRelativeDimension 1 π]
  [HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
  [HasExt.{0} (CategoryTheory.Sheaf
    (Opens.grothendieckTopology B) AddCommGrpCat.{0})]
  [EnoughInjectives (CategoryTheory.Sheaf
    (Opens.grothendieckTopology B) AddCommGrpCat.{0})]

/-- The literal original pushforward cokernel filtration is short exact
under the original point pullback. Both its exactness and its rank frame
are constructed from the actual family and coefficient line. Empty tails
and coincident sections are allowed. -/
theorem iterated_pushforward_filtration_point_shortExact
    (E : X.Modules) (hE : LocallyRankOne E)
    (s : FamilySection π) (ss : List (FamilySection π))
    (b : Spec (CommRingCat.of ℂ) ⟶ B) :
    ((pushforwardInsertionFiltration π s.val (iteratedInclusion π E ss)).map
      (Scheme.Modules.pullback b)).ShortExact := by
  let S := pushforwardInsertionFiltration π s.val (iteratedInclusion π E ss)
  have hN : LocallyRankOne (iteratedKernel π E ss) :=
    iteratedKernel_locallyRankOne π E hE ss
  have hS : S.ShortExact :=
    pushforwardInsertionFiltration_shortExact π s.val s.property hN
      (iteratedInclusion π E ss)
  obtain ⟨U, hxU, ⟨C⟩⟩ :=
    iteratedSupportedQuotient_locallyRank π E hE ss
      (b (default : Spec (CommRingCat.of ℂ)))
  change ModuleRankFrameOn S.X₃ U ss.length at C
  exact complexPoint_pullback_shortExact_of_rankFrame hS b C hxU

end ArithCoh.Archimedean.OrderedFamily
