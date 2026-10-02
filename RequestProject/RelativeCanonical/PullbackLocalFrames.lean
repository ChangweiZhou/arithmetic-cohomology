module
public import RequestProject.RelativeCanonical.PullbackUnit
public import RequestProject.ProjectiveTwists.PNTwist
public import Mathlib.AlgebraicGeometry.Restrict

/-! Genuine local rank-one frames under pullback. All comparisons are actual
module-sheaf isomorphisms, built from functorial pullback and the structure unit. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {X Y : Scheme.{0}}

/-- Actual local free rank-one frames, expressed as isomorphisms on open schemes. -/
def LocallyRankOne (F : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

/-- Restriction of pullback is canonically pullback of restriction. -/
def pullbackRestrictionIso (f : X ⟶ Y) (F : Y.Modules) (U : Y.Opens) :
    ((Scheme.Modules.pullback f).obj F).restrict (f ⁻¹ᵁ U).ι ≅
      (Scheme.Modules.pullback (f ∣_ U)).obj (F.restrict U.ι) :=
  (Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app _ ≪≫
    (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app F ≪≫
    (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app F ≪≫
    (Scheme.Modules.pullbackComp (f ∣_ U) U.ι).symm.app F ≪≫
    (Scheme.Modules.pullback (f ∣_ U)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app F)

/-- The pullback of a supplied genuine local frame remains a genuine frame. -/
def pullbackLocalFrame (f : X ⟶ Y) (F : Y.Modules) (U : Y.Opens)
    (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    ((Scheme.Modules.pullback f).obj F).restrict (f ⁻¹ᵁ U).ι ≅
      SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf :=
  pullbackRestrictionIso f F U ≪≫
    (Scheme.Modules.pullback (f ∣_ U)).mapIso e ≪≫ pullbackUnitIso (f ∣_ U)

theorem pullback_locallyRankOne (f : X ⟶ Y) (F : Y.Modules) (hF : LocallyRankOne F) :
    LocallyRankOne ((Scheme.Modules.pullback f).obj F) := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hF (f x)
  exact ⟨f ⁻¹ᵁ U, hx, ⟨pullbackLocalFrame f F U e⟩⟩

theorem locallyRankOne_of_iso {F G : X.Modules} (e : F ≅ G) (hG : LocallyRankOne G) :
    LocallyRankOne F := by
  intro x
  obtain ⟨U, hx, ⟨t⟩⟩ := hG x
  exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫ t⟩⟩

/-- The canonical projective twists have actual local rank-one sheaf frames. -/
theorem pnTwist_locallyRankOne (R : Type) [CommRing R] (N : ℕ) (n : ℤ) :
    LocallyRankOne (ArithCoh.Projective.PNTwist R N n) := by
  intro x
  have hx : x ∈ ⨆ j, ArithCoh.Projective.standardOpen R N j := by
    rw [ArithCoh.Projective.standardOpen_covers]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  exact ⟨_, hj, ⟨ArithCoh.Projective.PNTwist_restrict R N n j⟩⟩

end ArithCoh.RelativeCanonical
