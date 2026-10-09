module

public import RequestProject.SerreLambda.CommonCechSourceMap
public import RequestProject.ClosedImmersion.ModuleCohomologyNaturality

/-!
# Naturality of the actual common Čech degree-zero comparison

The singleton cocycle of a global section commutes with the actual module
sheaf map. The original H⁰-to-sections identification and closed-immersion
transport then give coefficient naturality for the fixed ambient complex.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.PNSerre ArithCoh.PNCoh
  ArithCoh.SheafCech ArithCoh.ClosedImmersion ArithCoh.CechSys
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.SerreLambda

section AmbientSections
variable {R : Type} [CommRing R] {n : ℕ}
  {F G : (ArithCoh.Projective.space R n).Modules} (f : F ⟶ G)

/-- The actual map of singleton cochains commutes with section augmentation. -/
theorem moduleCechLinearMap_sectionCocycle
    (s : RSec (baseAction (pnBase R n) F) ((pnSys R n).O ∅)) :
    moduleCechLinearMap f 0 (fullCechSectionCocycle
      (baseAction (pnBase R n) F) (pnSys R n) s).val =
    (fullCechSectionCocycle (baseAction (pnBase R n) G) (pnSys R n)
      (f.app ((pnSys R n).O ∅) s)).val := by
  apply Subtype.ext
  change mapCochain ((SheafOfModules.toSheaf _).map f) (pnSys R n)
      ((sys (modAb F) (pnSys R n)).d (at0 (modAb F) (pnSys R n) s)) =
    (sys (modAb G) (pnSys R n)).d
      (at0 (modAb G) (pnSys R n)
        (((SheafOfModules.toSheaf _).map f).val.app (op ((pnSys R n).O ∅)) s))
  rw [at0_map,d_mapCochain]

end AmbientSections

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) {L L' : C.X.Modules} (f : L ⟶ L')

/-- The original degree-zero comparison before its closed-immersion step. -/
def commonCechAmbientH0 (L : C.X.Modules) :
    TwoTermH0 (commonCechTruncation C L) ≃ₗ[𝓞 K]
      HR (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L) 0 :=
  (fullCechTruncationKernelEquiv
    (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
    (pnSys (𝓞 K) C.dimension)).trans
      ((fullCechSectionsEquiv
        (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
        (pnSys (𝓞 K) C.dimension) pnSys_cov).symm.trans
          (fullCechH0Sections
            (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
            ((pnSys (𝓞 K) C.dimension).O ∅)).symm)

/-- The actual cohomology map induced by the original ambient sheaf map. -/
def commonCechAmbientCohomologyMap (q : ℕ) :
    HR (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L) q →ₗ[𝓞 K]
      HR (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L') q :=
  H'mapR
    (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
    (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L'))
    ((SheafOfModules.toSheaf _).map ((Scheme.Modules.pushforward C.embedding).map f))
    (toSheaf_map_baseAct_comm _ _) q ⊤

/-- The original common Čech H⁰ inverse is natural for the actual ambient map. -/
theorem commonCechAmbientH0_symm_naturality
    (x : HR (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L) 0) :
    (commonCechTruncationMap C f).H0map ((commonCechAmbientH0 C L).symm x) =
      (commonCechAmbientH0 C L').symm (commonCechAmbientCohomologyMap C f 0 x) := by
  apply Subtype.ext
  change moduleCechLinearMap ((Scheme.Modules.pushforward C.embedding).map f) 0
      (fullCechSectionCocycle
        (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
        (pnSys (𝓞 K) C.dimension)
        (fullCechH0Sections
          (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
          ((pnSys (𝓞 K) C.dimension).O ∅) x)).val =
    (fullCechSectionCocycle
      (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L'))
      (pnSys (𝓞 K) C.dimension)
      (fullCechH0Sections
        (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L'))
        ((pnSys (𝓞 K) C.dimension).O ∅) (commonCechAmbientCohomologyMap C f 0 x))).val
  rw [moduleCechLinearMap_sectionCocycle]
  congr 2
  change (((SheafOfModules.toSheaf _).map ((Scheme.Modules.pushforward C.embedding).map f)).val.app (op ⊤))
    (H0AddEquiv _ ⊤ x) = H0AddEquiv _ _ (x.comp
    (CategoryTheory.Abelian.Ext.mk₀
      ((SheafOfModules.toSheaf _).map ((Scheme.Modules.pushforward C.embedding).map f)))
        (Nat.add_zero 0))
  exact (H0AddEquiv_comp_mk₀ ⊤ x
    ((SheafOfModules.toSheaf _).map ((Scheme.Modules.pushforward C.embedding).map f))).symm

/-- Forward naturality for the same existing kernel/sections comparison. -/
theorem commonCechAmbientH0_naturality (x : TwoTermH0 (commonCechTruncation C L)) :
    commonCechAmbientH0 C L' ((commonCechTruncationMap C f).H0map x) =
      commonCechAmbientCohomologyMap C f 0 (commonCechAmbientH0 C L x) := by
  have h := commonCechAmbientH0_symm_naturality C f (commonCechAmbientH0 C L x)
  rw [LinearEquiv.symm_apply_apply] at h
  rw [h, LinearEquiv.apply_symm_apply]

/-- Naturality of the original comparison to genuine curve sheaf H⁰. -/
theorem commonCechTruncationH0_naturality
    (x : TwoTermH0 (commonCechTruncation C L)) :
    commonCechTruncationH0 C L' ((commonCechTruncationMap C f).H0map x) =
      ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f) f 0
        (commonCechTruncationH0 C L x) := by
  change arithmeticCurve_sheafH_linearEquiv C L' 0
      (commonCechAmbientH0 C L' ((commonCechTruncationMap C f).H0map x)) = _
  rw [commonCechAmbientH0_naturality]
  exact arithmeticCurve_sheafH_linearEquiv_naturality C f 0 (commonCechAmbientH0 C L x)

end ArithCoh.SerreLambda
